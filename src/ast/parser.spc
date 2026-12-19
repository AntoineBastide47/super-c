// Context-free LL(1) recursive-descent parser: token stream -> one Ast per module. Every fork is
// decided on a single peeked token, no backtracking; the `_after` seams re-enter with an
// already-parsed prefix instead of peeking further (left-factoring, not lookahead). Paren-free
// if/while/switch conditions use a cover grammar -- the ExpressionGrammar argument selects the
// EXPR_CONDITION family, where `Ident {` is a body block not a struct literal -- threaded purely
// structurally (reset to EXPR_FULL inside every delimiter), so it expands to a context-free grammar
// and consults no semantic state. Errors emit and recover locally (skip to a sync token, yield
// NODE_NONE), so parsing always completes and build_ast always produces a NODE_PROGRAM root.
// PARSE_MAX_DEPTH bounds recursion on types, statements, and expressions.
import lexer::token as *;
import lexer::token_type as *;
import ast::ast as *;
import target::table as tgt;
import utils::errors as diag;
import ir::cpu_features as cf;
import utils::diag_codes as dc;

pub(package) const PARSE_MAX_DEPTH: u32 = 256;
// The contract clauses of one function or loop.
pub(package) const PARSE_MAX_CONTRACTS: usize = 256;

pub(package) enum RangeContext {
    RANGE_FOR,
    RANGE_PATTERN,
    RANGE_EXPR,
}

// EXPR_CONDITION is the paren-free if/while/switch grammar: there `Ident {` is NOT a struct
// initializer -- the '{' belongs to the body block. Delimited subexpressions re-select EXPR_FULL.
enum ExpressionGrammar {
    EXPR_FULL,
    EXPR_CONDITION,
}

// Attribute arguments are captured as a raw token RANGE (arg_start..arg_end), never parsed here:
// each attribute interprets its own slice, so new attr forms need no grammar changes.
struct AttrSyntax {
    pub(package) namespace: Token,
    pub(package) name: Token,
    pub(package) parts: u32,
    pub(package) has_args: bool,
    pub(package) arg_start: usize,
    pub(package) arg_end: usize,
    pub(package) expr: NodeId, // the constant-expression arguments (`attr_expr_args`), NODE_NONE otherwise
}

pub(package) struct Parser<'a> {
    pub(package) source: str<'a>,
    pub(package) tokens: Vector<Token>,
    pub(package) current: usize,
    pub(package) depth: u32,
    pub(package) ast: Ast,
    pub(package) file: str<'a>,
    pub(package) errors: diag::Errors,
    pub(package) bootstrap_tags: bool, // accept unknown @attributes without error (bootstrap across a new tag)
    // Named-return context of the function body being parsed (the signature's NODE_PARAMETER return
    // entries): a bare `return;` inside it desugars to returning these bindings. Cleared for closure
    // bodies (closures have their own return list and no named-return support).
    pub(package) nrets: Vector<NodeId>,
    // `@derive(I, ..)` pending on the next item: the interface type nodes parsed from the attribute's
    // token range, expanded into empty `extend T as I {}` siblings when the struct/enum arrives.
    // `expand_derive` is off for the FORMATTER only -- it prints the attribute text verbatim and must
    // not see the synthesized extends.
    pub(package) derive_ifaces: Vector<NodeId>,
    pub(package) derive_start: u32,
    pub(package) derive_end: u32,
    pub(package) expand_derive: bool,
    // `@reflect(key = value, ..)` entries pending on the next declaration; flushed with the owner
    // by add_attrs_to (struct/enum/field/variant/function only -- anything else is an error).
    pub(package) pending_metas: Vector<MetaAttr>,
    // Typed custom attributes (`@Validate(...)`) pending on the next declaration; flushed by add_attrs_to.
    pub(package) pending_custom_attrs: Vector<CustomAttr>,
    // Parsing items inside an `extend` block (methods get `ATTR_OK_METHOD` instead of `ATTR_OK_FN`).
    pub(package) in_extend: bool,
    /// Bodies parsed while set stay in the module arena: interface members and the members of a
    /// generic `extend` (see `Ast.b`).
    pub(package) pin_scope: bool,
    // Associated type bindings (`Output = T`) read by `parse_type_args` and not yet taken by the type
    // path they belong to (`take_bindings`).
    pub(package) bind_buf: Vector<NodeId>,
    // The attributes just parsed hold `@intrinsic`: the next function takes no body.
    pub(package) intrinsic_next: bool,
    // `lemma` was just read: the next function has no `fn`.
    pub(package) lemma_next: bool,
    // The next function is a spec function or a lemma: `;` may stand for its body (`@trusted`).
    pub(package) ghost_next: bool,
    // The depth of specifications around the expression under parse (a contract clause, a spec
    // function's or a lemma's body, an `assert .. by`, a `ghost` statement): `old(..)` is a word there.
    pub(package) spec: u32,
    // The `old(..)` nodes parsed in the open functions, innermost last (`parse_function` takes its own).
    pub(package) olds: Vector<NodeId>,
    // Parsing the items of an `extern` block.
    pub(package) in_extern: bool,
    // The first `self` of the invariants of the struct just parsed (`parse_struct`), empty without one.
    pub(package) inv_self: Span,
    // The ghost fields of the struct whose fields `parse_fields` reads (`ghost_ok`), else none allowed.
    ghost_ok: bool,
    ghosts: Vector<NodeId>,
    // The first tokens of the type and the value of the static just parsed (`parse_static`), which its
    // invariant's expansion parses again (`expand_static_invariants`).
    pub(package) static_ty: usize,
    pub(package) static_val: usize,
    // Per parenthesized expression node: its text with parentheses (`start << 32 | end`). Sparse
    // map instead of a dense per-node vector avoids ~30-50 MiB of zero-filled arena churn.
    pub(package) parens: Map<NodeId, u64>,
    // While the items parse (`build_ast`): a pinned body (`parse_function`) is skipped and parses after the
    // last item (`parse_deferred`), so the module arena's declarations keep their ids when such a body
    // changes. `defers` holds the skipped bodies in source order, `dcons` their functions' clauses.
    defer_on: bool,
    defers: Vector<Deferred>,
    dcons: Vector<Contract>,
}

// A pinned body `parse_function` skipped: its function, the token of its `{`, the pin scope it parsed in,
// and its function's clauses (`dcons[clo..chi]`).
struct Deferred {
    func: NodeId,
    tok: u32,
    pin: bool,
    clo: u32,
    chi: u32,
}

// The body field of a function whose pinned body parses after the items (`parse_deferred`).
const BODY_DEFERRED: NodeId = NODE_BODY_MASK;

extend Parser {
    pub(package) fn new<'a>(tokens: Vector<Token>, source: str<'a>, file: str<'a>) Parser<'a> {
        let token_count = tokens.len();
        return Parser {
            source: source,
            tokens: tokens,
            ast: Ast::new(token_count),
            file: file,
            errors: diag::Errors::new(),
            nrets: Vector::<NodeId>::new(),
            derive_ifaces: Vector::<NodeId>::new(),
            bind_buf: Vector::<NodeId>::new(),
            parens: Map::<NodeId, u64>::new(),
            expand_derive: true,
            pending_metas: Vector::<MetaAttr>::new(),
            pending_custom_attrs: Vector::<CustomAttr>::new(),
        };
    }

    pub(package) const fn set_bootstrap_tags(self: &mut Self, v: bool) {
        self.bootstrap_tags = v;
    }

    pub(package) fn take_tokens(self: &mut Self) Vector<Token> {
        let t = replace(&mut self.tokens, Vector::<Token>::new());
        return t;
    }

    pub(package) fn take_ast(self: &mut Self) Ast {
        let out = replace(&mut self.ast, Ast::new(0));
        return out;
    }

    pub(package) const fn raw_peek(self: &Self) Token {
        return self.tokens[self.current];
    }

    pub(package) const fn peek_type(self: &Self) TokenType {
        return self.raw_peek().kind();
    }

    pub(package) const fn at_end(self: &Self) bool {
        return self.peek_type() == TokenType::Eof;
    }

    pub(package) const fn advance(self: &mut Self) Token {
        let t = self.raw_peek();
        if t.kind() != TokenType::Eof {
            self.current = self.current + 1;
        }
        return t;
    }

    pub(package) const fn check(self: &Self, kind: TokenType) bool {
        return self.peek_type() == kind;
    }

    pub(package) const fn text_is(self: &Self, t: Token, s: str) bool {
        let sl = s.len();
        let st = t.start() as usize;
        return t.len() as usize == sl && self.source.slice(st, st + sl) == s;
    }

    pub(package) const fn match(self: &mut Self, kind: TokenType) bool {
        if !self.check(kind) {
            return false;
        }
        self.advance();
        return true;
    }

    // A visibility modifier: none, `pub`, `pub(module)` or `pub(package)`.
    pub(package) const fn parse_vis(self: &mut Self) u8 {
        if !self.match(TokenType::Pub) {
            return VIS_PRIVATE;
        }
        let i = self.current;
        if !self.check(TokenType::LeftParen) || i + 2 >= self.tokens.len() || self.tokens[i + 2].kind() != TokenType::RightParen {
            return VIS_PUB;
        }
        let t = self.tokens[i + 1];
        let mut v = VIS_PUB;
        if self.text_is(t, "module") {
            v = VIS_MODULE;
        } else if self.text_is(t, "package") {
            v = VIS_PACKAGE;
        } else if self.text_is(t, "read") {
            v = VIS_PUB_READ;
        } else {
            return VIS_PUB;
        }
        self.current = i + 3;
        return v;
    }

    pub(package) const fn previous_end(self: &Self) u32 {
        if self.current != 0 {
            return self.tokens[self.current - 1].end();
        }
        return 0;
    }

    /// Add a node with the given kind, span and payload.
    @always_inline
    fn mk(self: &mut Self, kind: NodeKind, span: Span, data: NodeAs) NodeId {
        return self.ast.add(Node { kind: kind, span: span, as_data: data });
    }

    /// Add a node whose span runs from `start` to the end of the previous token.
    @always_inline
    fn fin(self: &mut Self, kind: NodeKind, start: u32, data: NodeAs) NodeId {
        return self.mk(kind, Span::new(start, self.previous_end()), data);
    }

    /// `mk` for a kind that keeps its payload outside the node (`NodeExt`).
    @always_inline
    fn mk_ext(self: &mut Self, kind: NodeKind, span: Span, data: NodeExt) NodeId {
        return self.ast.add_ext(kind, span, data);
    }

    /// `fin` for a kind that keeps its payload outside the node (`NodeExt`).
    @always_inline
    fn fin_ext(self: &mut Self, kind: NodeKind, start: u32, data: NodeExt) NodeId {
        return self.mk_ext(kind, Span::new(start, self.previous_end()), data);
    }

    pub(package) const fn node_span(self: &Self, id: NodeId) Span {
        if id == NODE_NONE {
            return Span::empty();
        }
        return self.ast.at_const(id).span;
    }

    // The text of operand `id` with the parentheses around it: a node built around an operand covers them.
    const fn outer(self: &Self, id: NodeId) Span {
        if self.parens.len() != 0 {
            switch self.parens.get(&id) {
                Some(p) => {
                    return Span::new((*p >> 32) as u32, (*p) as u32);
                },
                None => {},
            }
        }
        return self.node_span(id);
    }

    // Report `message` at the current token, skip that token, and return NODE_NONE.
    @cold
    fn error_skip(self: &mut Self, message: str) NodeId {
        self.error_here(message);
        if !self.at_end() {
            self.advance();
        }
        return NODE_NONE;
    }

    @cold
    pub(package) fn error_here(self: &mut Self, message: str) {
        let t = self.raw_peek();
        self.errors.emit_span(dc::SYNTAX_ERROR, t.span(), String::from_str(message));
    }

    @cold
    fn expect_fail(self: &mut Self, display: str) bool {
        let t = self.raw_peek();
        self.errors.emit_span(dc::SYNTAX_ERROR, t.span(), format("expected {}", display));
        return false;
    }

    pub(package) fn expect(self: &mut Self, kind: TokenType, display: str) bool {
        if self.match(kind) {
            return true;
        }
        return self.expect_fail(display);
    }

    pub(package) fn consume_type_gt(self: &mut Self) bool {
        return self.expect(TokenType::GreaterThan, "'>'");
    }

    pub(package) const fn is_type_start(kind: TokenType) bool {
        return Parser::is_identifier_token(kind) || kind == TokenType::SelfUpper || kind == TokenType::Star || kind == TokenType::Ampersand || kind == TokenType::AmpersandAmpersand || kind == TokenType::LeftBracket || kind == TokenType::Fn || kind == TokenType::For;
    }

    pub(package) const fn is_identifier_token(kind: TokenType) bool {
        return kind == TokenType::Identifier || kind == TokenType::Underscore || kind == TokenType::Static || kind == TokenType::StaticAssert || kind == TokenType::VaStart || kind == TokenType::VaArg || kind == TokenType::VaEnd;
    }

    @always_inline
    pub(package) fn identifier(self: &mut Self) NodeId {
        if !Parser::is_identifier_token(self.peek_type()) && !self.check(TokenType::SelfUpper) {
            return self.error_skip("expected identifier");
        }
        let token = self.advance();
        return self.make_name(token.span());
    }

    // A lifetime name (`'a`). The lexer already emits `'name` as a `Label` (loop labels share the
    // surface syntax and `label_ahead` already separates `'a` from the char literal `'a'`), so a
    // `Label` appearing in a type / generic-param / generic-arg / bound slot IS a lifetime -- a
    // `Label` can begin none of those otherwise, which keeps every use site single-token LL(1).
    pub(package) fn parse_lifetime(self: &mut Self) NodeId {
        if !self.check(TokenType::Label) {
            self.error_here("expected a lifetime");
            return NODE_NONE;
        }
        let token = self.advance();
        return self.mk(NodeKind::NODE_LIFETIME, token.span(), NodeAs { name: NameData { text: token.span() } });
    }

    // The outlives bounds of a LIFETIME param: `'a: 'b + 'c`. These can only ever be lifetimes, so
    // after a `+` we parse one unconditionally -- no lookahead past the `+` is needed (a type
    // param's mixed `T: 'a + Iface` list goes through parse_bounds/parse_bound instead).
    pub(package) fn parse_lifetime_bounds(self: &mut Self) NodeList {
        let mark = self.ast.mark();
        self.ast.push(self.parse_lifetime());
        while self.match(TokenType::Plus) {
            self.ast.push(self.parse_lifetime());
        }
        return self.ast.commit(mark);
    }

    @always_inline
    pub(package) fn callable_name(self: &mut Self) NodeId {
        if !Parser::is_identifier_token(self.peek_type()) && !self.check(TokenType::SelfUpper) {
            return self.error_skip("expected identifier");
        }
        let token = self.advance();
        return self.make_name(token.span());
    }

    pub(package) fn literal(self: &mut Self) NodeId {
        let token = self.advance();
        return self.mk(
            NodeKind::NODE_LITERAL,
            token.span(),
            NodeAs { literal: LiteralData { raw: token.span(), token_type: token.kind() } },
        );
    }

    // A non-empty verbatim segment of an interpolating matchertext literal, as a seg literal (the
    // raw span IS the content; nothing to strip at decode time).
    fn push_mt_seg(self: &mut Self, from: u32, to: u32) {
        if to <= from {
            return;
        }
        let n = self.mk(
            NodeKind::NODE_LITERAL,
            Span::new(from, to),
            NodeAs { literal: LiteralData { raw: Span::new(from, to), token_type: MatchertextLiteral, seg: true } },
        );
        self.ast.push(n);
    }

    // `M{}"(a {hole} b)"`: a MatchertextBegin token, hole expressions lexed as ordinary tokens,
    // MatchertextMid segments between holes, a MatchertextEnd closing. Children alternate verbatim
    // segment literals and hole expressions (empty segments are dropped).
    fn parse_matchertext_interp(self: &mut Self) NodeId {
        let begin = self.advance();
        let start = begin.start();
        // the delimiter chain sits between the `M` and the `"`, openers then closers
        let mut q = start + 1;
        while self.source[q as usize] != b'"' {
            q = q + 1;
        }
        let dn = (q - start - 1) / 2;
        let mark = self.ast.mark();
        self.push_mt_seg(q + 2, begin.end() - dn);
        loop {
            if self.check(TokenType::MatchertextMid) || self.check(TokenType::MatchertextEnd) {
                let t = self.raw_peek();
                self.errors.emit_span(
                    dc::MATCHERTEXT_INTERPOLATION_HOLE_EMPTY,
                    t.span(),
                    format("matchertext interpolation hole is empty"),
                );
            } else {
                let e = self.parse_expression();
                self.ast.push(e);
            }
            if self.check(TokenType::MatchertextMid) {
                let t = self.advance();
                self.push_mt_seg(t.start() + dn, t.end() - dn);
                continue;
            }
            if self.check(TokenType::MatchertextEnd) {
                let t = self.advance();
                self.push_mt_seg(t.start() + dn, t.end() - 2);
                break;
            }
            let t = self.raw_peek();
            self.errors.emit_span(
                dc::EXPECTED_REST_MATCHERTEXT_LITERAL,
                t.span(),
                format("expected the rest of the matchertext literal"),
            );
            break;
        }
        let kids = self.ast.commit(mark);
        return self.fin(NodeKind::NODE_INTERP, start, NodeAs { block: BlockData { statements: kids } });
    }

    pub(package) fn parse_comma_types(self: &mut Self, close: TokenType) NodeList {
        let mark = self.ast.mark();
        while !self.check(close) && !self.at_end() {
            let ty = self.parse_type();
            self.ast.push(ty);
            if !self.match(TokenType::Comma) {
                break;
            }
        }
        return self.ast.commit(mark);
    }

    pub(package) fn parse_type_args(self: &mut Self) NodeList {
        self.expect(TokenType::LessThan, "'<'");
        let mark = self.ast.mark();
        while !self.check(TokenType::GreaterThan) && !self.at_end() {
            // A leading lifetime is a lifetime ARGUMENT (`Foo<'a, T>`); a bare integer literal is a
            // const-generic value (e.g. `Buff<i32, 4>`). Both are single-token decisions. This is the
            // shared reader for type paths AND expression turbofish, so one arm covers `Foo::<'a, T>`.
            // A braced argument is a const-generic EXPRESSION (`UInt<{BITS * 2}>`). Braces because a bare
            // expression is not decidable from one token here -- `A<B * 2>` cannot be told from a type
            // until well past the `<` -- and the grammar stays LL(1) by asking for them.
            let arg = if self.check(TokenType::Label) {
                self.parse_lifetime()
            } else if self.check(TokenType::IntegerLiteral) {
                self.literal()
            } else if self.check(TokenType::LeftBrace) {
                self.advance();
                let e = self.parse_expression();
                self.expect(TokenType::RightBrace, "'}'");
                e
            } else if Parser::is_identifier_token(self.peek_type()) && self.current + 2 < self.tokens.len() && self.tokens[self.current + 1].kind() == TokenType::Dot && self.tokens[self.current + 2].kind() == TokenType::Type {
                let st = self.raw_peek().start();
                let b = self.identifier();
                self.advance(); // '.'
                let tend = self.advance().end(); // 'type'
                self.mk(NodeKind::NODE_FIELD_TYPE, Span::new(st, tend), NodeAs { single: SingleData { value: b } })
            } else if Parser::is_identifier_token(self.peek_type()) || self.check(TokenType::SelfUpper) {
                let st = self.raw_peek().start();
                self.pattern_type_after(self.parse_type_arg_path(), st)
            } else {
                self.parse_type()
            };
            // `Name = Type` after the arguments: an associated type binding (`Add<i32, Output = T>`),
            // decided at the `=` a type never continues with.
            let an = *self.ast.at_const(arg);
            if an.kind == NodeKind::NODE_TYPE_PATH && self.ast.at_const(arg).as_data.type_path.parts.len == 1 && self.ast.at_const(
                arg,
            ).as_data.type_path.args.len == 0 && self.check(TokenType::Equal) {
                self.advance();
                let name = self.ast.list(self.ast.at_const(arg).as_data.type_path.parts)[0];
                let ty = self.parse_type();
                let b = self.fin(
                    NodeKind::NODE_TYPE_ALIAS,
                    self.node_span(arg).start,
                    NodeAs { type_alias: TypeAliasData { name: name, ty: ty } },
                );
                self.bind_buf.push(b);
            } else {
                self.ast.push(arg);
            }
            if !self.match(TokenType::Comma) {
                break;
            }
        }
        let args = self.ast.commit(mark);
        self.consume_type_gt();
        return args;
    }

    // The associated type bindings `parse_type_args` read since `bind_buf` held `b0` of them.
    fn take_bindings(self: &mut Self, b0: usize) NodeList {
        let mark = self.ast.mark();
        for i in b0..self.bind_buf.len() {
            self.ast.push(self.bind_buf[i]);
        }
        self.bind_buf.truncate(b0);
        return self.ast.commit(mark);
    }

    pub(package) fn parse_type_path_after(self: &mut Self, head: NodeId, start: u32) NodeId {
        let mark = self.ast.mark();
        self.ast.push(head);
        while self.match(TokenType::PathSeparator) {
            self.ast.push(self.identifier());
        }
        return self.type_path_tail(mark, start);
    }

    // A type argument that starts with a name: a type path, or a qualified constant of a written
    // instance (`W::<u8>::K`), which the `<` after a `::` tells apart. The constant is the member
    // path the braced `{W::<u8>::K}` spells.
    fn parse_type_arg_path(self: &mut Self) NodeId {
        let start = self.raw_peek().start();
        let mark = self.ast.mark();
        self.ast.push(self.identifier());
        while self.match(TokenType::PathSeparator) {
            if self.check(TokenType::LessThan) {
                return self.const_path_arg(mark, start);
            }
            self.ast.push(self.identifier());
        }
        return self.type_path_tail(mark, start);
    }

    // The rest of `W::<u8>::K` at the turbofish, the parts before it on the scratch list from `mark`.
    fn const_path_arg(self: &mut Self, mark: u32, start: u32) NodeId {
        let mut expr = self.ast.scratch[mark as usize];
        for i in mark as usize + 1..self.ast.scratch.len() {
            let member = self.ast.scratch[i];
            expr = self.mk(
                NodeKind::NODE_MEMBER,
                Span::new(start, self.node_span(member).end),
                NodeAs { member: MemberData { object: expr, member: member, path: true } },
            );
        }
        self.ast.scratch.truncate(mark as usize);
        let b0 = self.bind_buf.len();
        let types = self.parse_type_args();
        if self.bind_buf.len() != b0 {
            let bs = self.node_span(self.bind_buf[b0]);
            self.errors.emit_span(
                dc::ASSOCIATED_TYPE_BINDING_ONLY_ALLOWED_GENERIC,
                bs,
                format("an associated type binding is only allowed in a generic bound"),
            );
            self.bind_buf.truncate(b0);
        }
        expr = self.fin(
            NodeKind::NODE_GENERIC_SPECIALIZATION,
            start,
            NodeAs { specialization: SpecializationData { expression: expr, types: types } },
        );
        if !self.check(TokenType::PathSeparator) {
            self.error_here("expected '::' and a constant's name after the type arguments");
            return expr;
        }
        while self.match(TokenType::PathSeparator) {
            let member = self.identifier();
            expr = self.mk(
                NodeKind::NODE_MEMBER,
                Span::new(start, self.node_span(member).end),
                NodeAs { member: MemberData { object: expr, member: member, path: true } },
            );
        }
        return expr;
    }

    // A type path's generic arguments and bindings after its parts, which are on the scratch list
    // from `mark`.
    fn type_path_tail(self: &mut Self, mark: u32, start: u32) NodeId {
        let parts = self.ast.commit(mark);
        let b0 = self.bind_buf.len();
        let args = if self.check(TokenType::LessThan) {
            self.parse_type_args()
        } else {
            NodeList { start: 0, len: 0 }
        };
        let bindings = self.take_bindings(b0);
        let id = self.fin(
            NodeKind::NODE_TYPE_PATH,
            start,
            NodeAs { type_path: TypePathData { parts: parts, args: args } },
        );
        if bindings.len != 0 {
            self.ast.path_bindings.insert(id, bindings);
        }
        return id;
    }

    pub(package) fn parse_type_path(self: &mut Self) NodeId {
        let start = self.raw_peek().start();
        let head = self.identifier();
        return self.parse_type_path_after(head, start);
    }

    // Cast targets take no generic args: '<' after 'x as T' must remain the comparison operator.
    pub(package) fn parse_cast_type(self: &mut Self) NodeId {
        if !Parser::is_identifier_token(self.peek_type()) && !self.check(TokenType::SelfUpper) {
            return self.parse_type();
        }
        let start = self.raw_peek().start();
        let mark = self.ast.mark();
        self.ast.push(self.identifier());
        while self.match(TokenType::PathSeparator) {
            self.ast.push(self.identifier());
        }
        return self.fin(
            NodeKind::NODE_TYPE_PATH,
            start,
            NodeAs { type_path: TypePathData { parts: self.ast.commit(mark) } },
        );
    }

    pub(package) const fn parse_qualifier(self: &mut Self) TypeQualifier {
        if self.match(TokenType::Const) {
            return TYPE_QUAL_CONST;
        }
        if self.match(TokenType::Mut) {
            return TYPE_QUAL_MUT;
        }
        return TYPE_QUAL_NONE;
    }

    // The type after `dyn`. A `dyn fn` signature node is the identity of its type (every equal
    // signature shares the first one's node) and emission reads it after the body syntax is
    // released: module syntax, whatever body holds it.
    fn parse_dyn_target(self: &mut Self) NodeId {
        let outer_sink = self.ast.sink_body;
        self.ast.sink_body = false;
        let inner = self.parse_type();
        self.ast.sink_body = outer_sink;
        return inner;
    }

    pub(package) fn parse_type(self: &mut Self) NodeId {
        if self.depth >= PARSE_MAX_DEPTH {
            return self.error_skip("type nested too deeply");
        }
        self.depth = self.depth + 1;
        let start = self.raw_peek().start();
        let t = self.pattern_type_after(self.parse_type_inner(), start);
        self.depth = self.depth - 1;
        return t;
    }

    // Type `t` from `start`, or the pattern type `t is P` when `is` follows.
    fn pattern_type_after(self: &mut Self, t: NodeId, start: u32) NodeId {
        if !self.at_word("is") || t == NODE_NONE {
            return t;
        }
        self.advance();
        let pat = self.parse_type_pattern();
        return self.fin(
            NodeKind::NODE_PATTERN_TYPE,
            start,
            NodeAs { pattern_type: PatternTypeData { base: t, pattern: pat } },
        );
    }

    // The pattern of a pattern type after `is`: a range whose bounds are integer literals, negated
    // literals or paths, or one variant whose payload is only wildcards (`Some(_)`, `Circle(..)`,
    // `Rect { .. }`, `None`). A bound takes no payload, and the braces of a struct variant hold only
    // `..`: a body's `{` after the type stays the body's.
    fn parse_type_pattern(self: &mut Self) NodeId {
        let start = self.raw_peek().start();
        let mut lo = NODE_NONE;
        if !self.check(TokenType::Range) && !self.check(TokenType::RangeInclusive) {
            if !self.check(TokenType::Minus) && !Parser::is_literal_token(self.peek_type()) && !Parser::is_identifier_token(
                self.peek_type(),
            ) {
                return self.error_skip("expected a range or a variant after 'is'");
            }
            if !Parser::is_identifier_token(self.peek_type()) {
                lo = self.type_pattern_bound();
            } else {
                let name = self.identifier();
                let path = self.pattern_path(name);
                if path == NODE_NONE {
                    return NODE_NONE;
                }
                if !self.check(TokenType::Range) && !self.check(TokenType::RangeInclusive) {
                    return self.type_pattern_variant(start, name, path);
                }
                lo = self.mk(
                    NodeKind::NODE_PATTERN_LITERAL,
                    self.node_span(path),
                    NodeAs { single: SingleData { value: path } },
                );
            }
            if !self.check(TokenType::Range) && !self.check(TokenType::RangeInclusive) {
                self.error_here("a pattern type of an integer takes a range: write 'a..b', 'a..=b', 'a..' or '..=b'");
                return lo;
            }
        }
        let op_start = self.raw_peek().start();
        let inclusive = self.advance().kind() == TokenType::RangeInclusive;
        let k = self.peek_type();
        let bound = k == TokenType::Minus || Parser::is_literal_token(k) || Parser::is_identifier_token(k) && !self.at_word(
            "requires",
        ) && !self.at_word("ensures") && !self.at_word("decreases") && !self.at_word("invariant") && !self.at_word(
            "panics",
        );
        let hi = if bound {
            self.type_pattern_bound()
        } else {
            NODE_NONE
        };
        return self.finish_range(NodeKind::NODE_PATTERN_RANGE, lo, op_start, inclusive, hi);
    }

    // A literal or negated literal pattern, or NODE_NONE if neither starts here.
    fn parse_pattern_literal_opt(self: &mut Self) NodeId {
        let start = self.raw_peek().start();
        if self.match(TokenType::Minus) {
            if !Parser::is_literal_token(self.peek_type()) {
                return self.error_skip("expected literal");
            }
            let value = self.literal();
            let neg = self.mk(
                NodeKind::NODE_UNARY,
                Span::new(start, self.node_span(value).end),
                NodeAs { unary: UnaryData { op: Minus, operand: value, qualifier: TYPE_QUAL_NONE } },
            );
            return self.mk(
                NodeKind::NODE_PATTERN_LITERAL,
                self.node_span(neg),
                NodeAs { single: SingleData { value: neg } },
            );
        }
        if Parser::is_literal_token(self.peek_type()) {
            let value = self.literal();
            return self.mk(
                NodeKind::NODE_PATTERN_LITERAL,
                self.node_span(value),
                NodeAs { single: SingleData { value: value } },
            );
        }
        return NODE_NONE;
    }

    // A range bound of a pattern type: an integer literal, a negated one, or a path to a constant or a
    // const generic parameter.
    fn type_pattern_bound(self: &mut Self) NodeId {
        let lit = self.parse_pattern_literal_opt();
        if lit != NODE_NONE {
            return lit;
        }
        let name = self.identifier();
        if name == NODE_NONE {
            return NODE_NONE;
        }
        let path = self.pattern_path(name);
        return self.mk(
            NodeKind::NODE_PATTERN_LITERAL,
            self.node_span(path),
            NodeAs { single: SingleData { value: path } },
        );
    }

    // The variant pattern of a pattern type at `start`: path `path` (`name` when it has one segment),
    // then `(..)` or `(_, ..)`, `{ .. }`, or nothing.
    fn type_pattern_variant(self: &mut Self, start: u32, name: NodeId, path: NodeId) NodeId {
        let qual = pick(path != name, path, NODE_NONE);
        let last = if path != name {
            self.ast.at_const(path).as_data.member.member
        } else {
            name
        };
        if self.match(TokenType::LeftParen) {
            let mark = self.ast.mark();
            while !self.check(TokenType::RightParen) && !self.at_end() {
                if !self.check(TokenType::Range) && !self.check(TokenType::Underscore) {
                    self.error_here("the payload of a variant in a pattern type is '_' or '..'");
                    break;
                }
                let t = self.advance();
                self.ast.push(self.ast.add(Node { kind: NODE_PATTERN_WILDCARD, span: t.span() }));
                if !self.match(TokenType::Comma) {
                    break;
                }
            }
            let children = self.ast.commit(mark);
            self.expect(TokenType::RightParen, "')'");
            return self.fin(
                NodeKind::NODE_PATTERN_TUPLE,
                start,
                NodeAs { pattern: PatternData { name: last, children: children, qual: qual } },
            );
        }
        let i = self.current;
        if self.check(TokenType::LeftBrace) && i + 2 < self.tokens.len() && self.tokens[i + 1].kind() == TokenType::Range && self.tokens[i + 2].kind() == TokenType::RightBrace {
            self.advance();
            self.advance();
            self.advance();
            return self.fin(
                NodeKind::NODE_PATTERN_STRUCT,
                start,
                NodeAs { pattern: PatternData { name: last, children: NodeList { start: 0, len: 0 }, qual: qual } },
            );
        }
        if qual != NODE_NONE {
            return self.mk(
                NodeKind::NODE_PATTERN_LITERAL,
                self.node_span(path),
                NodeAs { single: SingleData { value: path } },
            );
        }
        return self.fin(NodeKind::NODE_PATTERN_NAME, start, NodeAs { pattern: PatternData { name: name } });
    }

    // The rest of a pointer or reference type after its `*` / `&` opener at `start`.
    fn parse_indirect_type(self: &mut Self, opener: TokenType, start: u32) NodeId {
        // `&'a T` / `&'a mut T`: the lifetime binds immediately after `&`, before `mut`/`dyn`.
        // Single-token peek; pointers never carry one.
        let mut life = NODE_NONE;
        if opener == TokenType::Ampersand && self.check(TokenType::Label) {
            life = self.parse_lifetime();
        }
        let mut qualifier: TypeQualifier;
        if opener == TokenType::Star {
            qualifier = self.parse_qualifier();
        } else if self.match(TokenType::Mut) {
            qualifier = TYPE_QUAL_MUT;
        } else {
            qualifier = TYPE_QUAL_NONE;
            if self.check(TokenType::Const) {
                self.error_here("references use '&T' or '&mut T', not '&const T'");
                self.advance();
            }
        }
        if opener == TokenType::Ampersand && self.match(TokenType::Dyn) {
            let inner = self.parse_dyn_target();
            return self.mk(
                NodeKind::NODE_DYN_TYPE,
                Span::new(start, self.node_span(inner).end),
                NodeAs {
                    indirect_type: IndirectTypeData {
                        ty: inner,
                        qualifier: if qualifier == TypeQualifier::TYPE_QUAL_MUT {
                            TYPE_QUAL_MUT
                        } else {
                            TYPE_QUAL_CONST
                        },
                        lifetime: life,
                    },
                },
            );
        }
        let ty = self.parse_type();
        return self.mk(
            if opener == TokenType::Star {
                NODE_POINTER_TYPE
            } else {
                NODE_REFERENCE_TYPE
            },
            Span::new(start, self.node_span(ty).end),
            NodeAs { indirect_type: IndirectTypeData { ty: ty, qualifier: qualifier, lifetime: life } },
        );
    }

    pub(package) fn parse_type_inner(self: &mut Self) NodeId {
        let start = self.raw_peek().start();
        if self.match(TokenType::AmpersandAmpersand) {
            // `&&T` lexes as one token: it is `&(&T)`, and the inner `&` takes any lifetime/`mut`.
            let inner = self.parse_indirect_type(TokenType::Ampersand, start + 1);
            return self.mk(
                NodeKind::NODE_REFERENCE_TYPE,
                Span::new(start, self.node_span(inner).end),
                NodeAs { indirect_type: IndirectTypeData { ty: inner, qualifier: TYPE_QUAL_NONE, lifetime: NODE_NONE } },
            );
        }
        if self.match(TokenType::Star) || self.match(TokenType::Ampersand) {
            return self.parse_indirect_type(self.tokens[self.current - 1].kind(), start);
        }
        if self.match(TokenType::LeftBracket) {
            if self.match(TokenType::RightBracket) {
                // `[]'a T` / `[]'a mut T`: the lifetime binds right after `[]`, as after `&`.
                let mut life = NODE_NONE;
                if self.check(TokenType::Label) {
                    life = self.parse_lifetime();
                }
                let qualifier = pick(
                    self.match(TokenType::Mut),
                    TypeQualifier::TYPE_QUAL_MUT,
                    TypeQualifier::TYPE_QUAL_NONE,
                );
                let element = self.parse_type();
                return self.mk(
                    NodeKind::NODE_SLICE_TYPE,
                    Span::new(start, self.node_span(element).end),
                    NodeAs { indirect_type: IndirectTypeData { ty: element, qualifier: qualifier, lifetime: life } },
                );
            }
            let element = self.parse_type();
            self.expect(TokenType::Semicolon, "';'");
            let length = self.parse_expression();
            self.expect(TokenType::RightBracket, "']'");
            return self.fin(
                NodeKind::NODE_ARRAY_TYPE,
                start,
                NodeAs { array_type: ArrayTypeData { element: element, length: length } },
            );
        }
        // `for<'a> fn(&'a T) &'a T`: lifetimes the function type binds itself.
        let hr = self.parse_hrtb();
        if hr.len != 0 && !self.check(TokenType::Fn) {
            return self.error_skip("expected 'fn' after 'for<..>' in a type");
        }
        if self.match(TokenType::Fn) {
            self.expect(TokenType::LeftParen, "'('");
            let params = self.parse_comma_types(TokenType::RightParen);
            self.expect(TokenType::RightParen, "')'");
            // The result names of a function type or a closure bind nothing.
            let mut _names = NodeList { start: 0, len: 0 };
            let returns = self.parse_function_returns(&mut _names);
            let fnty = self.fin(
                NodeKind::NODE_FUNCTION_TYPE,
                start,
                NodeAs { function_type: FunctionTypeData { params: params, returns: returns } },
            );
            if hr.len != 0 {
                self.ast.set_lifetimes(fnty, hr);
            }
            return fnty;
        }
        if self.match(TokenType::LeftParen) {
            let elems = self.parse_comma_types(TokenType::RightParen);
            self.expect(TokenType::RightParen, "')'");
            if elems.len < 2 {
                self.errors.emit(
                    dc::TUPLE_TYPE_NEEDS_LEAST_2_ELEMENTS,
                    start,
                    self.previous_end() - start,
                    format("a tuple type needs at least 2 elements"),
                );
            }
            return self.fin(
                NodeKind::NODE_TUPLE_TYPE,
                start,
                NodeAs { array_literal: ArrayLiteralData { elements: elems } },
            );
        }
        if self.match(TokenType::Dyn) {
            let inner = self.parse_dyn_target();
            return self.mk(
                NodeKind::NODE_DYN_TYPE,
                Span::new(start, self.node_span(inner).end),
                NodeAs { indirect_type: IndirectTypeData { ty: inner, qualifier: TYPE_QUAL_NONE } },
            );
        }
        if Parser::is_identifier_token(self.peek_type()) && self.current + 2 < self.tokens.len() && self.tokens[self.current + 1].kind() == TokenType::Dot && self.tokens[self.current + 2].kind() == TokenType::Type {
            let b = self.identifier();
            self.advance(); // '.'
            let tend = self.advance().end(); // 'type'
            return self.mk(
                NodeKind::NODE_FIELD_TYPE,
                Span::new(start, tend),
                NodeAs { single: SingleData { value: b } },
            );
        }
        if Parser::is_identifier_token(self.peek_type()) || self.check(TokenType::SelfUpper) {
            return self.parse_type_path();
        }
        return self.error_skip("expected type");
    }

    // `for<'a, 'b>` -- the HIGHER-RANKED prefix of a bound. These lifetimes are bound by the BOUND
    // rather than the enclosing item: the value must satisfy it for EVERY choice of them, which is what
    // lets a closure bound accept a reference of any lifetime instead of one fixed at instantiation.
    // LL(1): `for` cannot otherwise begin a bound or a type, so a single-token peek decides.
    pub(package) fn parse_hrtb(self: &mut Self) NodeList {
        if !self.match(TokenType::For) {
            return NodeList { start: 0, len: 0 };
        }
        self.expect(TokenType::LessThan, "'<'");
        let mark = self.ast.mark();
        while self.check(TokenType::Label) && !self.at_end() {
            // Wrapped as NODE_GENERIC_PARAM, exactly as parse_generics_split produces for a declared
            // `<'a>`, so every consumer of a lifetime list (the side table, tc_lt_name, the formatter)
            // sees one shape. A bare NODE_LIFETIME here is read through the wrong union member.
            let lstart = self.previous_end();
            let lt = self.parse_lifetime();
            self.ast.push(
                self.fin_ext(
                    NodeKind::NODE_GENERIC_PARAM,
                    lstart,
                    NodeExt { generic_param: GenericParamData { name: lt, is_lifetime: true } },
                ),
            );
            if !self.match(TokenType::Comma) {
                break;
            }
        }
        self.expect(TokenType::GreaterThan, "'>'");
        return self.ast.commit(mark);
    }

    pub(package) fn parse_bound(self: &mut Self) NodeId {
        // `T: 'a` -- a lifetime bound among a type param's mixed bounds. Single-token peek.
        if self.check(TokenType::Label) {
            return self.parse_lifetime();
        }
        let hr = self.parse_hrtb();
        if !self.check(TokenType::Fn) {
            let tp = self.parse_type_path();
            if hr.len != 0 {
                self.ast.set_lifetimes(tp, hr);
            }
            return tp;
        }
        let start = self.raw_peek().start();
        self.advance();
        let is_move = self.match(TokenType::Move);
        self.expect(TokenType::LeftParen, "'('");
        let params = self.parse_comma_types(TokenType::RightParen);
        self.expect(TokenType::RightParen, "')'");
        // The result names of a function type or a closure bind nothing.
        let mut _names = NodeList { start: 0, len: 0 };
        let returns = self.parse_function_returns(&mut _names);
        let fnty = self.fin(
            NodeKind::NODE_FUNCTION_TYPE,
            start,
            NodeAs { function_type: FunctionTypeData { params: params, returns: returns, is_move: is_move } },
        );
        if hr.len != 0 {
            self.ast.set_lifetimes(fnty, hr);
        }
        return fnty;
    }

    pub(package) fn parse_bounds(self: &mut Self) NodeList {
        let mark = self.ast.mark();
        self.ast.push(self.parse_bound());
        while self.match(TokenType::Plus) {
            self.ast.push(self.parse_bound());
        }
        return self.ast.commit(mark);
    }

    // Parses `<'a, 'b: 'a, T, const N: usize>`. LIFETIME params must come FIRST (as in Rust) and are
    // returned SEPARATELY through `out_lifetimes`: keeping them out of the `generics` list is what
    // makes lifetime erasure structural -- every consumer that pairs `generics` with instance args
    // stays correct by construction instead of having to remember to skip lifetimes.
    pub(package) fn parse_generics_split(self: &mut Self, out_lifetimes: &mut NodeList) NodeList {
        if !self.match(TokenType::LessThan) {
            return NodeList { start: 0, len: 0 };
        }
        // leading run of lifetime params -> its own contiguous list
        let lmark = self.ast.mark();
        while self.check(TokenType::Label) && !self.at_end() {
            let start = self.raw_peek().start();
            let lt = self.parse_lifetime();
            let mut lbounds = NodeList { start: 0, len: 0 };
            if self.match(TokenType::Colon) {
                lbounds = self.parse_lifetime_bounds();
            }
            self.ast.push(
                self.fin_ext(
                    NodeKind::NODE_GENERIC_PARAM,
                    start,
                    NodeExt { generic_param: GenericParamData { name: lt, bounds: lbounds, is_lifetime: true } },
                ),
            );
            if !self.match(TokenType::Comma) {
                break;
            }
        }
        *out_lifetimes = self.ast.commit(lmark);
        let mark = self.ast.mark();
        while !self.check(TokenType::GreaterThan) && !self.at_end() {
            let start = self.raw_peek().start();
            if self.check(TokenType::Label) {
                self.error_here("lifetime parameters must come before type parameters");
                self.advance();
                continue;
            }
            let is_const = self.match(TokenType::Const);
            let name = self.identifier();
            let mut bounds = NodeList { start: 0, len: 0 };
            let mut const_type = NODE_NONE;
            if is_const {
                self.expect(TokenType::Colon, "':'");
                const_type = self.parse_type();
            } else if self.match(TokenType::Colon) {
                bounds = self.parse_bounds();
            }
            // A const parameter's default is a value in the forms of a const argument (`parse_type_args`):
            // an integer literal, a braced expression, or a named constant, which parses as a type.
            let default_type = if !self.match(TokenType::Equal) {
                NODE_NONE
            } else if is_const && self.check(TokenType::IntegerLiteral) {
                self.literal()
            } else if is_const && self.check(TokenType::LeftBrace) {
                self.advance();
                let e = self.parse_expression();
                self.expect(TokenType::RightBrace, "'}'");
                e
            } else {
                self.parse_type()
            };
            self.ast.push(
                self.fin_ext(
                    NodeKind::NODE_GENERIC_PARAM,
                    start,
                    NodeExt {
                        generic_param: GenericParamData {
                            name: name,
                            bounds: bounds,
                            default_type: default_type,
                            is_const: is_const,
                            const_type: const_type,
                        },
                    },
                ),
            );
            if !self.match(TokenType::Comma) {
                break;
            }
        }
        self.consume_type_gt();
        return self.ast.commit(mark);
    }

    // Whether the next token is the identifier `w`: a contract keyword (`requires`, `ensures`,
    // `decreases`, `invariant`) is a keyword only in its position.
    const fn at_word(self: &Self, w: str) bool {
        return self.check(TokenType::Identifier) && self.text_is(self.raw_peek(), w);
    }

    // Whether the next tokens start a spec function (`spec fn`) or a lemma (`lemma` and its name): the
    // words are keywords only there.
    const fn at_ghost_fn(self: &Self) bool {
        let i = self.current;
        if !self.check(TokenType::Identifier) || i + 1 >= self.tokens.len() {
            return false;
        }
        let nk = self.tokens[i + 1].kind();
        return self.text_is(self.raw_peek(), "spec") && nk == TokenType::Fn || self.text_is(self.raw_peek(), "lemma") && nk == TokenType::Identifier;
    }

    // Whether the next tokens start a quantifier: the word `forall` or `exists`, a name, `in`.
    const fn at_quantifier(self: &Self) bool {
        let i = self.current;
        if i + 2 >= self.tokens.len() || self.tokens[i + 1].kind() != TokenType::Identifier || self.tokens[i + 2].kind() != TokenType::In {
            return false;
        }
        return self.text_is(self.raw_peek(), "forall") || self.text_is(self.raw_peek(), "exists");
    }

    // `forall i in a..b { E }` or `exists i in a..b { E }` (`at_quantifier`).
    fn parse_quantifier(self: &mut Self) NodeId {
        let start = self.raw_peek().start();
        let kind = pick(self.text_is(self.raw_peek(), "forall"), NodeKind::NODE_FORALL, NodeKind::NODE_EXISTS);
        self.advance();
        let binding = self.identifier();
        self.expect(TokenType::In, "'in'");
        let range = self.parse_range_mode(RangeContext::RANGE_FOR, ExpressionGrammar::EXPR_CONDITION);
        let body = self.parse_block();
        return self.mk_ext(
            kind,
            Span::new(start, self.node_span(body).end),
            NodeExt { for_stmt: ForData { binding: binding, iterable: range, body: body, label: Span::empty() } },
        );
    }

    // A spec function or a lemma (`at_ghost_fn`).
    fn parse_ghost_fn(self: &mut Self) NodeId {
        let start = self.raw_peek().start();
        let lemma = self.text_is(self.raw_peek(), "lemma");
        self.advance();
        self.lemma_next = lemma;
        self.ghost_next = true;
        self.spec += 1;
        let f = self.parse_function(true, false);
        self.spec -= 1;
        self.ast.ext_mut(f).function.set(pick(lemma, FN_LEMMA, FN_SPEC), true);
        self.ast.at(f).span.start = start;
        return f;
    }

    // Whether the next tokens start `assert P by { .. };`: the word `by` after `assert` at bracket
    // depth 0, before the statement's end, and followed by a block.
    const fn at_assert_by(self: &Self) bool {
        if !self.at_word("assert") {
            return false;
        }
        let mut depth: i32 = 0;
        for i in self.current + 1..self.tokens.len() {
            let t = self.tokens[i];
            let k = t.kind();
            if k == TokenType::LeftParen || k == TokenType::LeftBracket || k == TokenType::LeftBrace {
                depth += 1;
            } else if k == TokenType::RightParen || k == TokenType::RightBracket || k == TokenType::RightBrace {
                depth -= 1;
                if depth < 0 {
                    return false;
                }
            } else if depth == 0 && (k == TokenType::Semicolon || k == TokenType::Eof) {
                return false;
            } else if depth == 0 && k == TokenType::Identifier && self.text_is(t, "by") {
                return i + 1 < self.tokens.len() && self.tokens[i + 1].kind() == TokenType::LeftBrace;
            }
        }
        return false;
    }

    // `assert P by { B };`: block B, the owner of a CT_ASSERT clause of condition P.
    fn parse_assert_by(self: &mut Self) NodeId {
        let at = self.raw_peek().start();
        self.advance();
        self.spec += 1;
        let expr = self.parse_condition_expression();
        if !self.at_word("by") {
            self.error_here("expected 'by' after the condition of 'assert'");
        } else {
            self.advance();
        }
        let blk = self.parse_block();
        self.spec -= 1;
        self.expect(TokenType::Semicolon, "';'");
        let mut cs = Vector::<Contract>::new();
        cs.push(Contract { owner: NODE_NONE, binder: NODE_NONE, expr: expr, kind: CT_ASSERT, at: at });
        self.ast.set_contracts(blk, &cs);
        return blk;
    }

    // Whether the next tokens start `calc { .. }`: the contextual word `calc` followed by `{`.
    const fn at_calc_stmt(self: &Self) bool {
        return self.at_word("calc") && self.current + 1 < self.tokens.len() && self.tokens[self.current + 1].kind() == TokenType::LeftBrace;
    }

    const fn calc_rel_op(self: &Self) i32 {
        return switch self.binary_op() {
            EqualEqual => CALC_OP_EQ as i32,
            LessThanEqual => CALC_OP_LE as i32,
            LessThan => CALC_OP_LT as i32,
            GreaterThanEqual => CALC_OP_GE as i32,
            GreaterThan => CALC_OP_GT as i32,
            _ => -1,
        };
    }

    // `calc { e0 op1 e1 [by unfold(f) | by rewrite(c, ...) | by { ... }]; ... }`:
    // outer `NODE_BLOCK` owns `CT_CALC` (`expr = e0`); each statement is a per-step `NODE_BLOCK`
    // owning `ct_calc_step(op, hint)` (`expr = e_i`, `binder = unfold target or NODE_NONE`).
    fn parse_calc_stmt(self: &mut Self) NodeId {
        let calc_at = self.raw_peek().start();
        self.advance(); // `calc`
        self.expect(TokenType::LeftBrace, "'{'");
        self.spec += 1;
        let e0 = self.parse_binary_level_mode(10, ExpressionGrammar::EXPR_CONDITION);
        let outer_mark = self.ast.mark();
        let mut steps: u32 = 0;
        while !self.check(TokenType::RightBrace) && !self.at_end() {
            let op_i = self.calc_rel_op();
            if op_i < 0 {
                self.error_here("expected '==', '<=', '<', '>=' or '>' to start a 'calc' step");
                self.advance();
                continue;
            }
            let step_at = self.raw_peek().start();
            let op_n = Parser::op_tokens(self.binary_op());
            for _a in 0..op_n {
                self.advance();
            }
            let ei = self.parse_binary_level_mode(10, ExpressionGrammar::EXPR_CONDITION);
            let mut hint = CALC_HINT_NONE;
            let mut binder = NODE_NONE;
            let mut step_blk = NODE_NONE;
            if self.at_word("by") {
                self.advance();
                if self.at_word("unfold") && self.current + 1 < self.tokens.len() && self.tokens[self.current + 1].kind() == TokenType::LeftParen {
                    hint = CALC_HINT_UNFOLD;
                    self.advance(); // `unfold`
                    self.advance(); // `(`
                    binder = self.parse_binary_level_mode(10, ExpressionGrammar::EXPR_CONDITION);
                    self.expect(TokenType::RightParen, "')'");
                    let sm = self.ast.mark();
                    let sl = self.ast.commit(sm);
                    step_blk = self.fin(NodeKind::NODE_BLOCK, step_at, NodeAs { block: BlockData { statements: sl } });
                } else if self.at_word("rewrite") && self.current + 1 < self.tokens.len() && self.tokens[self.current + 1].kind() == TokenType::LeftParen {
                    hint = CALC_HINT_REWRITE;
                    self.advance(); // `rewrite`
                    self.advance(); // `(`
                    let sm = self.ast.mark();
                    if !self.check(TokenType::RightParen) {
                        for _rw in 0..64 {
                            let rw_start = self.raw_peek().start();
                            let rw_expr = self.parse_expression();
                            let rw_stmt = self.fin(
                                NodeKind::NODE_EXPRESSION_STATEMENT,
                                rw_start,
                                NodeAs { single: SingleData { value: rw_expr, semi: true } },
                            );
                            self.ast.push(rw_stmt);
                            if !self.match(TokenType::Comma) || self.check(TokenType::RightParen) {
                                break;
                            }
                        }
                    }
                    let sl = self.ast.commit(sm);
                    self.expect(TokenType::RightParen, "')'");
                    step_blk = self.fin(NodeKind::NODE_BLOCK, step_at, NodeAs { block: BlockData { statements: sl } });
                } else if self.check(TokenType::LeftBrace) {
                    hint = CALC_HINT_BLOCK;
                    step_blk = self.parse_block();
                } else {
                    self.error_here("expected 'unfold(...)', 'rewrite(...)' or '{ ... }' after 'by' in 'calc' step");
                    let sm = self.ast.mark();
                    let sl = self.ast.commit(sm);
                    step_blk = self.fin(NodeKind::NODE_BLOCK, step_at, NodeAs { block: BlockData { statements: sl } });
                }
            } else {
                let sm = self.ast.mark();
                let sl = self.ast.commit(sm);
                step_blk = self.fin(NodeKind::NODE_BLOCK, step_at, NodeAs { block: BlockData { statements: sl } });
            }
            let _ = self.match(TokenType::Semicolon);
            let mut scs = Vector::<Contract>::new();
            scs.push(
                Contract {
                    owner: NODE_NONE,
                    binder: binder,
                    expr: ei,
                    kind: ct_calc_step(op_i as u32, hint),
                    at: step_at,
                },
            );
            self.ast.set_contracts(step_blk, &scs);
            self.ast.push(step_blk);
            steps += 1;
            if steps >= 1024 {
                self.error_here("too many steps in 'calc' block");
                break;
            }
        }
        let step_list = self.ast.commit(outer_mark);
        self.spec -= 1;
        self.expect(TokenType::RightBrace, "'}'");
        let _ = self.match(TokenType::Semicolon);
        if steps == 0 {
            self.error_here("a 'calc' block needs at least one step");
        }
        let blk = self.fin(NodeKind::NODE_BLOCK, calc_at, NodeAs { block: BlockData { statements: step_list } });
        let mut cs = Vector::<Contract>::new();
        cs.push(Contract { owner: NODE_NONE, binder: NODE_NONE, expr: e0, kind: CT_CALC, at: calc_at });
        self.ast.set_contracts(blk, &cs);
        return blk;
    }

    // Whether the next tokens start a ghost statement: the word `ghost` before `let`, before the name an
    // assignment writes (two names in a row start no other statement), before `unsafe` (a ghost
    // field written through a raw pointer: `ghost unsafe (*n).g = e;`), or before `(*` (`ghost (*p).g = e;`).
    const fn at_ghost_stmt(self: &Self) bool {
        if !self.at_word("ghost") || self.current + 1 >= self.tokens.len() {
            return false;
        }
        let nk = self.tokens[self.current + 1].kind();
        if nk == TokenType::LeftParen {
            return self.current + 2 < self.tokens.len() && self.tokens[self.current + 2].kind() == TokenType::Star;
        }
        return nk == TokenType::Let || nk == TokenType::Identifier || nk == TokenType::Unsafe || nk == TokenType::SelfLower;
    }

    // `ghost let ..;` or `ghost x = e;`: the statement, the owner of a CT_GHOST record, its span from
    // the word `ghost`.
    fn parse_ghost_stmt(self: &mut Self) NodeId {
        let at = self.raw_peek().start();
        self.advance();
        self.spec += 1;
        let s = self.parse_statement_inner();
        self.spec -= 1;
        if s == NODE_NONE {
            return s;
        }
        let k = self.ast.at_const(s).kind;
        if k != NodeKind::NODE_LET && (k != NodeKind::NODE_EXPRESSION_STATEMENT || self.ast.at_const(
            self.ast.at_const(s).as_data.single.value,
        ).kind != NodeKind::NODE_ASSIGNMENT) {
            self.errors.emit_span(
                dc::SYNTAX_ERROR,
                Span::new(at, at + 5),
                String::from_str("'ghost' starts a 'let' or an assignment"),
            );
            return s;
        }
        let mut cs = Vector::<Contract>::new();
        cs.push(Contract { owner: NODE_NONE, binder: NODE_NONE, expr: NODE_NONE, kind: CT_GHOST, at: at });
        self.ast.set_contracts(s, &cs);
        self.ast.at(s).span.start = at;
        return s;
    }

    // Whether the next token starts a function's contract clause.
    const fn at_fn_contract(self: &Self) bool {
        return self.at_word("requires") || self.at_word("ensures") || self.at_word("decreases") || self.at_word(
            "panics",
        );
    }

    // One clause's conditions after its keyword: `E, E` (a comma continues only `requires` and
    // `invariant`), each pushed as a `Contract` of `kind`; `ensures` may bind the result first (`|r| E`).
    // `panics` takes `if` before its condition.
    fn parse_contract_clause(self: &mut Self, kind: u32, out: &mut Vector<Contract>) {
        let at = self.raw_peek().start();
        self.advance();
        if kind == CT_PANICS {
            self.expect(TokenType::If, "'if'");
        }
        self.spec += 1;
        self.parse_clause_conditions(kind, at, out);
        self.spec -= 1;
    }

    fn parse_clause_conditions(self: &mut Self, kind: u32, at: u32, out: &mut Vector<Contract>) {
        loop {
            let mut binder = NODE_NONE;
            if kind == CT_ENSURES && self.match(TokenType::Pipe) {
                let name = self.identifier();
                binder = self.mk(
                    NodeKind::NODE_PARAMETER,
                    self.node_span(name),
                    NodeAs { parameter: ParameterData { name: name } },
                );
                self.expect(TokenType::Pipe, "'|'");
            }
            let expr = self.parse_condition_expression();
            out.push(Contract { owner: NODE_NONE, binder: binder, expr: expr, kind: kind, at: at });
            if kind == CT_ENSURES || kind == CT_DECREASES || kind == CT_PANICS || out.len() >= PARSE_MAX_CONTRACTS || !self.match(
                TokenType::Comma,
            ) {
                return;
            }
        }
    }

    // A function's contract clauses, after its `where` clause, in any order.
    fn parse_fn_contracts(self: &mut Self, out: &mut Vector<Contract>) {
        while self.at_fn_contract() && out.len() < PARSE_MAX_CONTRACTS {
            let kind = if self.at_word("requires") {
                CT_REQUIRES
            } else if self.at_word("ensures") {
                CT_ENSURES
            } else if self.at_word("panics") {
                CT_PANICS
            } else {
                CT_DECREASES
            };
            self.parse_contract_clause(kind, out);
        }
    }

    // A loop's `invariant` and `decreases` clauses, after its header.
    fn parse_loop_invariants(self: &mut Self, out: &mut Vector<Contract>) {
        while (self.at_word("invariant") || self.at_word("decreases")) && out.len() < PARSE_MAX_CONTRACTS {
            let kind = pick(self.at_word("invariant"), CT_INVARIANT, CT_DECREASES);
            self.parse_contract_clause(kind, out);
        }
    }

    pub(package) fn parse_where_clause(self: &mut Self) NodeList {
        if !self.match(TokenType::Where) {
            return NodeList { start: 0, len: 0 };
        }
        let mark = self.ast.mark();
        loop {
            let start = self.raw_peek().start();
            // `where 'a: 'b` -- a lifetime on the LHS; bounds are then lifetimes only.
            let lhs_is_lifetime = self.check(TokenType::Label);
            let ty = if lhs_is_lifetime {
                self.parse_lifetime()
            } else {
                self.parse_type()
            };
            self.expect(TokenType::Colon, "':'");
            let bounds = if lhs_is_lifetime {
                self.parse_lifetime_bounds()
            } else {
                self.parse_bounds()
            };
            self.ast.push(
                self.fin(
                    NodeKind::NODE_WHERE_PREDICATE,
                    start,
                    NodeAs { where_predicate: WherePredicateData { ty: ty, bounds: bounds } },
                ),
            );
            if !self.match(TokenType::Comma) || self.check(TokenType::LeftBrace) || self.check(TokenType::Semicolon) {
                break;
            }
        }
        return self.ast.commit(mark);
    }

    pub(package) fn parse_parameter_name(self: &mut Self) NodeId {
        if self.match(TokenType::SelfLower) {
            let token = self.tokens[self.current - 1];
            return self.make_name(token.span());
        }
        return self.binder_name();
    }

    // A binding name with an optional `mut`: the name node carries the mutability.
    fn binder_name(self: &mut Self) NodeId {
        let is_mut = self.match(TokenType::Mut);
        let id = self.identifier();
        if is_mut && id != NODE_NONE {
            self.ast.at(id).as_data.name.is_mutable = true;
        }
        return id;
    }

    pub(package) fn parse_parameters(self: &mut Self, out_variadic: &mut bool) NodeList {
        self.expect(TokenType::LeftParen, "'('");
        let params_mark = self.ast.mark();
        // A `{` where a parameter or a comma belongs is the body after a list missing its `)`: the list
        // ends there, so recovery does not take the body and the items after it as parameters.
        while !self.check(TokenType::RightParen) && !self.check(TokenType::LeftBrace) && !self.at_end() {
            if self.match(TokenType::Ellipsis) {
                *out_variadic = true;
                break;
            }
            let names_mark = self.ast.mark();
            self.ast.push(self.parse_parameter_name());
            while !self.check(TokenType::Colon) && !self.check(TokenType::LeftBrace) && !self.at_end() {
                self.expect(TokenType::Comma, "','");
                if self.check(TokenType::RightParen) {
                    break;
                }
                self.ast.push(self.parse_parameter_name());
            }
            let names = self.ast.commit(names_mark);
            self.expect(TokenType::Colon, "':'");
            let ty = self.parse_type();
            for i in 0..names.len {
                let name = self.ast.list(names)[i as usize];
                let span_start = self.node_span(name).start;
                let span_end = self.node_span(ty).end;
                let is_mutable = self.ast.at_const(name).as_name().is_mutable;
                let param = self.mk(
                    NodeKind::NODE_PARAMETER,
                    Span::new(span_start, span_end),
                    NodeAs { parameter: ParameterData { name: name, ty: ty, is_mutable: is_mutable } },
                );
                self.ast.push(param);
            }
            if !self.match(TokenType::Comma) {
                break;
            }
        }
        self.expect(TokenType::RightParen, "')'");
        return self.ast.commit(params_mark);
    }

    // The result of a function or a function type: none, one type, or a parenthesized list. A list of
    // two or more is one result, their tuple (`(A, B)` is the tuple type `(A, B)`). Named results
    // (`(a: A, b: B)`, all or none) also go to `named`, and the result is their types' (tuple) type.
    pub(package) fn parse_function_returns(self: &mut Self, named: &mut NodeList) NodeList {
        if !self.check(TokenType::LeftParen) && !Parser::is_type_start(self.peek_type()) || self.at_fn_contract() {
            return NodeList { start: 0, len: 0 };
        }
        let mark = self.ast.mark();
        let open = self.raw_peek().start();
        if !self.match(TokenType::LeftParen) {
            self.ast.push(self.parse_type());
            return self.ast.commit(mark);
        }
        while !self.check(TokenType::RightParen) && !self.at_end() {
            if Parser::is_identifier_token(self.peek_type()) {
                let start = self.raw_peek().start();
                let head = self.identifier();
                if self.match(TokenType::Colon) {
                    let ty = self.parse_type();
                    self.ast.push(
                        self.mk(
                            NodeKind::NODE_PARAMETER,
                            Span::new(start, self.node_span(ty).end),
                            NodeAs { parameter: ParameterData { name: head, ty: ty } },
                        ),
                    );
                } else {
                    let tp = self.parse_type_path_after(head, start);
                    self.ast.push(tp);
                }
            } else {
                self.ast.push(self.parse_type());
            }
            if !self.match(TokenType::Comma) {
                break;
            }
        }
        let returns = self.ast.commit(mark);
        self.expect(TokenType::RightParen, "')'");
        let mut nnamed: u32 = 0;
        for i in 0..returns.len {
            nnamed += (self.ast.at_const(self.ast.list(returns)[i as usize]).kind == NodeKind::NODE_PARAMETER) as u32;
        }
        if returns.len == 1 && nnamed == 0 {
            self.error_here("a single unnamed return type must not be parenthesized");
        }
        if nnamed != 0 && nnamed != returns.len {
            self.error_here("either all return values are named or none");
        }
        if nnamed == returns.len {
            *named = returns;
        }
        let tm = self.ast.mark();
        for i in 0..returns.len {
            self.ast.push(self.ast.slot_type_node(self.ast.list(returns)[i as usize]));
        }
        let types = self.ast.commit(tm);
        if types.len < 2 {
            return types;
        }
        let tuple = self.fin(
            NodeKind::NODE_TUPLE_TYPE,
            open,
            NodeAs { array_literal: ArrayLiteralData { elements: types } },
        );
        let om = self.ast.mark();
        self.ast.push(tuple);
        return self.ast.commit(om);
    }

    /// `pinned`: the body must stay in the module arena (`const fn`); a generic function, an
    /// interface member and a generic extend's member are pinned here as well.
    pub(package) fn parse_function(self: &mut Self, require_body: bool, pinned: bool) NodeId {
        let start = self.raw_peek().start();
        let omark = self.olds.len();
        let lemma = replace(&mut self.lemma_next, false);
        if !lemma {
            self.expect(TokenType::Fn, "'fn'");
        }
        let mut name = self.callable_name();
        if self.in_extend && self.check(TokenType::Dot) && self.current + 1 < self.tokens.len() && self.text_is(
            self.tokens[self.current + 1],
            "name",
        ) {
            self.advance(); // '.'
            let nend = self.advance().end(); // 'name'
            name = self.mk(
                NodeKind::NODE_FIELD_NAME,
                Span::new(self.node_span(name).start, nend),
                NodeAs { single: SingleData { value: name } },
            );
        }
        let mut lifetimes = NodeList { start: 0, len: 0 };
        let generics = self.parse_generics_split(&mut lifetimes);
        let mut is_variadic = false;
        let params = self.parse_parameters(&mut is_variadic);
        let mut named = NodeList { start: 0, len: 0 };
        let returns = self.parse_function_returns(&mut named);
        if lemma && returns.len != 0 {
            self.error_here("a lemma has no return type");
        }
        let where_clause = self.parse_where_clause();
        // Go-style named returns: `(ret: bool)` binds `ret` in the body as an implicitly declared
        // `let mut ret: bool;` (definite assignment enforced by the usual uninitialized tracking),
        // and a bare `return;` returns the named bindings.
        let outer_nrets = replace(&mut self.nrets, Vector::<NodeId>::new());
        for i in 0..named.len {
            self.nrets.push(self.ast.list(named)[i as usize]);
        }
        let mut body = NODE_NONE;
        let mut defer_tok = u32::MAX;
        let outer_sink = self.ast.sink_body;
        self.ast.sink_body = !(pinned || self.pin_scope || generics.len != 0);
        // The clauses are body syntax: checked and lowered with the body, in its parameter scope.
        let mut contracts = Vector::<Contract>::new();
        self.parse_fn_contracts(&mut contracts);
        let intrinsic = replace(&mut self.intrinsic_next, false) && require_body;
        let ghost = replace(&mut self.ghost_next, false);
        if ghost && self.match(TokenType::Semicolon) {
            // A spec function or a lemma without a body: its contracts are axioms (`@trusted`).
        } else if intrinsic {
            // No written body: an empty block the lowering fills with the operation, so a bound call
            // or a function value has a body to call.
            let bstart = self.raw_peek().start();
            self.expect(TokenType::Semicolon, "';' (an '@intrinsic' function has no body)");
            body = self.fin(
                NodeKind::NODE_BLOCK,
                bstart,
                NodeAs { block: BlockData { statements: NodeList { start: 0, len: 0 } } },
            );
        } else if self.check(TokenType::LeftBrace) {
            let end = if self.defer_on && !self.ast.sink_body && self.spec == 0 && !ghost {
                self.block_end()
            } else {
                0
            };
            if end != 0 {
                defer_tok = self.current as u32;
                self.current = end;
                body = BODY_DEFERRED;
            } else {
                let outer_defer = replace(&mut self.defer_on, false);
                body = self.parse_block();
                self.defer_on = outer_defer;
            }
        } else if require_body {
            self.error_here("expected function body");
        }
        // An interface's method and an extern function (`@trusted`) may state contracts without a body;
        // an intrinsic cannot.
        if contracts.len() != 0 && intrinsic {
            self.error_here("an intrinsic function cannot have a contract");
        }
        if self.nrets.len() != 0 && body != NODE_NONE && body != BODY_DEFERRED {
            self.bind_named_returns(body);
        }
        // Each `old(e)` of the function, in its clauses or its body, is a CT_OLD record of it.
        for i in omark..self.olds.len() {
            let o = self.olds[i];
            contracts.push(
                Contract { owner: NODE_NONE, binder: NODE_NONE, expr: o, kind: CT_OLD, at: self.node_span(o).start },
            );
        }
        self.olds.truncate(omark);
        self.ast.sink_body = outer_sink;
        self.nrets = outer_nrets;
        let __decl = self.mk_ext(
            NodeKind::NODE_FUNCTION,
            Span::new(
                start,
                if body != NODE_NONE && body != BODY_DEFERRED {
                    self.node_span(body).end
                } else {
                    self.previous_end()
                },
            ),
            NodeExt {
                function: FunctionData {
                    name: name,
                    generics: generics,
                    params: params,
                    returns: returns,
                    named_returns: named,
                    where_clause: where_clause,
                    body: body,
                    flags: pick(is_variadic, FN_VARIADIC, 0) | pick(intrinsic, FN_INTRINSIC, 0),
                },
            },
        );
        self.ast.set_lifetimes(__decl, lifetimes);
        if body == BODY_DEFERRED {
            let clo = self.dcons.len() as u32;
            for i in 0..contracts.len() {
                self.dcons.push(contracts[i]);
            }
            self.defers.push(
                Deferred { func: __decl, tok: defer_tok, pin: self.pin_scope, clo: clo, chi: self.dcons.len() as u32 },
            );
        } else {
            self.ast.set_contracts(__decl, &contracts);
        }
        for w in 0..where_clause.len {
            self.ast.where_bounds.push(WhereBound { func: __decl, pred: self.ast.list(where_clause)[w as usize] });
        }
        return __decl;
    }

    // A fresh identifier with the name and span of the named return `r`.
    fn nret_name(self: &mut Self, r: NodeId) NodeId {
        let name = *self.ast.at_const(self.ast.at_const(r).as_data.parameter.name);
        return self.mk(NodeKind::NODE_IDENTIFIER, name.span, NodeAs { name: NameData { text: name.as_data.name.text } });
    }

    // Prepend one synthetic `let mut <name>: <ty>;` per named return to `body`'s statements. The
    // let/name spans are the SIGNATURE spans (before the block starts): downstream stages treat them
    // as ordinary uninitialized bindings, and the formatter skips pre-block statements when printing.
    fn bind_named_returns(self: &mut Self, body: NodeId) {
        let mut lets = Vector::<NodeId>::new();
        self.named_lets(&mut lets);
        self.prepend_stmts(body, &lets);
    }

    // Into `out`, one `let mut <name>: <ty>;` per named return.
    fn named_lets(self: &mut Self, out: &mut Vector<NodeId>) {
        for i in 0..self.nrets.len() {
            let r = *self.nrets.at(i);
            let nm = self.nret_name(r);
            let ty = self.ast.at_const(r).as_data.parameter.ty;
            let rspan = self.ast.at_const(r).span;
            out.push(
                self.mk(NodeKind::NODE_LET, rspan, NodeAs { let_stmt: LetData { name: nm, ty: ty, is_mutable: true } }),
            );
        }
    }

    // Put statements `lets` before block `body`'s.
    fn prepend_stmts(self: &mut Self, body: NodeId, lets: &Vector<NodeId>) {
        let stmts = self.ast.at_const(body).as_data.block.statements;
        let mark = self.ast.mark();
        for i in 0..lets.len() {
            self.ast.push(lets[i]);
        }
        for i in 0..stmts.len {
            self.ast.push(self.ast.list(stmts)[i as usize]);
        }
        let ns = self.ast.commit(mark);
        self.ast.at(body).as_data.block.statements = ns;
    }

    fn parse_field_i(self: &mut Self, is_ghost: &mut bool) NodeId {
        let mut fattrs = self.parse_attributes(4);
        self.reject_derive_here();
        // span starts AFTER the attributes: the formatter prints them as leading trivia from the
        // inter-field gap, so the field's own span must not swallow them
        let start = self.raw_peek().start();
        let vis = self.parse_vis();
        // `[pub] ghost name: T`: a field only ghost code reads, which a struct holds (`ghosts`).
        if self.at_word("ghost") && self.current + 2 < self.tokens.len() && self.tokens[self.current + 1].kind() == TokenType::Identifier && self.tokens[self.current + 2].kind() == TokenType::Colon {
            let at = self.raw_peek().start();
            self.advance();
            *is_ghost = true;
            if !self.ghost_ok {
                self.errors.emit_span(
                    dc::SYNTAX_ERROR,
                    Span::new(at, at + 5),
                    String::from_str("a ghost field belongs to a struct"),
                );
            }
        }
        let mut name = self.identifier();
        if self.check(TokenType::Dot) && self.current + 1 < self.tokens.len() && self.text_is(
            self.tokens[self.current + 1],
            "name",
        ) {
            self.advance(); // '.'
            let nend = self.advance().end(); // 'name'
            name = self.mk(
                NodeKind::NODE_FIELD_NAME,
                Span::new(self.node_span(name).start, nend),
                NodeAs { single: SingleData { value: name } },
            );
        }
        self.expect(TokenType::Colon, "':'");
        let ty = self.parse_type();
        let fid = self.mk(
            NodeKind::NODE_FIELD,
            Span::new(start, self.node_span(ty).end),
            NodeAs { field: FieldData { name: name, ty: ty, vis: vis } },
        );
        // `@import("select")` on a header type's field names its C member, which a Super-C keyword
        // cannot spell. `@ordered` keeps the field among the struct's first ones (`layout::Svc::ordered_prefix`);
        // `@owned` marks a raw pointer field's buffer as the struct's own.
        let pin = self.in_extern && fattrs.len() == 1 && fattrs[0].kind == AttrKind::ATTR_IMPORT as u8;
        let mut known = true;
        for i in 0..fattrs.len() {
            let fk = fattrs[i].kind;
            known = known && (fk == AttrKind::ATTR_ORDERED as u8 || fk == AttrKind::ATTR_OWNED as u8 || fk == AttrKind::ATTR_COUNTER as u8 || fk == AttrKind::ATTR_COUNTER_LOCK as u8);
        }
        if pin {
            self.ast.has_member_pins = true;
        } else if !known {
            let sp0 = self.ast.at_const(fid).span;
            self.errors.emit_span(
                dc::ONLY_REFLECT_APPLIES_FIELD_DECLARATION_IMPORT,
                sp0,
                format(
                    "only '@reflect', '@ordered', '@owned', '@counter' and '@counter_lock' apply to a field declaration, and '@import' to a field of an 'extern \"C\"' struct or union",
                ),
            );
        }
        self.add_attrs_to(&mut fattrs, fid);
        return fid;
    }

    pub(package) fn parse_fields(self: &mut Self) NodeList {
        let mark = self.ast.mark();
        while !self.check(TokenType::RightBrace) && !self.at_end() {
            let mut is_ghost = false;
            let f = self.parse_field_i(&mut is_ghost);
            if is_ghost {
                if self.ghost_ok {
                    self.ghosts.push(f);
                }
            } else {
                self.ast.push(f);
            }
            if !self.match(TokenType::Comma) {
                break;
            }
        }
        return self.ast.commit(mark);
    }

    // Parse `{ ... }` items inside a struct body or struct-body `NODE_FIELD_FOR`/`NODE_FIELD_IF`:
    // regular fields, `inline for` field generators, and (when `in_for`) `if`/`else` guards.
    fn parse_struct_field_items(self: &mut Self, in_for: bool, is_gen: &mut bool) NodeList {
        let mark = self.ast.mark();
        while !self.check(TokenType::RightBrace) && !self.at_end() {
            if self.check(TokenType::InlineFor) {
                *is_gen = true;
                self.ast.push(self.parse_field_for(0, is_gen));
                let _ = self.match(TokenType::Comma);
                continue;
            }
            if in_for && self.check(TokenType::If) {
                self.ast.push(self.parse_field_if(0, is_gen));
                let _ = self.match(TokenType::Comma);
                continue;
            }
            let mut is_ghost = false;
            let f = self.parse_field_i(&mut is_ghost);
            if is_ghost {
                if self.ghost_ok {
                    self.ghosts.push(f);
                }
            } else {
                self.ast.push(f);
            }
            if !self.match(TokenType::Comma) {
                break;
            }
        }
        return self.ast.commit(mark);
    }

    // Parse `inline for <ident> in <iterable> { <items> }` in a struct body (`mode == 0`),
    // a struct initializer (`mode == 1`), or an `extend` block (`mode == 2`).
    fn parse_field_for(self: &mut Self, mode: u8, is_gen: &mut bool) NodeId {
        self.ast.has_gen_syntax = true;
        let start = self.raw_peek().start();
        self.advance(); // InlineFor
        self.expect(TokenType::For, "'for'");
        let binding = self.identifier();
        self.expect(TokenType::In, "'in'");
        let iterable = self.parse_range_mode(RangeContext::RANGE_FOR, ExpressionGrammar::EXPR_CONDITION);
        let bstart = self.raw_peek().start();
        self.expect(TokenType::LeftBrace, "'{'");
        let outer_pin = self.pin_scope;
        if mode == 2 {
            self.pin_scope = true;
        }
        let mut dummy_base = NODE_NONE;
        let items = if mode == 1 {
            self.parse_init_field_items(true, &mut dummy_base)
        } else if mode == 2 {
            self.parse_extend_items(true, is_gen)
        } else {
            self.parse_struct_field_items(true, is_gen)
        };
        self.pin_scope = outer_pin;
        self.expect(TokenType::RightBrace, "'}'");
        let body = self.fin(NodeKind::NODE_BLOCK, bstart, NodeAs { block: BlockData { statements: items } });
        return self.mk_ext(
            NodeKind::NODE_FIELD_FOR,
            Span::new(start, self.node_span(body).end),
            NodeExt { for_stmt: ForData { binding: binding, iterable: iterable, body: body } },
        );
    }

    // Parse `if <cond> { <items> } [else if ... | else { <items> }]` inside a `NODE_FIELD_FOR`.
    fn parse_field_if(self: &mut Self, mode: u8, is_gen: &mut bool) NodeId {
        let start = self.raw_peek().start();
        self.advance(); // If
        let cond = self.parse_condition_expression();
        let tstart = self.raw_peek().start();
        self.expect(TokenType::LeftBrace, "'{'");
        let mut dummy_base = NODE_NONE;
        let titems = if mode == 1 {
            self.parse_init_field_items(true, &mut dummy_base)
        } else if mode == 2 {
            self.parse_extend_items(true, is_gen)
        } else {
            self.parse_struct_field_items(true, is_gen)
        };
        self.expect(TokenType::RightBrace, "'}'");
        let then_br = self.fin(NodeKind::NODE_BLOCK, tstart, NodeAs { block: BlockData { statements: titems } });
        let mut else_br = NODE_NONE;
        if self.match(TokenType::Else) {
            if self.check(TokenType::If) {
                else_br = self.parse_field_if(mode, is_gen);
            } else {
                let estart = self.raw_peek().start();
                self.expect(TokenType::LeftBrace, "'{'");
                let mut dummy_base2 = NODE_NONE;
                let eitems = if mode == 1 {
                    self.parse_init_field_items(true, &mut dummy_base2)
                } else if mode == 2 {
                    self.parse_extend_items(true, is_gen)
                } else {
                    self.parse_struct_field_items(true, is_gen)
                };
                self.expect(TokenType::RightBrace, "'}'");
                else_br = self.fin(NodeKind::NODE_BLOCK, estart, NodeAs { block: BlockData { statements: eitems } });
            }
        }
        let end_pos = if else_br != NODE_NONE {
            self.node_span(else_br).end
        } else {
            self.node_span(then_br).end
        };
        return self.mk(
            NodeKind::NODE_FIELD_IF,
            Span::new(start, end_pos),
            NodeAs { if_stmt: IfData { condition: cond, then_branch: then_br, else_branch: else_br } },
        );
    }

    // A struct's fields between its braces, its ghost fields apart (`ghosts`).
    fn parse_struct_fields(self: &mut Self, ghosts: &mut Vector<NodeId>, is_gen: &mut bool) NodeList {
        let ok = replace(&mut self.ghost_ok, true);
        let held = replace(&mut self.ghosts, Vector::<NodeId>::new());
        let members = self.parse_struct_field_items(false, is_gen);
        *ghosts = replace(&mut self.ghosts, held);
        self.ghost_ok = ok;
        return members;
    }

    pub(package) fn parse_struct(self: &mut Self) NodeId {
        let start = self.raw_peek().start();
        let is_union = self.check(TokenType::Union);
        self.advance();
        let name = self.identifier();
        let mut lifetimes = NodeList { start: 0, len: 0 };
        let generics = self.parse_generics_split(&mut lifetimes);
        // The invariants, before the fields' braces, and the first `self` they read.
        let mut invariants = Vector::<Contract>::new();
        let tstart = self.current;
        while self.at_word("invariant") && invariants.len() < PARSE_MAX_CONTRACTS {
            self.parse_contract_clause(CT_TYPE_INVARIANT, &mut invariants);
        }
        self.inv_self = Span::empty();
        for i in tstart..self.current {
            if self.tokens[i].kind() == TokenType::SelfLower {
                self.inv_self = self.tokens[i].span();
                break;
            }
        }
        if invariants.len() != 0 && self.inv_self.end == 0 {
            self.errors.emit_span(
                dc::INVARIANT_READS_SELF,
                Span::new(invariants[0].at, invariants[0].at),
                format("a struct's invariant states a fact of its value: it reads 'self'"),
            );
        }
        let mut members = NodeList { start: 0, len: 0 };
        let mut ghosts = Vector::<NodeId>::new();
        let mut is_tuple = false;
        let mut is_gen = false;
        if invariants.len() != 0 {
            self.expect(TokenType::LeftBrace, "'{' (a struct with invariants names its fields)");
            members = self.parse_struct_fields(&mut ghosts, &mut is_gen);
            self.expect(TokenType::RightBrace, "'}'");
        } else if self.match(TokenType::LeftParen) {
            members = self.parse_comma_types(TokenType::RightParen);
            is_tuple = true;
            self.expect(TokenType::RightParen, "')'");
            self.expect(TokenType::Semicolon, "';'");
        } else if !self.match(TokenType::Semicolon) {
            self.expect(TokenType::LeftBrace, "'{'");
            members = self.parse_struct_fields(&mut ghosts, &mut is_gen);
            self.expect(TokenType::RightBrace, "'}'");
        }
        if is_gen && (is_union || self.in_extern) {
            self.errors.emit_span(
                dc::SYNTAX_ERROR,
                Span::new(start, self.previous_end()),
                String::from_str("'inline for' field generation is only allowed in a non-extern struct"),
            );
        }
        let gm = self.ast.mark();
        for j in 0..ghosts.len() {
            self.ast.push(ghosts[j]);
        }
        let glist = self.ast.commit(gm);
        let decl = self.fin_ext(
            NodeKind::NODE_STRUCT,
            start,
            NodeExt {
                aggregate: AggregateData {
                    name: name,
                    generics: generics,
                    members: members,
                    is_tuple: is_tuple,
                    is_generative: is_gen,
                },
            },
        );
        self.ast.set_lifetimes(decl, lifetimes);
        self.ast.set_contracts(decl, &invariants);
        self.ast.set_ghosts(decl, glist);
        return decl;
    }

    pub(package) fn parse_variant(self: &mut Self) NodeId {
        let mut vattrs = self.parse_attributes(4);
        self.reject_derive_here();
        let start = self.raw_peek().start();
        let saved_metas = replace(&mut self.pending_metas, Vector::<MetaAttr>::new());
        let saved_customs = replace(&mut self.pending_custom_attrs, Vector::<CustomAttr>::new());
        let name = self.identifier();
        let mut payload = NodeList { start: 0, len: 0 };
        let mut struct_payload = false;
        let mut value = NODE_NONE;
        if self.match(TokenType::LeftParen) {
            payload = self.parse_comma_types(TokenType::RightParen);
            self.expect(TokenType::RightParen, "')'");
        } else if self.match(TokenType::LeftBrace) {
            struct_payload = true;
            payload = self.parse_fields();
            self.expect(TokenType::RightBrace, "'}'");
        } else if self.match(TokenType::Equal) {
            value = self.parse_expression();
        }
        let vid = self.fin(
            NodeKind::NODE_VARIANT,
            start,
            NodeAs {
                variant: VariantData { name: name, payload: payload, struct_payload: struct_payload, value: value },
            },
        );
        if vattrs.len() > 0 {
            let sp0 = self.ast.at_const(vid).span;
            self.errors.emit_span(
                dc::ONLY_REFLECT_APPLIES_VARIANT_DECLARATION,
                sp0,
                format("only '@reflect' applies to a variant declaration"),
            );
        }
        self.pending_metas = saved_metas;
        self.pending_custom_attrs = saved_customs;
        self.add_attrs_to(&mut vattrs, vid);
        return vid;
    }

    pub(package) fn parse_enum(self: &mut Self) NodeId {
        let start = self.raw_peek().start();
        self.advance();
        let name = self.identifier();
        let mut lifetimes = NodeList { start: 0, len: 0 };
        let generics = self.parse_generics_split(&mut lifetimes);
        self.expect(TokenType::LeftBrace, "'{'");
        let mark = self.ast.mark();
        while !self.check(TokenType::RightBrace) && !self.at_end() {
            self.ast.push(self.parse_variant());
            if !self.match(TokenType::Comma) {
                break;
            }
        }
        let variants = self.ast.commit(mark);
        self.expect(TokenType::RightBrace, "'}'");
        let __decl = self.fin_ext(
            NodeKind::NODE_ENUM,
            start,
            NodeExt { aggregate: AggregateData { name: name, generics: generics, members: variants } },
        );
        self.ast.set_lifetimes(__decl, lifetimes);
        return __decl;
    }

    pub(package) fn parse_type_alias(self: &mut Self, opaque: bool) NodeId {
        let start = self.raw_peek().start();
        self.expect(TokenType::Type, "'type'");
        let name = self.identifier();
        // A type alias -- including an ASSOCIATED type in an interface -- may be parameterised by a
        // lifetime (`type Item<'a>;`). That is what a lending iterator needs: each item borrows the
        // iterator for a lifetime the impl chooses per call rather than one fixed by the interface.
        // Parsed on BOTH paths: an interface's associated type takes the `opaque` route (no `= type`),
        // and that is exactly where a GAT is declared. With no `<` this reads nothing, so an opaque FFI
        // type is unaffected.
        let mut lifetimes = NodeList { start: 0, len: 0 };
        let generics = self.parse_generics_split(&mut lifetimes);
        let mut ty = NODE_NONE;
        if !opaque || self.match(TokenType::Equal) {
            if !opaque {
                self.expect(TokenType::Equal, "'='");
            }
            ty = self.parse_type();
        }
        self.expect(TokenType::Semicolon, "';'");
        let alias = self.fin(
            NodeKind::NODE_TYPE_ALIAS,
            start,
            NodeAs { type_alias: TypeAliasData { name: name, generics: generics, ty: ty } },
        );
        self.ast.set_lifetimes(alias, lifetimes);
        return alias;
    }

    pub(package) fn parse_const(self: &mut Self) NodeId {
        let start = self.raw_peek().start();
        self.advance();
        if self.check(TokenType::Fn) {
            self.error_here("'const fn' is only allowed at item scope");
        }
        return self.parse_const_after(start);
    }

    // `unsafe` peeked at item scope: `unsafe fn`, `unsafe const fn`, or `unsafe extend`. A function's calls
    // then require an unsafe context (the same contract as extern "C" fns); an extend's CONFORMANCE is the
    // unsafe part -- it asserts a property the compiler cannot derive, so the author carries the proof.
    // LL(1): each step decides on one token (`fn` | `const` | `extend`, then `fn`). `const unsafe fn` parses
    // too, via parse_const_or_fn; the formatter prints the canonical `unsafe const` order.
    pub(package) fn parse_unsafe_fn(self: &mut Self) NodeId {
        let start = self.raw_peek().start();
        self.advance();
        if self.check(TokenType::Extend) {
            let e = self.parse_extend();
            if e != NODE_NONE {
                self.ast.ext_mut(e).extend_def.is_unsafe = true;
                self.ast.at(e).span.start = start;
            }
            return e;
        }
        let is_const = self.match(TokenType::Const);
        if !self.check(TokenType::Fn) {
            self.error_here("expected 'fn', 'const fn' or 'extend' after 'unsafe' at item scope");
            return NODE_NONE;
        }
        return self.parse_qualified_fn(start, is_const, true);
    }

    // A function after its `const`/`unsafe` qualifiers, which start at `start`.
    fn parse_qualified_fn(self: &mut Self, start: u32, is_const: bool, is_unsafe: bool) NodeId {
        let f = self.parse_function(true, is_const);
        self.ast.ext_mut(f).function.set(FN_CONST, is_const);
        self.ast.ext_mut(f).function.set(FN_UNSAFE, is_unsafe);
        self.ast.at(f).span.start = start;
        return f;
    }

    // `const` already consumed: a single-token branch decides const fn / const unsafe fn / const
    // declaration (LL(1): `fn` | `unsafe` | identifier, then `unsafe` commits to `fn`).
    pub(package) fn parse_const_or_fn(self: &mut Self) NodeId {
        let start = self.raw_peek().start();
        self.advance();
        if self.check(TokenType::Fn) {
            return self.parse_qualified_fn(start, true, false);
        }
        if self.match(TokenType::Unsafe) {
            if !self.check(TokenType::Fn) {
                self.error_here("expected 'fn' after 'const unsafe'");
                return NODE_NONE;
            }
            return self.parse_qualified_fn(start, true, true);
        }
        return self.parse_const_after(start);
    }

    // A closure's block body: the enclosing function's named returns do not apply inside it.
    fn parse_closure_block(self: &mut Self) NodeId {
        let outer_nrets = replace(&mut self.nrets, Vector::<NodeId>::new());
        let body = self.parse_block();
        self.nrets = outer_nrets;
        return body;
    }

    fn parse_const_after(self: &mut Self, start: u32) NodeId {
        let name = self.identifier();
        self.expect(TokenType::Colon, "':'");
        let ty = self.parse_type();
        self.expect(TokenType::Equal, "'='");
        let value = self.parse_expression();
        self.expect(TokenType::Semicolon, "';'");
        return self.fin(
            NodeKind::NODE_CONST,
            start,
            NodeAs { const_def: ConstData { name: name, ty: ty, value: value } },
        );
    }

    // `static mut NAME: T = VALUE`, then its `invariant` clauses, which read the static.
    pub(package) fn parse_static(self: &mut Self) NodeId {
        let start = self.raw_peek().start();
        self.advance();
        if !self.match(TokenType::Mut) {
            self.error_here("expected 'mut' after 'static' (immutable module-level data is a 'const')");
        }
        let name = self.identifier();
        self.expect(TokenType::Colon, "':'");
        self.static_ty = self.current;
        let ty = self.parse_type();
        self.expect(TokenType::Equal, "'='");
        self.static_val = self.current;
        let value = self.parse_expression();
        let mut invariants = Vector::<Contract>::new();
        let istart = self.current;
        while self.at_word("invariant") && invariants.len() < PARSE_MAX_CONTRACTS {
            self.parse_contract_clause(CT_TYPE_INVARIANT, &mut invariants);
        }
        self.expect(TokenType::Semicolon, "';'");
        let c = self.fin(
            NodeKind::NODE_CONST,
            start,
            NodeAs { const_def: ConstData { name: name, ty: ty, value: value, is_static_mut: true } },
        );
        if invariants.len() != 0 {
            let nt = self.node_span(name);
            let nm = self.source.slice(nt.start as usize, nt.end as usize);
            let mut reads = false;
            for i in istart..self.current {
                reads = reads || self.tokens[i].kind() == TokenType::Identifier && self.text_is(self.tokens[i], nm);
            }
            if !reads {
                self.errors.emit_span(
                    dc::INVARIANT_READS_SELF,
                    Span::new(invariants[0].at, invariants[0].at),
                    format("a static's invariant states a fact of its value: it reads the static"),
                );
            }
            self.ast.set_contracts(c, &invariants);
        }
        return c;
    }

    pub(package) fn parse_static_assert(self: &mut Self) NodeId {
        let start = self.raw_peek().start();
        self.advance();
        self.expect(TokenType::LeftParen, "'('");
        let cond = self.parse_expression();
        let mut msg = NODE_NONE;
        if self.match(TokenType::Comma) {
            if self.check(TokenType::StringLiteral) {
                msg = self.literal();
            } else {
                self.error_here("static_assert message must be a string literal");
            }
        }
        self.expect(TokenType::RightParen, "')'");
        self.expect(TokenType::Semicolon, "';'");
        return self.fin(
            NodeKind::NODE_STATIC_ASSERT,
            start,
            NodeAs { binary: BinaryData { op: Equal, left: cond, right: msg } },
        );
    }

    pub(package) fn parse_interface(self: &mut Self) NodeId {
        let start = self.raw_peek().start();
        self.advance();
        let name = self.identifier();
        let mut lifetimes = NodeList { start: 0, len: 0 };
        let generics = self.parse_generics_split(&mut lifetimes);
        let bounds = if self.match(TokenType::Colon) {
            self.parse_bounds()
        } else {
            NodeList { start: 0, len: 0 }
        };
        self.expect(TokenType::LeftBrace, "'{'");
        let mark = self.ast.mark();
        let outer_pin = self.pin_scope;
        self.pin_scope = true;
        while !self.check(TokenType::RightBrace) && !self.at_end() {
            if self.check(TokenType::Fn) {
                let f = self.parse_function(false, true);
                if self.ast.ext(f).function.body == NODE_NONE {
                    self.expect(TokenType::Semicolon, "';'");
                }
                self.ast.push(f);
            } else if self.check(TokenType::Unsafe) {
                // `unsafe fn` / `unsafe const fn` in an interface: the REQUIREMENT is unsafe, so every implementation
                // must be too (`check_method_qualifiers`), and so is every call through the bound. An interface whose contract the
                // compiler cannot check (a raw pointer that must stay valid, a lock the caller must already
                // hold) has nowhere else to say so. LL(1): one token after `unsafe`, then one after `const`.
                let ustart = self.raw_peek().start();
                self.advance();
                let uconst = self.match(TokenType::Const);
                if !self.check(TokenType::Fn) {
                    self.error_here("expected 'fn' or 'const fn' after 'unsafe' in an interface");
                } else {
                    let f = self.parse_function(false, true);
                    self.ast.ext_mut(f).function.set(FN_UNSAFE, true);
                    if uconst {
                        self.ast.ext_mut(f).function.set(FN_CONST, true);
                    }
                    self.ast.at(f).span.start = ustart;
                    if self.ast.ext(f).function.body == NODE_NONE {
                        self.expect(TokenType::Semicolon, "';'");
                    }
                    self.ast.push(f);
                }
            } else if self.check(TokenType::Const) {
                let cstart = self.raw_peek().start();
                self.advance();
                if !self.check(TokenType::Fn) {
                    self.error_here("expected 'fn' after 'const' in an interface");
                } else {
                    let f = self.parse_function(false, true);
                    self.ast.ext_mut(f).function.set(FN_CONST, true);
                    self.ast.at(f).span.start = cstart;
                    if self.ast.ext(f).function.body == NODE_NONE {
                        self.expect(TokenType::Semicolon, "';'");
                    }
                    self.ast.push(f);
                }
            } else if self.check(TokenType::Type) {
                let ta = self.parse_type_alias(true);
                self.ast.push(ta);
            } else if self.at_ghost_fn() {
                // A spec function the interface's clauses state facts with (`Allocator::owns`), or a lemma, a
                // law of them (`Eq::equiv_trans`): each conformance defines it, or takes its default body.
                let sstart = self.raw_peek().start();
                let lemma = self.text_is(self.raw_peek(), "lemma");
                self.advance();
                self.lemma_next = lemma;
                self.ghost_next = true;
                self.spec += 1;
                let f = self.parse_function(false, true);
                self.spec -= 1;
                self.ast.ext_mut(f).function.set(pick(lemma, FN_LEMMA, FN_SPEC), true);
                self.ast.at(f).span.start = sstart;
                self.ast.push(f);
            } else {
                self.error_here("expected interface item");
                self.advance();
            }
        }
        self.pin_scope = outer_pin;
        let items = self.ast.commit(mark);
        self.expect(TokenType::RightBrace, "'}'");
        let __decl = self.fin_ext(
            NodeKind::NODE_INTERFACE,
            start,
            NodeExt { interface_def: InterfaceData { name: name, generics: generics, bounds: bounds, items: items } },
        );
        self.ast.set_lifetimes(__decl, lifetimes);
        self.ast.set_members(__decl, items);
        return __decl;
    }

    fn parse_extend_items(self: &mut Self, in_for: bool, is_gen: &mut bool) NodeList {
        let mark = self.ast.mark();
        while !self.check(TokenType::RightBrace) && !self.at_end() {
            if self.check(TokenType::InlineFor) {
                *is_gen = true;
                self.ast.push(self.parse_field_for(2, is_gen));
                continue;
            }
            if in_for && self.check(TokenType::If) {
                self.ast.push(self.parse_field_if(2, is_gen));
                continue;
            }
            let mut attrs = self.parse_attributes(16);
            self.reject_derive_here();
            let vis = self.parse_vis();
            if self.check(TokenType::Fn) {
                let f = self.parse_function(true, false);
                self.ast.ext_mut(f).function.vis = vis;
                self.reject_method_bench(&attrs, f);
                self.add_attrs_to(&mut attrs, f);
                self.ast.push(f);
            } else if self.check(TokenType::Unsafe) {
                let f = self.parse_unsafe_fn();
                if f != NODE_NONE {
                    self.ast.ext_mut(f).function.vis = vis;
                    self.reject_method_bench(&attrs, f);
                    self.add_attrs_to(&mut attrs, f);
                    self.ast.push(f);
                }
            } else if self.at_ghost_fn() {
                let f = self.parse_ghost_fn();
                self.ast.ext_mut(f).function.vis = vis;
                self.add_attrs_to(&mut attrs, f);
                self.ast.push(f);
            } else if self.check(TokenType::Type) && vis == VIS_PRIVATE {
                let ta = self.parse_type_alias(false);
                self.ast.push(ta);
            } else if self.check(TokenType::Const) {
                let cn = self.parse_const_or_fn();
                if cn != NODE_NONE {
                    if self.ast.at_const(cn).kind == NodeKind::NODE_FUNCTION {
                        self.ast.ext_mut(cn).function.vis = vis;
                        self.reject_method_bench(&attrs, cn);
                        self.add_attrs_to(&mut attrs, cn);
                    } else {
                        self.ast.at(cn).as_data.const_def.vis = vis;
                        self.add_attrs_to(&mut attrs, cn);
                    }
                    self.ast.push(cn);
                }
            } else {
                self.error_here(
                    if vis != VIS_PRIVATE {
                        "'pub' may only be applied to a function or const here"
                    } else {
                        "expected extension item"
                    },
                );
                self.advance();
            }
        }
        return self.ast.commit(mark);
    }

    pub(package) fn parse_extend(self: &mut Self) NodeId {
        let start = self.raw_peek().start();
        self.advance();
        let mut lifetimes = NodeList { start: 0, len: 0 };
        let generics = self.parse_generics_split(&mut lifetimes);
        let target = self.parse_type();
        let interface_type = if self.match(TokenType::As) {
            self.parse_type()
        } else {
            NODE_NONE
        };
        self.expect(TokenType::LeftBrace, "'{'");
        let outer_pin = self.pin_scope;
        let outer_ext = self.in_extend;
        self.pin_scope = generics.len != 0;
        self.in_extend = true;
        let mut is_gen = false;
        let items = self.parse_extend_items(false, &mut is_gen);
        self.pin_scope = outer_pin;
        self.in_extend = outer_ext;
        self.expect(TokenType::RightBrace, "'}'");
        // parse_unsafe_fn sets is_unsafe when an `unsafe` preceded this.
        let __decl = self.fin_ext(
            NodeKind::NODE_EXTEND,
            start,
            NodeExt {
                extend_def: ExtendData {
                    generics: generics,
                    interface_type: interface_type,
                    target_type: target,
                    items: items,
                    is_generative: is_gen,
                },
            },
        );
        self.ast.set_lifetimes(__decl, lifetimes);
        self.ast.set_members(__decl, items);
        return __decl;
    }

    // Header type `decl` (`what`: "a struct", "a union", "an enum") of an extern block whose header is
    // `header`: only a header can define the C type, since Super-C cannot see which header does.
    fn need_header(self: &mut Self, header: NodeId, decl: NodeId, what: str) {
        if header != NODE_NONE && self.node_span(header).end - self.node_span(header).start > 2 {
            return;
        }
        let sp = self.node_span(decl);
        self.errors.emit_span(
            dc::EXTERN_C_BLOCK_CHECKED_AGAINST_C,
            sp,
            if self.ast.at_const(decl).kind == NodeKind::NODE_CONST || self.ast.at_const(decl).kind == NodeKind::NODE_TYPE_ALIAS {
                format(
                    "{} of an 'extern \"C\"' block is checked against its C header: the block needs that header",
                    what,
                )
            } else {
                format("{} of an 'extern \"C\"' block is its C header's type: the block needs that header", what)
            },
        );
        self.errors.note(format("write 'extern \"C\" \"<header>.h\" {{ .. }}' with the header that defines it"));
    }

    pub(package) fn parse_extern(self: &mut Self) NodeId {
        let start = self.raw_peek().start();
        self.advance();
        let abi = if self.check(TokenType::StringLiteral) {
            self.literal()
        } else {
            NODE_NONE
        };
        if abi == NODE_NONE {
            self.error_here("expected ABI string");
        }
        let header = if self.check(TokenType::StringLiteral) {
            self.literal()
        } else {
            NODE_NONE
        };
        self.expect(TokenType::LeftBrace, "'{'");
        let mark = self.ast.mark();
        self.in_extern = true;
        while !self.check(TokenType::RightBrace) && !self.at_end() {
            let mut attrs = self.parse_attributes(16);
            self.reject_derive_here();
            let vis = self.parse_vis();
            if self.check(TokenType::Fn) {
                let f = self.parse_function(false, true);
                // The body of an `@unsafe(const)` function is its compile-time model; any other
                // extern function is only a declaration.
                let mut modeled = false;
                for i in 0..attrs.len() {
                    modeled = modeled || attrs[i].kind == AttrKind::ATTR_UNSAFE as u8 && (attrs[i].arg & UNSAFE_CONST) != 0;
                }
                let has_body = self.ast.ext(f).function.body != NODE_NONE;
                if has_body && !modeled {
                    let sp = self.node_span(f);
                    self.errors.emit_span(
                        dc::EXTERN_FUNCTION_DECLARATIONS_CANNOT_HAVE_BODY,
                        sp,
                        format("extern function declarations cannot have a body"),
                    );
                    self.errors.note(format("an '@unsafe(const)' extern function takes a body: its compile-time model"));
                } else if modeled && !has_body {
                    let sp = self.node_span(f);
                    self.errors.emit_span(
                        dc::UNSAFE_CONST_EXTERN_FUNCTION_NEEDS_BODY,
                        sp,
                        format(
                            "an '@unsafe(const)' extern function needs a body: the model compile-time evaluation runs",
                        ),
                    );
                }
                self.ast.ext_mut(f).function.vis = vis;
                self.ast.ext_mut(f).function.set(FN_EXTERN, true);
                self.add_attrs_to(&mut attrs, f);
                if !has_body {
                    self.expect(TokenType::Semicolon, "';'");
                }
                self.ast.push(f);
            } else if self.check(TokenType::Enum) {
                // Same contract as an extern struct: C declares the enum (`enum color`, or the
                // `@import` pin), this only names its constants.
                let ed = self.parse_enum();
                if ed != NODE_NONE {
                    self.ast.ext_mut(ed).aggregate.vis = vis;
                    self.ast.ext_mut(ed).aggregate.is_extern = true;
                    self.add_attrs_to(&mut attrs, ed);
                    self.need_header(header, ed, "an enum");
                    self.ast.push(ed);
                }
            } else if self.check(TokenType::Struct) || self.check(TokenType::Union) {
                // The HEADER defines this type and owns its layout; the members name some of its fields.
                // Codegen emits no definition and spells it the way C does (`struct tm`, or the
                // `@import` pin), which makes the binding's type the type the bound functions take.
                let is_union = self.check(TokenType::Union);
                let sd = self.parse_struct(); // one shape; `union` only sets the flag below
                if sd != NODE_NONE {
                    self.ast.ext_mut(sd).aggregate.is_union = is_union;
                    if self.ast.ext(sd).aggregate.generics.len != 0 {
                        let sp = self.node_span(sd);
                        self.errors.emit_span(
                            dc::EXTERN_TYPE_CANNOT_GENERIC_C_HAS,
                            sp,
                            format("an extern type cannot be generic: C has no such declaration to match"),
                        );
                    }
                    self.ast.ext_mut(sd).aggregate.vis = vis;
                    self.ast.ext_mut(sd).aggregate.is_extern = true;
                    self.add_attrs_to(&mut attrs, sd);
                    self.need_header(header, sd, pick(is_union, "a union", "a struct"));
                    self.ast.push(sd);
                }
            } else if self.check(TokenType::Type) {
                let ta = self.parse_type_alias(true);
                self.ast.at(ta).as_data.type_alias.vis = vis;
                // Attached, not dropped: `@import` on an opaque handle is what pins its C spelling.
                self.add_attrs_to(&mut attrs, ta);
                if self.ast.attr_of(ta, AttrKind::ATTR_LAYOUT) != null {
                    self.need_header(header, ta, "an opaque type with a '@layout'");
                }
                self.ast.push(ta);
            } else if self.check(TokenType::Const) || self.check(TokenType::Static) {
                // `static mut` is a writable C global: it DECLARES what the header defines, so it
                // takes no initializer and codegen emits no definition -- only the accesses, which
                // carry `static mut`'s unsafe rules across the FFI unchanged.
                let cstart = self.raw_peek().start();
                let is_static = self.advance().kind() == TokenType::Static;
                if !is_static && self.check(TokenType::Fn) {
                    self.error_here("an extern function cannot be 'const'");
                }
                if is_static && !self.match(TokenType::Mut) {
                    self.error_here("expected 'mut' after 'static' (a read-only C global is an extern 'const')");
                }
                let cname = self.identifier();
                self.expect(TokenType::Colon, "':'");
                let ctype = self.parse_type();
                // A constant with a value is a Super-C constant the build checks against the header's
                // name (`c_macro`, `native_header_facts`); without one it takes the header's value.
                let mut cvalue = NODE_NONE;
                if self.match(TokenType::Equal) {
                    if is_static {
                        self.error_here("an extern static takes no initializer: the C side defines it");
                    }
                    cvalue = self.parse_expression();
                }
                self.expect(TokenType::Semicolon, "';'");
                let has_value = cvalue != NODE_NONE && !is_static;
                let cnode = self.fin(
                    NodeKind::NODE_CONST,
                    cstart,
                    NodeAs {
                        const_def: ConstData {
                            name: cname,
                            ty: ctype,
                            value: pick(has_value, cvalue, NODE_NONE),
                            vis: vis,
                            is_extern: !has_value,
                            is_static_mut: is_static,
                            c_macro: has_value,
                        },
                    },
                );
                self.add_attrs_to(&mut attrs, cnode);
                if has_value {
                    self.need_header(header, cnode, "a constant with a value");
                }
                self.ast.push(cnode);
            } else {
                self.error_here(
                    if vis != VIS_PRIVATE {
                        "'pub' may only be applied to an extern function, type, struct, union, enum, const, or static"
                    } else {
                        "expected extern item"
                    },
                );
                self.advance();
            }
        }
        self.in_extern = false;
        let items = self.ast.commit(mark);
        self.expect(TokenType::RightBrace, "'}'");
        return self.fin(
            NodeKind::NODE_EXTERN_BLOCK,
            start,
            NodeAs { extern_block: ExternBlockData { abi: abi, header: header, items: items } },
        );
    }

    pub(package) fn parse_item(self: &mut Self) NodeId {
        let mut attrs = self.parse_attributes(16);
        if self.check(TokenType::StaticAssert) {
            self.reject_derive_here();
            let id = self.parse_static_assert();
            // Attached, not dropped: a `static_assert` about a LAYOUT is exactly the item that has to be
            // gated per target, and silently discarding `@platform`/`@arch` here fired the assert on the
            // targets it was written to exclude.
            self.add_attrs_to(&mut attrs, id);
            return id;
        }
        if self.check(TokenType::Asm) {
            // A module-level `asm` is basic assembly: its template alone, emitted at file scope.
            self.reject_derive_here();
            let id = self.parse_asm();
            let d = self.ast.ext(id).asm_stmt;
            if d.outputs.len != 0 || d.inputs.len != 0 || d.clobbers.len != 0 {
                self.errors.emit_span(
                    dc::MODULE_LEVEL_ASM_TAKES_ONLY_TEMPLATE,
                    self.node_span(id),
                    format("a module-level 'asm' takes only its template: no operands or clobbers"),
                );
            }
            self.add_attrs_to(&mut attrs, id);
            return id;
        }
        let vis = self.parse_vis();
        if self.check(TokenType::Static) {
            self.reject_derive_here();
            let sid = self.parse_static();
            if sid != NODE_NONE {
                self.ast.at(sid).as_data.const_def.vis = vis;
            }
            self.add_attrs_to(&mut attrs, sid);
            if sid != NODE_NONE {
                self.expand_static_invariants(sid, &attrs);
            }
            return sid;
        }
        // The item's own `@reflect` entries and `@derive` list survive the nested attribute scans
        // inside its braces (fields and variants run parse_attributes too, whose stray guards would
        // eat them).
        let saved_metas = replace(&mut self.pending_metas, Vector::<MetaAttr>::new());
        let saved_customs = replace(&mut self.pending_custom_attrs, Vector::<CustomAttr>::new());
        let saved_derives = replace(&mut self.derive_ifaces, Vector::<NodeId>::new());
        let saved_dstart = self.derive_start;
        let saved_dend = self.derive_end;
        let at_sealed = self.check(TokenType::Identifier) && self.text_is(self.raw_peek(), "sealed") && self.current + 1 < self.tokens.len() && self.tokens[self.current + 1].kind() == TokenType::Interface;
        if vis == VIS_PUB_READ {
            self.error_here("'pub(read)' may only be applied to a struct field");
        } else if vis != VIS_PRIVATE && !self.check(TokenType::Fn) && !self.check(TokenType::Struct) && !self.check(
            TokenType::Union,
        ) && !self.check(TokenType::Enum) && !self.check(TokenType::Const) && !self.check(TokenType::Type) && !self.check(
            TokenType::Interface,
        ) && !at_sealed && !self.check(TokenType::Unsafe) && !self.at_ghost_fn() {
            self.error_here(
                "'pub' may only be applied to a struct, union, enum, function, const, static, interface, or type",
            );
        }
        let mut id = NODE_NONE;
        if at_sealed {
            self.advance();
            id = self.parse_interface();
            self.ast.ext_mut(id).interface_def.vis = vis;
            self.ast.ext_mut(id).interface_def.is_sealed = 1;
        } else {
            switch self.peek_type() {
                Fn => {
                    id = self.parse_function(true, false);
                    self.ast.ext_mut(id).function.vis = vis;
                },
                Unsafe => {
                    id = self.parse_unsafe_fn();
                    if id != NODE_NONE {
                        self.ast.ext_mut(id).function.vis = vis;
                    }
                },
                Struct => {
                    id = self.parse_struct();
                    self.ast.ext_mut(id).aggregate.vis = vis;
                },
                Union => {
                    id = self.parse_struct();
                    self.ast.ext_mut(id).aggregate.vis = vis;
                    self.ast.ext_mut(id).aggregate.is_union = true;
                },
                Enum => {
                    id = self.parse_enum();
                    self.ast.ext_mut(id).aggregate.vis = vis;
                },
                Interface => {
                    id = self.parse_interface();
                    self.ast.ext_mut(id).interface_def.vis = vis;
                },
                Extend => {
                    id = self.parse_extend();
                },
                Type => {
                    id = self.parse_type_alias(false);
                    self.ast.at(id).as_data.type_alias.vis = vis;
                },
                Const => {
                    id = self.parse_const_or_fn();
                    if id != NODE_NONE {
                        if self.ast.at_const(id).kind == NodeKind::NODE_FUNCTION {
                            self.ast.ext_mut(id).function.vis = vis;
                        } else {
                            self.ast.at(id).as_data.const_def.vis = vis;
                        }
                    }
                },
                Extern => {
                    id = self.parse_extern();
                },
                Import => {
                    id = self.parse_import();
                },
                _ => {
                    if !self.at_ghost_fn() {
                        self.error_here("expected top-level item");
                        while !self.at_end() && !self.check(TokenType::Semicolon) {
                            self.advance();
                        }
                        self.match(TokenType::Semicolon);
                        return NODE_NONE;
                    }
                    id = self.parse_ghost_fn();
                    self.ast.ext_mut(id).function.vis = vis;
                },
            }
        }
        self.pending_metas = saved_metas;
        self.pending_custom_attrs = saved_customs;
        self.derive_ifaces = saved_derives;
        self.derive_start = saved_dstart;
        self.derive_end = saved_dend;
        self.validate_item_attrs(&mut attrs, id);
        self.add_attrs_to(&mut attrs, id);
        if self.derive_ifaces.len() > 0 {
            self.expand_derives(id, &attrs);
        }
        if id != NODE_NONE && self.ast.at_const(id).kind == NodeKind::NODE_STRUCT {
            self.expand_invariants(id, &attrs);
        }
        return id;
    }

    // The invariants of static `decl` (`static mut G: T = V invariant E1, E2;`): `spec fn I(G: T) bool {
    // return E1 && E2; }` and `lemma L() ensures I(V) {}`, the type and the value parsed again from their
    // tokens. The proofs read `I` of the static's value at each read and write (the first record's
    // `binder`), and prove `L`: the first value holds it. The names are the texts from the static's name
    // to its last clause's end (`I`) and from `static` to it (`L`), which no identifier spells.
    fn expand_static_invariants(self: &mut Self, decl: NodeId, attrs: &Vector<Attr>) {
        let (cs, ce) = self.ast.contracts_of(decl);
        if cs == ce || !self.expand_derive || self.errors.has_errors() {
            return;
        }
        let cd = self.ast.at_const(decl).as_const_def();
        let at = self.ast.contracts.at(cs as usize).at;
        let last = self.ast.contracts.at((ce - 1) as usize).expr;
        let end = self.node_span(last).end;
        let nsp = self.node_span(cd.name);
        let isp = Span::new(nsp.start, end);
        let lsp = Span::new(self.ast.at_const(decl).span.start, end);
        let save = self.current;
        self.current = self.static_ty;
        let pty = self.parse_type();
        self.current = self.static_val;
        let v2 = self.parse_expression();
        self.current = save;
        let f = self.make_inv_spec(nsp, pty, isp, Span::new(at, at + 9), Span::new(at, end), cs, ce, cd.vis);
        // The lemma: no parameter, no result, an empty body, `ensures I(V)`.
        let sp = Span::new(at, end);
        let call = self.mk(
            NodeKind::NODE_CALL,
            sp,
            NodeAs { call: CallData { callee: self.make_name(isp), args: self.one_list(v2) } },
        );
        let empty = NodeList { start: 0, len: 0 };
        let l = self.ghost_item(lsp, sp, empty, empty, NODE_NONE, FN_LEMMA, VIS_PRIVATE);
        let mut lc = Vector::<Contract>::new();
        lc.push(Contract { owner: NODE_NONE, binder: NODE_NONE, expr: call, kind: CT_ENSURES, at: at });
        self.ast.set_contracts(l, &lc);
        for a in 0..attrs.len() {
            let ga = *attrs.at(a);
            if ga.kind == AttrKind::ATTR_PLATFORM as u8 || ga.kind == AttrKind::ATTR_ARCH as u8 || ga.kind == AttrKind::ATTR_WHEN as u8 {
                self.ast.add_attr(Attr { owner: f, kind: ga.kind, arg: ga.arg, str_span: ga.str_span });
                self.ast.add_attr(Attr { owner: l, kind: ga.kind, arg: ga.arg, str_span: ga.str_span });
            }
        }
        self.ast.push(f);
        self.ast.push(l);
    }

    // A ghost function `name(params) returns { return value; }` (an empty body where `value` is none),
    // of `flags` (FN_SPEC, FN_LEMMA), spanning `sp`. Proofs read it where no code calls it: no unused-item
    // lint.
    fn ghost_item(
        self: &mut Self,
        name: Span,
        sp: Span,
        params: NodeList,
        returns: NodeList,
        value: NodeId,
        flags: u8,
        vis: u8,
    ) NodeId {
        let smark = self.ast.mark();
        if value != NODE_NONE {
            let vmark = self.ast.mark();
            self.ast.push(value);
            let values = self.ast.commit(vmark);
            self.ast.push(self.mk(NodeKind::NODE_RETURN, sp, NodeAs { return_stmt: ReturnData { values: values } }));
        }
        let stmts = self.ast.commit(smark);
        let body = self.mk(NodeKind::NODE_BLOCK, sp, NodeAs { block: BlockData { statements: stmts } });
        let f = self.mk_ext(
            NodeKind::NODE_FUNCTION,
            sp,
            NodeExt {
                function: FunctionData {
                    name: self.make_name(name),
                    params: params,
                    returns: returns,
                    body: body,
                    flags: flags,
                    vis: vis,
                },
            },
        );
        self.ast.add_attr(Attr { owner: f, kind: AttrKind::ATTR_USED as u8, arg: 0, str_span: Span::empty() });
        return f;
    }

    // Copy an aggregate's lifetime and generic parameter nodes and name spans out of the arena before
    // building synthesized `extend` blocks.
    fn copy_agg_params(
        self: &Self,
        decl: NodeId,
        agg: AggregateData,
        lid_copy: &mut Vector<NodeId>,
        lsp_copy: &mut Vector<Span>,
        gid_copy: &mut Vector<NodeId>,
        gsp_copy: &mut Vector<Span>,
    ) {
        let lts = self.ast.lifetimes_of(decl);
        for l in 0..lts.len {
            let lid = self.ast.list(lts)[l as usize];
            lid_copy.push(lid);
            lsp_copy.push(self.ast.at_const(self.ast.ext_name(lid)).as_data.name.text);
        }
        for g in 0..agg.generics.len {
            let gid = self.ast.list(agg.generics)[g as usize];
            gid_copy.push(gid);
            gsp_copy.push(self.ast.at_const(self.ast.ext_name(gid)).as_data.name.text);
        }
    }

    // Build a fresh `T<'a.., G..>` type path from copied name spans.
    fn make_agg_target(self: &mut Self, nsp: Span, lsp: &Vector<Span>, gsp: &Vector<Span>) NodeId {
        let pmark = self.ast.mark();
        self.ast.push(self.make_name(nsp));
        let parts = self.ast.commit(pmark);
        let amark = self.ast.mark();
        for l in 0..lsp.len() {
            self.ast.push(self.mk(NodeKind::NODE_LIFETIME, lsp[l], NodeAs { name: NameData { text: lsp[l] } }));
        }
        for g in 0..gsp.len() {
            self.ast.push(self.make_simple_type(gsp[g]));
        }
        let targs = self.ast.commit(amark);
        return self.mk(NodeKind::NODE_TYPE_PATH, nsp, NodeAs { type_path: TypePathData { parts: parts, args: targs } });
    }

    // Build and push a synthesized `extend` for an aggregate, forwarding its `@platform`/`@arch`/`@when` gates.
    fn push_agg_extend(
        self: &mut Self,
        sp: Span,
        target: NodeId,
        iface: NodeId,
        items: NodeList,
        lid_copy: &Vector<NodeId>,
        gid_copy: &Vector<NodeId>,
        attrs: &Vector<Attr>,
    ) {
        let gmark = self.ast.mark();
        for g in 0..gid_copy.len() {
            self.ast.push(gid_copy[g]);
        }
        let egen = self.ast.commit(gmark);
        let ext = self.mk_ext(
            NodeKind::NODE_EXTEND,
            sp,
            NodeExt {
                extend_def: ExtendData { generics: egen, interface_type: iface, target_type: target, items: items },
            },
        );
        let lmark = self.ast.mark();
        for l in 0..lid_copy.len() {
            self.ast.push(lid_copy[l]);
        }
        self.ast.set_lifetimes(ext, self.ast.commit(lmark));
        for a in 0..attrs.len() {
            let ga = *attrs.at(a);
            if ga.kind == AttrKind::ATTR_PLATFORM as u8 || ga.kind == AttrKind::ATTR_ARCH as u8 || ga.kind == AttrKind::ATTR_WHEN as u8 {
                self.ast.add_attr(Attr { owner: ext, kind: ga.kind, arg: ga.arg, str_span: ga.str_span });
            }
        }
        self.ast.push(ext);
    }

    // The invariants of struct `decl`: `extend<'a.., G..> T<'a.., G..> { spec fn invariant(self: &T<'a.., G..>)
    // bool { return E1 && E2 ..; } }`, pushed as `expand_derives` pushes its extends (the same generic
    // nodes, the same gates). The function's name is the first clause's keyword, its parameter the first
    // `self` the clauses read; ghost code calls it as a method (`v.invariant()`), and the proofs read it
    // as the invariant of each value of the type. A union has none: its active member is unknown.
    fn expand_invariants(self: &mut Self, decl: NodeId, attrs: &Vector<Attr>) {
        let (cs, ce) = self.ast.contracts_of(decl);
        if cs == ce {
            return;
        }
        let agg = self.ast.ext_agg(decl);
        let at = self.ast.contracts.at(cs as usize).at;
        if agg.is_union {
            self.errors.emit_span(dc::UNION_INVARIANT, Span::new(at, at), format("a union has no invariant"));
            return;
        }
        if !self.expand_derive || self.inv_self.end == 0 {
            return;
        }
        let kw = Span::new(at, at + 9);
        let nsp = self.ast.at_const(agg.name).as_data.name.text;
        let mut gid_copy = Vector::<NodeId>::new();
        let mut gsp_copy = Vector::<Span>::new();
        let mut lid_copy = Vector::<NodeId>::new();
        let mut lsp_copy = Vector::<Span>::new();
        self.copy_agg_params(decl, agg, &mut lid_copy, &mut lsp_copy, &mut gid_copy, &mut gsp_copy);
        // The extend's target, then the parameter's: each its own name references.
        let t0 = self.make_agg_target(nsp, &lsp_copy, &gsp_copy);
        let t1 = self.make_agg_target(nsp, &lsp_copy, &gsp_copy);
        let last = self.ast.contracts.at((ce - 1) as usize).expr;
        let sp = Span::new(at, self.node_span(last).end);
        let sty = self.mk(
            NodeKind::NODE_REFERENCE_TYPE,
            nsp,
            NodeAs { indirect_type: IndirectTypeData { ty: t1, qualifier: TYPE_QUAL_NONE, lifetime: NODE_NONE } },
        );
        let f = self.make_inv_spec(self.inv_self, sty, kw, kw, sp, cs, ce, agg.vis);
        let items = self.one_list(f);
        self.push_agg_extend(sp, t0, NODE_NONE, items, &lid_copy, &gid_copy, attrs);
    }

    // Build a one-parameter `bool` spec function conjoining contracts `cs..ce` and bind it to `cs`.
    fn make_inv_spec(
        self: &mut Self,
        pspan: Span,
        pty: NodeId,
        fname: Span,
        kw: Span,
        sp: Span,
        cs: u32,
        ce: u32,
        vis: u8,
    ) NodeId {
        let param = self.mk(
            NodeKind::NODE_PARAMETER,
            pspan,
            NodeAs { parameter: ParameterData { name: self.make_name(pspan), ty: pty } },
        );
        let params = self.one_list(param);
        let returns = self.one_list(self.mk(NodeKind::NODE_BOOL_TYPE, kw, NodeAs { name: NameData { text: kw } }));
        let mut cond = self.ast.contracts.at(cs as usize).expr;
        for i in cs + 1..ce {
            cond = self.add_binary(cond, TokenType::AmpersandAmpersand, self.ast.contracts.at(i as usize).expr);
        }
        let f = self.ghost_item(fname, sp, params, returns, cond, FN_SPEC, vis);
        let mut c0 = *self.ast.contracts.at(cs as usize);
        c0.binder = f;
        self.ast.contracts.set(cs as usize, c0);
        return f;
    }

    fn one_list(self: &mut Self, id: NodeId) NodeList {
        let m = self.ast.mark();
        self.ast.push(id);
        return self.ast.commit(m);
    }

    fn one_block(self: &mut Self, stmt: NodeId, sp: Span) NodeId {
        return self.mk(NodeKind::NODE_BLOCK, sp, NodeAs { block: BlockData { statements: self.one_list(stmt) } });
    }

    fn expr_stmt(self: &mut Self, val: NodeId) NodeId {
        return self.mk(
            NodeKind::NODE_EXPRESSION_STATEMENT,
            self.node_span(val),
            NodeAs { single: SingleData { value: val } },
        );
    }

    // A pending `@derive` reached a position that cannot take it: report and drop it.
    fn reject_derive_here(self: &mut Self) {
        if self.derive_ifaces.len() > 0 {
            self.errors.emit(
                dc::DERIVE_MAY_ONLY_APPLIED_STRUCT_UNION,
                self.derive_start,
                self.derive_end - self.derive_start,
                format("'@derive' may only be applied to a struct, union, or enum declaration"),
            );
            self.derive_ifaces.clear();
        }
    }

    fn make_name(self: &mut Self, sp: Span) NodeId {
        return self.mk(NodeKind::NODE_IDENTIFIER, sp, NodeAs { name: NameData { text: sp } });
    }

    // A bare `Name` type path whose text is `sp` -- the synthesized reference resolves by name like
    // written source.
    fn make_simple_type(self: &mut Self, sp: Span) NodeId {
        let mark = self.ast.mark();
        self.ast.push(self.make_name(sp));
        let parts = self.ast.commit(mark);
        return self.mk(NodeKind::NODE_TYPE_PATH, sp, NodeAs { type_path: TypePathData { parts: parts } });
    }

    // `@derive(I, ..)` on the just-parsed aggregate: one empty `extend<'a.., G..> T<'a.., G..> as I {}`
    // sibling per interface, pushed onto the open top-level item list ahead of the declaration. The extend
    // REUSES the declaration's lifetime and generic-param nodes (same names, same bounds -> a conditional
    // conformance when the params are bounded); the target's arguments are fresh name references so
    // each scope resolves its own. The declaration's `@platform`/`@arch` gates are copied onto the
    // extends so a gated type never leaves an unfiltered conformance behind.
    fn expand_derives(self: &mut Self, decl: NodeId, attrs: &Vector<Attr>) {
        if decl == NODE_NONE || self.ast.at_const(decl).kind != NodeKind::NODE_STRUCT && self.ast.at_const(decl).kind != NodeKind::NODE_ENUM {
            self.reject_derive_here();
            return;
        }
        let agg = self.ast.ext_agg(decl);
        let nsp = self.ast.at_const(agg.name).as_data.name.text;
        // Copied out first: node building below grows the arenas a `list` pointer indexes into.
        let mut gid_copy = Vector::<NodeId>::new();
        let mut gsp_copy = Vector::<Span>::new();
        let mut lid_copy = Vector::<NodeId>::new();
        let mut lsp_copy = Vector::<Span>::new();
        self.copy_agg_params(decl, agg, &mut lid_copy, &mut lsp_copy, &mut gid_copy, &mut gsp_copy);
        let sp = Span::new(self.derive_start, self.derive_end);
        for i in 0..self.derive_ifaces.len() {
            let iface = *self.derive_ifaces.at(i);
            let target = self.make_agg_target(nsp, &lsp_copy, &gsp_copy);
            self.push_agg_extend(sp, target, iface, NodeList {}, &lid_copy, &gid_copy, attrs);
        }
        self.derive_ifaces.clear();
    }

    pub(package) fn parse_arguments(self: &mut Self) NodeList {
        let mark = self.ast.mark();
        while !self.check(TokenType::RightParen) && !self.at_end() {
            self.ast.push(self.parse_expression());
            if !self.match(TokenType::Comma) {
                break;
            }
        }
        return self.ast.commit(mark);
    }

    fn parse_init_field_items(self: &mut Self, in_for: bool, base_out: &mut NodeId) NodeList {
        let mark = self.ast.mark();
        let mut dummy_gen = false;
        while !self.check(TokenType::RightBrace) && !self.at_end() {
            if !in_for && self.match(TokenType::Range) {
                let bexpr = self.parse_expression();
                *base_out = bexpr;
                let _ = self.match(TokenType::Comma);
                if !self.check(TokenType::RightBrace) {
                    self.error_here("struct update '..base' must be the last item in a struct literal");
                }
                break;
            }
            if self.check(TokenType::InlineFor) {
                self.ast.push(self.parse_field_for(1, &mut dummy_gen));
                let _ = self.match(TokenType::Comma);
                continue;
            }
            if in_for && self.check(TokenType::If) {
                self.ast.push(self.parse_field_if(1, &mut dummy_gen));
                let _ = self.match(TokenType::Comma);
                continue;
            }
            let field_start = self.raw_peek().start();
            let mut name = self.identifier();
            if self.check(TokenType::Dot) && self.current + 1 < self.tokens.len() && self.text_is(
                self.tokens[self.current + 1],
                "name",
            ) {
                self.advance(); // '.'
                let nend = self.advance().end(); // 'name'
                name = self.mk(
                    NodeKind::NODE_FIELD_NAME,
                    Span::new(self.node_span(name).start, nend),
                    NodeAs { single: SingleData { value: name } },
                );
            }
            let mut value = name;
            if self.match(TokenType::Colon) {
                value = self.parse_expression();
            }
            self.ast.push(
                self.mk(
                    NodeKind::NODE_FIELD_INITIALIZER,
                    Span::new(field_start, self.node_span(value).end),
                    NodeAs { field_initializer: FieldInitializerData { name: name, value: value } },
                ),
            );
            if !self.match(TokenType::Comma) {
                break;
            }
        }
        return self.ast.commit(mark);
    }

    pub(package) fn parse_struct_initializer_after(self: &mut Self, ty: NodeId, start: u32) NodeId {
        self.expect(TokenType::LeftBrace, "'{'");
        let mut base = NODE_NONE;
        let fields = self.parse_init_field_items(false, &mut base);
        self.expect(TokenType::RightBrace, "'}'");
        return self.fin(
            NodeKind::NODE_STRUCT_INITIALIZER,
            start,
            NodeAs { struct_initializer: StructInitializerData { ty: ty, fields: fields, base: base } },
        );
    }

    pub(package) fn parse_pattern_alts(self: &mut Self, arm_start: u32) NodeId {
        let mut pattern = self.parse_pattern();
        if self.check(TokenType::Pipe) {
            let alt_mark = self.ast.mark();
            self.ast.push(pattern);
            while self.match(TokenType::Pipe) {
                self.ast.push(self.parse_pattern());
            }
            let alts = self.ast.commit(alt_mark);
            pattern = self.fin(NodeKind::NODE_PATTERN_OR, arm_start, NodeAs { pattern: PatternData { children: alts } });
        }
        return pattern;
    }

    pub(package) fn parse_switch(self: &mut Self) NodeId {
        let start = self.raw_peek().start();
        self.advance();
        let value = self.parse_condition_expression();
        self.expect(TokenType::LeftBrace, "'{'");
        let mark = self.ast.mark();
        while !self.check(TokenType::RightBrace) && !self.at_end() {
            let arm_start = self.raw_peek().start();
            self.match(TokenType::Case);
            let pattern = self.parse_pattern_alts(arm_start);
            let guard = if self.match(TokenType::If) {
                self.parse_expression()
            } else {
                NODE_NONE
            };
            self.expect(TokenType::FatArrow, "'=>'");
            let body = if self.check(TokenType::LeftBrace) {
                self.parse_block()
            } else {
                self.parse_expression()
            };
            self.ast.push(
                self.mk(
                    NodeKind::NODE_MATCH_ARM,
                    Span::new(arm_start, self.node_span(body).end),
                    NodeAs { match_arm: MatchArmData { pattern: pattern, guard: guard, body: body } },
                ),
            );
            if !self.match(TokenType::Comma) && !self.check(TokenType::RightBrace) {
                self.error_here("expected ',' or '}' after switch arm");
            }
        }
        let arms = self.ast.commit(mark);
        self.expect(TokenType::RightBrace, "'}'");
        let id = self.fin(NodeKind::NODE_MATCH, start, NodeAs { match_expr: MatchData { value: value, arms: arms } });
        let k = self.bc_const(value);
        if bc_enum(k).len() != 0 && self.bc_arms(k, arms, false) {
            let _ = self.bc_arms(k, arms, true);
            self.ast.bc_sites.push(id);
        }
        return id;
    }

    // The build constant (`BC_*`) the identifier `id` names, -1 for any other node.
    fn bc_const(self: &Self, id: NodeId) i32 {
        let n = self.ast.at_const(id);
        if n.kind != NodeKind::NODE_IDENTIFIER {
            return -1;
        }
        let sp = n.as_data.name.text;
        return bc_index(self.source.slice(sp.start as usize, sp.end as usize));
    }

    // Whether condition `id` is decided by the build constants alone: `TEST`, `!c`, `c && c`,
    // `c || c`, and `==` or `!=` between PLATFORM, ARCH or ENDIAN and a path `Platform::X`,
    // `Arch::X` or `Endian::X`, TEST and `true` or `false`, or POINTER_WIDTH and a decimal integer.
    // `report` records every unknown variant such a comparison names.
    fn bc_cond(self: &mut Self, id: NodeId, report: bool) bool {
        let n = *self.ast.at_const(id);
        if n.kind == NodeKind::NODE_IDENTIFIER {
            return bc_is_bool(self.bc_const(id));
        }
        if n.kind == NodeKind::NODE_UNARY {
            return n.as_unary().op == TokenType::Bang && self.bc_cond(n.as_data.unary.operand, report);
        }
        if n.kind != NodeKind::NODE_BINARY {
            return false;
        }
        let b = n.as_binary();
        if b.op == TokenType::AmpersandAmpersand || b.op == TokenType::PipePipe {
            return self.bc_cond(b.left, report) && self.bc_cond(b.right, report);
        }
        if b.op != TokenType::EqualEqual && b.op != TokenType::BangEqual {
            return false;
        }
        return self.bc_cmp(b.left, b.right, report) || self.bc_cmp(b.right, b.left, report);
    }

    // Whether `c == v` compares build constant `c` with a value the early prune can read.
    fn bc_cmp(self: &mut Self, c: NodeId, v: NodeId, report: bool) bool {
        let k = self.bc_const(c);
        let vn = *self.ast.at_const(v);
        if bc_is_bool(k) || k == BC_POINTER_WIDTH {
            if vn.kind != NodeKind::NODE_LITERAL {
                return false;
            }
            let t = vn.as_literal().token_type;
            if bc_is_bool(k) {
                return t == TokenType::True || t == TokenType::False;
            }
            return t == TokenType::IntegerLiteral && bc_decimal(self.source, vn.as_data.literal.raw) >= 0;
        }
        if bc_enum(k).len() == 0 || vn.kind != NodeKind::NODE_MEMBER || !vn.as_member().path {
            return false;
        }
        let o = self.ast.at_const(vn.as_data.member.object);
        if o.kind != NodeKind::NODE_IDENTIFIER {
            return false;
        }
        let osp = o.as_data.name.text;
        if self.source.slice(osp.start as usize, osp.end as usize) != bc_enum(k) {
            return false;
        }
        if report {
            self.bc_check_variant(k, vn.as_data.member.member);
        }
        return true;
    }

    // Whether every arm of a `switch` over enum build constant `k` is decided by the value alone:
    // no guard, and a pattern of variant names, `_` and `|` only. `report` records every
    // capitalized name that is no variant (a lower-case name is a binding: not decided).
    fn bc_arms(self: &mut Self, k: i32, arms: NodeList, report: bool) bool {
        for i in 0..arms.len {
            let arm = self.ast.at_const(self.ast.list(arms)[i as usize]).as_data.match_arm;
            if arm.guard != NODE_NONE {
                return false;
            }
            let pn = *self.ast.at_const(arm.pattern);
            if pn.kind == NodeKind::NODE_PATTERN_OR {
                for j in 0..pn.as_data.pattern.children.len {
                    if !self.bc_arm_pattern(k, self.ast.list(pn.as_data.pattern.children)[j as usize], report) {
                        return false;
                    }
                }
            } else if !self.bc_arm_pattern(k, arm.pattern, report) {
                return false;
            }
        }
        return true;
    }

    fn bc_arm_pattern(self: &mut Self, k: i32, pat: NodeId, report: bool) bool {
        let pn = *self.ast.at_const(pat);
        if pn.kind == NodeKind::NODE_PATTERN_WILDCARD {
            return true;
        }
        if pn.kind != NodeKind::NODE_PATTERN_NAME || pn.as_data.pattern.children.len != 0 {
            return false;
        }
        let nm = self.ast.at_const(pn.as_data.pattern.name).as_name();
        let first = self.source[nm.text.start as usize];
        if nm.is_mutable || first < b'A' || first > b'Z' {
            return false;
        }
        if report {
            self.bc_check_variant(k, pn.as_data.pattern.name);
        }
        return true;
    }

    // Record an error when identifier `name` is no variant of the enum build constant `k` holds. An
    // unknown platform or instruction set is no error: it names no target of this compiler, so it equals
    // no setting, and a new target's name needs no release first.
    fn bc_check_variant(self: &mut Self, k: i32, name: NodeId) {
        let sp = self.ast.at_const(name).as_data.name.text;
        let text = self.source.slice(sp.start as usize, sp.end as usize);
        if bc_variant(k, text) >= 0 || k == BC_PLATFORM || k == BC_ARCH {
            return;
        }
        let vs = bc_variants(k);
        let mut msg = format("unknown {} variant '{}'; expected ", bc_enum(k), text);
        for i in 0..vs.len() {
            if i != 0 {
                msg.push_str(
                    if i + 1 != vs.len() {
                        ", "
                    } else if vs.len() == 2 {
                        " or "
                    } else {
                        ", or "
                    },
                );
            }
            msg.push_str(vs[i]);
        }
        self.ast.bc_errs.push(BcErr { span: sp, msg: msg });
    }

    pub(package) fn parse_pattern_atom(self: &mut Self) NodeId {
        let start = self.raw_peek().start();
        let lit = self.parse_pattern_literal_opt();
        if lit != NODE_NONE {
            return lit;
        }
        if self.match(TokenType::LeftParen) {
            // One element is a parenthesized pattern; two or more are a tuple pattern. Both are a
            // nameless NODE_PATTERN_TUPLE, told apart by the child count.
            let mark = self.ast.mark();
            self.ast.push(self.parse_pattern());
            while self.match(TokenType::Comma) && !self.check(TokenType::RightParen) {
                self.ast.push(self.parse_pattern());
            }
            self.expect(TokenType::RightParen, "')'");
            return self.fin(
                NodeKind::NODE_PATTERN_TUPLE,
                start,
                NodeAs { pattern: PatternData { children: self.ast.commit(mark) } },
            );
        }
        if self.match(TokenType::LeftBracket) {
            let mark = self.ast.mark();
            let mut seen_rest = false;
            while !self.check(TokenType::RightBracket) && !self.at_end() {
                if self.check(TokenType::Range) {
                    let rstart = self.raw_peek().start();
                    self.advance();
                    if seen_rest {
                        self.errors.emit(
                            dc::CONSTANT_PATTERN_CANNOT_MUT,
                            rstart,
                            2,
                            format("slice pattern can contain at most one '..'"),
                        );
                    }
                    seen_rest = true;
                    let mut rpat = NODE_NONE;
                    if self.check(TokenType::Mut) || Parser::is_identifier_token(self.peek_type()) {
                        let nstart = self.raw_peek().start();
                        let is_mut = self.match(TokenType::Mut);
                        let rname = self.identifier();
                        if rname != NODE_NONE {
                            if is_mut {
                                self.ast.at(rname).as_data.name.is_mutable = true;
                            }
                            rpat = self.fin(
                                NodeKind::NODE_PATTERN_NAME,
                                nstart,
                                NodeAs { pattern: PatternData { name: rname } },
                            );
                        }
                    }
                    self.ast.push(
                        self.fin(NodeKind::NODE_PATTERN_REST, rstart, NodeAs { pattern: PatternData { name: rpat } }),
                    );
                } else {
                    self.ast.push(self.parse_pattern());
                }
                if !self.match(TokenType::Comma) {
                    break;
                }
            }
            let children = self.ast.commit(mark);
            self.expect(TokenType::RightBracket, "']'");
            return self.fin(NodeKind::NODE_PATTERN_SLICE, start, NodeAs { pattern: PatternData { children: children } });
        }
        if self.check(TokenType::Underscore) {
            let token = self.advance();
            return self.ast.add(Node { kind: NODE_PATTERN_WILDCARD, span: token.span() });
        }
        if self.check(TokenType::Mut) || Parser::is_identifier_token(self.peek_type()) {
            let is_mut = self.match(TokenType::Mut);
            let name = self.identifier();
            if name == NODE_NONE {
                return NODE_NONE;
            }
            if is_mut {
                self.ast.at(name).as_data.name.is_mutable = true;
            }
            return self.pattern_after_name(start, name);
        }
        return self.error_skip("expected pattern");
    }

    // The rest of a pattern that starts with name `name` at `start`: a tuple-variant or struct
    // pattern, an `@` binding, or the plain binding.
    fn pattern_after_name(self: &mut Self, start: u32, mut name: NodeId) NodeId {
        let mut qual = NODE_NONE;
        if self.check(TokenType::PathSeparator) {
            // A qualified path without a payload is a constant (`i64::MAX`, `Foo::K`) or a variant
            // (`Shape::Unit`), the member path an expression spells; with one it names a variant.
            let path = self.pattern_path(name);
            if path == NODE_NONE {
                return NODE_NONE;
            }
            if !self.check(TokenType::LeftParen) && !self.check(TokenType::LeftBrace) && !self.check(TokenType::At) {
                if self.ast.at_const(name).as_name().is_mutable {
                    self.errors.emit(
                        dc::CONSTANT_PATTERN_CANNOT_MUT,
                        start,
                        self.node_span(path).end - start,
                        format("a constant pattern cannot be 'mut'"),
                    );
                }
                return self.mk(
                    NodeKind::NODE_PATTERN_LITERAL,
                    Span::new(start, self.node_span(path).end),
                    NodeAs { single: SingleData { value: path } },
                );
            }
            if self.check(TokenType::At) {
                name = self.pattern_path_tail(path);
            } else {
                qual = path;
                name = self.ast.at_const(path).as_data.member.member;
            }
        }
        if self.match(TokenType::LeftParen) {
            let mark = self.ast.mark();
            while !self.check(TokenType::RightParen) && !self.at_end() {
                if self.check(TokenType::Range) {
                    let rt = self.advance();
                    self.ast.push(self.ast.add(Node { kind: NODE_PATTERN_WILDCARD, span: rt.span() }));
                    break;
                }
                self.ast.push(self.parse_pattern());
                if !self.match(TokenType::Comma) {
                    break;
                }
            }
            let children = self.ast.commit(mark);
            self.expect(TokenType::RightParen, "')'");
            return self.fin(
                NodeKind::NODE_PATTERN_TUPLE,
                start,
                NodeAs { pattern: PatternData { name: name, children: children, qual: qual } },
            );
        }
        if self.match(TokenType::LeftBrace) {
            let mark = self.ast.mark();
            while !self.check(TokenType::RightBrace) && !self.at_end() {
                if self.match(TokenType::Range) {
                    break;
                }
                let field_start = self.raw_peek().start();
                let field_name = self.identifier();
                let mut child = field_name;
                if self.match(TokenType::Colon) {
                    child = self.parse_pattern();
                }
                let child_mark = self.ast.mark();
                self.ast.push(child);
                self.ast.push(
                    self.mk(
                        NodeKind::NODE_PATTERN_FIELD,
                        Span::new(field_start, self.node_span(child).end),
                        NodeAs { pattern: PatternData { name: field_name, children: self.ast.commit(child_mark) } },
                    ),
                );
                if !self.match(TokenType::Comma) {
                    break;
                }
            }
            let children = self.ast.commit(mark);
            self.expect(TokenType::RightBrace, "'}'");
            return self.fin(
                NodeKind::NODE_PATTERN_STRUCT,
                start,
                NodeAs { pattern: PatternData { name: name, children: children, qual: qual } },
            );
        }
        if self.match(TokenType::At) {
            let sub = self.parse_pattern();
            let submark = self.ast.mark();
            self.ast.push(sub);
            return self.fin(
                NodeKind::NODE_PATTERN_NAME,
                start,
                NodeAs { pattern: PatternData { name: name, children: self.ast.commit(submark) } },
            );
        }
        // The span starts at `start`, not at the identifier: a `mut` binding is part of the
        // pattern's text, and the formatter prints patterns from their span.
        return self.fin(NodeKind::NODE_PATTERN_NAME, start, NodeAs { pattern: PatternData { name: name } });
    }

    // The qualified path `name::..` at a pattern name, as the member path an expression spells.
    fn pattern_path(self: &mut Self, name: NodeId) NodeId {
        let start = self.node_span(name).start;
        let mut path = name;
        while self.match(TokenType::PathSeparator) {
            let member = self.identifier();
            if member == NODE_NONE {
                return NODE_NONE;
            }
            path = self.mk(
                NodeKind::NODE_MEMBER,
                Span::new(start, self.node_span(member).end),
                NodeAs { member: MemberData { object: path, member: member, path: true } },
            );
        }
        return path;
    }

    // Qualified path `path` before `@` (`E::A @ p`): a binding takes a bare name, so this reports the
    // qualifier and returns the last segment, which the pattern continues with.
    @cold
    fn pattern_path_tail(self: &mut Self, path: NodeId) NodeId {
        let start = self.node_span(path).start;
        let last = self.ast.at_const(path).as_data.member.member;
        let vs = self.node_span(last);
        self.errors.emit(
            dc::PATTERN_NAMES_VARIANT_WITHOUT_ENUM_WRITE,
            start,
            vs.start - start,
            format(
                "a pattern names a variant without its enum: write '{}', not '{}'",
                diag::span_str(self.source, vs.start, vs.end),
                diag::span_str(self.source, start, vs.end),
            ),
        );
        return last;
    }

    // A `for` loop's binding: a plain name (the loop node declares it), else an irrefutable
    // pattern (`(a, b)`, `_`, `mut x`, `Point { x, y }`) that declares its own names.
    fn parse_for_binding(self: &mut Self) NodeId {
        if Parser::is_identifier_token(self.peek_type()) {
            let start = self.raw_peek().start();
            let name = self.identifier();
            if self.check(TokenType::In) || name == NODE_NONE {
                return name;
            }
            return self.pattern_after_name(start, name);
        }
        return self.parse_pattern();
    }

    pub(package) fn parse_pattern(self: &mut Self) NodeId {
        return self.parse_range(RangeContext::RANGE_PATTERN);
    }

    pub(package) fn parse_array_element(self: &mut Self) NodeId {
        if !self.check(TokenType::LeftBracket) {
            return self.parse_expression();
        }
        let start = self.raw_peek().start();
        let group = self.parse_array_literal();
        if self.match(TokenType::Equal) {
            let elements = self.ast.at_const(group).as_data.array_literal.elements;
            let mut index = if elements.len == 1 {
                self.ast.list(elements)[0]
            } else {
                NODE_NONE
            };
            if index != NODE_NONE && self.ast.at_const(index).kind == NodeKind::NODE_FIELD_INITIALIZER {
                index = NODE_NONE;
            }
            if index == NODE_NONE {
                self.errors.emit(
                    dc::DESIGNATED_ELEMENT_NEEDS_SINGLE_INDEX_EXPRESSION,
                    start,
                    self.previous_end() - start,
                    format("a designated element needs a single index expression"),
                );
            }
            let value = self.parse_expression();
            return self.mk(
                NodeKind::NODE_FIELD_INITIALIZER,
                Span::new(start, self.node_span(value).end),
                NodeAs { field_initializer: FieldInitializerData { name: index, value: value } },
            );
        }
        let p = self.parse_postfix_after_mode(group, ExpressionGrammar::EXPR_FULL);
        return self.parse_expression_from_mode(p, ExpressionGrammar::EXPR_FULL);
    }

    pub(package) fn parse_array_literal(self: &mut Self) NodeId {
        let start = self.raw_peek().start();
        self.advance();
        let mark = self.ast.mark();
        let mut repeat = false;
        while !self.check(TokenType::RightBracket) && !self.at_end() {
            self.ast.push(self.parse_array_element());
            // `[v; N]` -- N copies of one value. LL(1): the `;` is what distinguishes it, and it can only
            // appear after the first element.
            if self.ast.mark() == mark + 1 && self.match(TokenType::Semicolon) {
                self.ast.push(self.parse_expression());
                repeat = true;
                break;
            }
            if !self.match(TokenType::Comma) {
                break;
            }
        }
        let elements = self.ast.commit(mark);
        self.expect(TokenType::RightBracket, "']'");
        return self.fin(
            NodeKind::NODE_ARRAY_LITERAL,
            start,
            NodeAs { array_literal: ArrayLiteralData { elements: elements, repeat: repeat } },
        );
    }

    // Expression and ConditionExpression share their implementation; delimited children always
    // select the full Expression grammar.
    fn parse_primary_mode(self: &mut Self, grammar: ExpressionGrammar) NodeId {
        let start = self.raw_peek().start();
        let kind = self.peek_type();
        if Parser::is_literal_token(kind) {
            return self.literal();
        }
        if kind == TokenType::MatchertextBegin {
            return self.parse_matchertext_interp();
        }
        if kind == TokenType::SelfLower {
            let token = self.advance();
            return self.make_name(token.span());
        }
        if kind == TokenType::VaStart || kind == TokenType::VaArg || kind == TokenType::VaEnd {
            let va = if kind == TokenType::VaStart {
                VA_START
            } else if kind == TokenType::VaArg {
                VA_ARG
            } else {
                VA_END
            };
            let value = self.identifier();
            if !self.match(TokenType::LeftParen) {
                if grammar == ExpressionGrammar::EXPR_FULL && self.check(TokenType::LeftBrace) {
                    return self.parse_struct_initializer_after(value, start);
                }
                return value;
            }
            let ap = self.parse_expression();
            let mut extra = NODE_NONE;
            if va == VA_ARG {
                self.expect(TokenType::Comma, "','");
                extra = self.parse_type();
            } else if va == VA_START {
                self.expect(TokenType::Comma, "','");
                extra = self.parse_expression();
            }
            self.expect(TokenType::RightParen, "')'");
            return self.fin(NodeKind::NODE_VA_EXPR, start, NodeAs { va_op: VaOpData { op: va, ap: ap, extra: extra } });
        }
        if kind == TokenType::Identifier && self.at_quantifier() {
            return self.parse_quantifier();
        }
        if kind == TokenType::Identifier && self.text_is(self.raw_peek(), "matches") && self.current + 1 < self.tokens.len() && self.tokens[self.current + 1].kind() == TokenType::LeftParen {
            self.advance();
            self.advance();
            let value = self.parse_expression();
            self.expect(TokenType::Comma, "','");
            let pat_start = self.raw_peek().start();
            let pattern = self.parse_pattern_alts(pat_start);
            let mut guard = NODE_NONE;
            if self.match(TokenType::If) {
                guard = self.parse_expression();
            }
            let _ = self.match(TokenType::Comma);
            self.expect(TokenType::RightParen, "')'");
            self.ast.sugar_marks += 1;
            return self.fin(
                NodeKind::NODE_MATCHES,
                start,
                NodeAs { match_arm: MatchArmData { pattern: pattern, guard: guard, body: value } },
            );
        }
        if kind == TokenType::Identifier && self.spec != 0 && self.text_is(self.raw_peek(), "old") && self.current + 1 < self.tokens.len() && self.tokens[self.current + 1].kind() == TokenType::LeftParen {
            self.advance();
            self.advance();
            let value = self.parse_expression();
            self.expect(TokenType::RightParen, "')'");
            let o = self.fin(NodeKind::NODE_OLD, start, NodeAs { single: SingleData { value: value } });
            self.olds.push(o);
            return o;
        }
        // `Self` names the implementing type in a path (`Self::f()`, `Self::K`), as a type name does.
        if Parser::is_identifier_token(kind) || kind == TokenType::SelfUpper {
            let value = self.identifier();
            if grammar == ExpressionGrammar::EXPR_FULL && self.check(TokenType::LeftBrace) {
                return self.parse_struct_initializer_after(value, start);
            }
            return value;
        }
        if self.match(TokenType::LeftParen) {
            let value = self.parse_expression();
            if self.check(TokenType::Comma) {
                let mark = self.ast.mark();
                self.ast.push(value);
                while self.match(TokenType::Comma) && !self.check(TokenType::RightParen) && !self.at_end() {
                    self.ast.push(self.parse_expression());
                }
                let elems = self.ast.commit(mark);
                self.expect(TokenType::RightParen, "')'");
                return self.fin(
                    NodeKind::NODE_TUPLE,
                    start,
                    NodeAs { array_literal: ArrayLiteralData { elements: elems } },
                );
            }
            self.expect(TokenType::RightParen, "')'");
            if value != NODE_NONE {
                self.parens.insert(value, start as u64 << 32 | self.previous_end() as u64);
            }
            return value;
        }
        if kind == TokenType::Switch {
            return self.parse_switch();
        }
        if kind == TokenType::If {
            return self.parse_if();
        }
        if kind == TokenType::Loop {
            self.advance();
            let body = self.parse_block();
            return self.fin(
                NodeKind::NODE_WHILE,
                start,
                NodeAs { while_stmt: WhileData { body: body, label: Span::empty() } },
            );
        }
        if self.check(TokenType::Sizeof) || self.check(TokenType::Alignof) {
            let is_align = self.check(TokenType::Alignof);
            self.advance();
            self.expect(TokenType::LeftParen, "'('");
            let ty = self.parse_type();
            self.expect(TokenType::RightParen, "')'");
            return self.fin(
                if is_align {
                    NODE_ALIGNOF
                } else {
                    NODE_SIZEOF
                },
                start,
                NodeAs { single: SingleData { value: ty } },
            );
        }
        if self.check(TokenType::LeftBracket) {
            return self.parse_array_literal();
        }
        if self.match(TokenType::Fn) {
            let mut variadic = false;
            let params = self.parse_parameters(&mut variadic);
            if variadic {
                self.error_here("anonymous functions cannot be variadic");
            }
            // The result names of a function type or a closure bind nothing.
            let mut _names = NodeList { start: 0, len: 0 };
            let returns = self.parse_function_returns(&mut _names);
            let body = self.parse_closure_block();
            return self.fin_ext(
                NodeKind::NODE_CLOSURE,
                start,
                NodeExt { closure: ClosureData { params: params, returns: returns, body: body } },
            );
        }
        if self.check(TokenType::Pipe) || self.check(TokenType::PipePipe) {
            let empty = self.match(TokenType::PipePipe);
            if !empty {
                self.advance();
            }
            let mark = self.ast.mark();
            if !empty {
                while !self.check(TokenType::Pipe) && !self.at_end() {
                    let pstart = self.raw_peek().start();
                    let name = self.identifier();
                    let mut ty = NODE_NONE;
                    if self.match(TokenType::Colon) {
                        ty = self.parse_type();
                    }
                    self.ast.push(
                        self.fin(
                            NodeKind::NODE_PARAMETER,
                            pstart,
                            NodeAs { parameter: ParameterData { name: name, ty: ty } },
                        ),
                    );
                    if !self.match(TokenType::Comma) {
                        break;
                    }
                }
                self.expect(TokenType::Pipe, "'|'");
            }
            let params = self.ast.commit(mark);
            let is_block = self.check(TokenType::LeftBrace);
            let body = if is_block {
                self.parse_closure_block()
            } else {
                self.parse_expression()
            };
            return self.fin_ext(
                NodeKind::NODE_CLOSURE,
                start,
                NodeExt { closure: ClosureData { params: params, body: body, expr_body: !is_block } },
            );
        }
        if grammar == ExpressionGrammar::EXPR_FULL && self.check(TokenType::LeftBrace) {
            // A value block: its last expression is its value.
            return self.parse_block();
        }
        return self.error_skip("expected expression");
    }

    pub(package) fn path_chain_to_type_path(self: &mut Self, chain: NodeId, start: u32) NodeId {
        let mark = self.ast.mark();
        let mut args = NodeList { start: 0, len: 0 };
        let mut cur = chain;
        loop {
            let mb = self.ast.at_const(cur).as_member();
            self.ast.push(mb.member);
            let mut obj = mb.object;
            // `Q::<i16>::V { .. }`: the type arguments of an inner segment become the path's.
            if self.ast.at_const(obj).kind == NodeKind::NODE_GENERIC_SPECIALIZATION {
                let spec = self.ast.at_const(obj).as_data.specialization;
                if args.len != 0 {
                    self.errors.emit_span(
                        dc::PATH_TAKES_TYPE_ARGUMENTS_ONLY_ONCE,
                        self.node_span(obj),
                        format("a path takes type arguments only once"),
                    );
                }
                args = spec.types;
                obj = spec.expression;
            }
            if self.ast.at_const(obj).kind != NodeKind::NODE_MEMBER {
                self.ast.push(obj);
                break;
            }
            cur = obj;
        }
        // The walk visits the rightmost segment first; reverse the run so the path reads left to right.
        let mut i = mark as usize;
        let mut j = self.ast.scratch.len() - 1;
        while i < j {
            self.ast.scratch.swap(i, j);
            i = i + 1;
            j = j - 1;
        }
        let parts = self.ast.commit(mark);
        return self.fin(
            NodeKind::NODE_TYPE_PATH,
            start,
            NodeAs { type_path: TypePathData { parts: parts, args: args } },
        );
    }

    fn parse_postfix_after_mode(self: &mut Self, mut expr: NodeId, grammar: ExpressionGrammar) NodeId {
        loop {
            let start = self.outer(expr).start;
            if self.match(TokenType::LeftParen) {
                let args = self.parse_arguments();
                self.expect(TokenType::RightParen, "')'");
                expr = self.fin(NodeKind::NODE_CALL, start, NodeAs { call: CallData { callee: expr, args: args } });
            } else if self.match(TokenType::LeftBracket) {
                let index = self.parse_range(RangeContext::RANGE_EXPR);
                self.expect(TokenType::RightBracket, "']'");
                expr = self.fin(NodeKind::NODE_INDEX, start, NodeAs { index: IndexData { object: expr, index: index } });
            } else if self.check(TokenType::Dot) || self.check(TokenType::Arrow) {
                let pointer = self.match(TokenType::Arrow);
                if !pointer {
                    self.advance();
                }
                let member = if self.check(TokenType::IntegerLiteral) {
                    let tok = self.advance();
                    self.make_name(tok.span())
                } else if self.check(TokenType::FloatLiteral) {
                    self.error_here("nested tuple access needs parentheses: write '(t.0).1'");
                    self.advance();
                    NODE_NONE
                } else if !pointer && self.check(TokenType::LeftParen) && self.current + 4 < self.tokens.len() && Parser::is_identifier_token(
                    self.tokens[self.current + 1].kind(),
                ) && self.tokens[self.current + 2].kind() == TokenType::Dot && self.text_is(
                    self.tokens[self.current + 3],
                    "name",
                ) && self.tokens[self.current + 4].kind() == TokenType::RightParen {
                    let lp = self.advance().start(); // '('
                    let b = self.identifier();
                    self.advance(); // '.'
                    self.advance(); // 'name'
                    let rp = self.advance().end(); // ')'
                    self.mk(NodeKind::NODE_FIELD_NAME, Span::new(lp, rp), NodeAs { single: SingleData { value: b } })
                } else {
                    self.callable_name()
                };
                expr = self.mk(
                    NodeKind::NODE_MEMBER,
                    Span::new(start, self.node_span(member).end),
                    NodeAs { member: MemberData { object: expr, member: member } },
                );
            } else if self.match(TokenType::PathSeparator) {
                if self.check(TokenType::LessThan) {
                    let b0 = self.bind_buf.len();
                    let types = self.parse_type_args();
                    if self.bind_buf.len() != b0 {
                        let bs = self.node_span(self.bind_buf[b0]);
                        self.errors.emit_span(
                            dc::ASSOCIATED_TYPE_BINDING_ONLY_ALLOWED_GENERIC,
                            bs,
                            format("an associated type binding is only allowed in a generic bound"),
                        );
                        self.bind_buf.truncate(b0);
                    }
                    let inner = expr;
                    // A method's turbofish (`x.m::<T>`) stays on its member, so the call keeps the
                    // member callee a method call has.
                    let im = *self.ast.at_const(inner);
                    if im.kind == NodeKind::NODE_MEMBER && !im.as_member().path && im.as_data.member.targs.len == 0 {
                        self.ast.at(inner).as_data.member.targs = types;
                        self.ast.at(inner).span.end = self.previous_end();
                        continue;
                    }
                    expr = self.fin(
                        NodeKind::NODE_GENERIC_SPECIALIZATION,
                        start,
                        NodeAs { specialization: SpecializationData { expression: inner, types: types } },
                    );
                    if grammar == ExpressionGrammar::EXPR_FULL && self.check(TokenType::LeftBrace) {
                        let mut tp: NodeId;
                        if self.ast.at_const(inner).kind == NodeKind::NODE_MEMBER {
                            tp = self.path_chain_to_type_path(inner, start);
                        } else {
                            let mark = self.ast.mark();
                            self.ast.push(inner);
                            tp = self.fin(
                                NodeKind::NODE_TYPE_PATH,
                                start,
                                NodeAs { type_path: TypePathData { parts: self.ast.commit(mark) } },
                            );
                        }
                        if self.ast.at_const(tp).as_data.type_path.args.len != 0 {
                            self.errors.emit_span(
                                dc::PATH_TAKES_TYPE_ARGUMENTS_ONLY_ONCE,
                                self.node_span(tp),
                                format("a path takes type arguments only once"),
                            );
                        }
                        self.ast.at(tp).as_data.type_path.args = types;
                        expr = self.parse_struct_initializer_after(tp, start);
                    }
                } else {
                    let member = self.callable_name();
                    expr = self.mk(
                        NodeKind::NODE_MEMBER,
                        Span::new(start, self.node_span(member).end),
                        NodeAs { member: MemberData { object: expr, member: member, path: true } },
                    );
                    if grammar == ExpressionGrammar::EXPR_FULL && self.check(TokenType::LeftBrace) {
                        let tp = self.path_chain_to_type_path(expr, start);
                        expr = self.parse_struct_initializer_after(tp, start);
                    }
                }
            } else if self.match(TokenType::Question) {
                expr = self.fin(
                    NodeKind::NODE_UNARY,
                    start,
                    NodeAs { unary: UnaryData { op: Question, operand: expr, qualifier: TYPE_QUAL_NONE } },
                );
            } else {
                break;
            }
        }
        return expr;
    }

    fn parse_unary_mode(self: &mut Self, grammar: ExpressionGrammar) NodeId {
        if self.depth >= PARSE_MAX_DEPTH {
            self.error_here("expression nested too deeply");
            return NODE_NONE;
        }
        self.depth = self.depth + 1;
        let result = if self.check(TokenType::AmpersandAmpersand) {
            // `&&x` lexes as one token: it is `&(&x)`, and the inner `&` takes any `mut`.
            let op = self.advance();
            let qualifier = pick(
                self.match(TokenType::Mut),
                TypeQualifier::TYPE_QUAL_MUT,
                TypeQualifier::TYPE_QUAL_NONE,
            );
            let operand = self.parse_unary_mode(grammar);
            let end = self.outer(operand).end;
            let inner = self.mk(
                NodeKind::NODE_UNARY,
                Span::new(op.start() + 1, end),
                NodeAs { unary: UnaryData { op: Ampersand, operand: operand, qualifier: qualifier } },
            );
            self.mk(
                NodeKind::NODE_UNARY,
                Span::new(op.start(), end),
                NodeAs { unary: UnaryData { op: Ampersand, operand: inner, qualifier: TYPE_QUAL_NONE } },
            )
        } else if !Parser::unary_operator(self.peek_type()) {
            self.parse_postfix_after_mode(self.parse_primary_mode(grammar), grammar)
        } else {
            let op = self.advance();
            let qualifier = pick(
                op.kind() == TokenType::Ampersand && self.match(TokenType::Mut),
                TypeQualifier::TYPE_QUAL_MUT,
                TypeQualifier::TYPE_QUAL_NONE,
            );
            let operand = if op.kind() == TokenType::Unsafe && self.check(TokenType::LeftBrace) {
                self.parse_block()
            } else {
                self.parse_unary_mode(grammar)
            };
            self.mk(
                NodeKind::NODE_UNARY,
                Span::new(op.start(), self.outer(operand).end),
                NodeAs { unary: UnaryData { op: op.kind(), operand: operand, qualifier: qualifier } },
            )
        };
        self.depth = self.depth - 1;
        return result;
    }

    @always_inline
    fn add_binary(self: &mut Self, left: NodeId, op: TokenType, right: NodeId) NodeId {
        if op == TokenType::PipeGreater {
            self.ast.sugar_marks = self.ast.sugar_marks + 1;
        }
        return self.mk(
            NodeKind::NODE_BINARY,
            Span::new(self.outer(left).start, self.outer(right).end),
            NodeAs { binary: BinaryData { op: op, left: left, right: right } },
        );
    }

    // `as` binds looser than every prefix operator (`*x as T` is `(*x) as T`) and tighter than
    // any binary operator; left-associative chains (`x as A as B`) stay flat here.
    // `x as? T` takes a pattern type, generic arguments included (`Option<u32> is Some(_)`).
    fn parse_cast_after(self: &mut Self, mut expr: NodeId) NodeId {
        while self.match(TokenType::As) {
            let checked = self.match(TokenType::Question);
            let cast_type = if checked {
                self.parse_type()
            } else {
                self.parse_cast_type()
            };
            if !checked && self.at_word("is") {
                self.error_here("a cast cannot make a pattern type: 'as?' gives an Option of it");
            }
            expr = self.mk(
                NodeKind::NODE_CAST,
                Span::new(self.outer(expr).start, self.node_span(cast_type).end),
                NodeAs { cast: CastData { expression: expr, ty: cast_type, checked: checked } },
            );
        }
        return expr;
    }

    fn parse_cast_mode(self: &mut Self, grammar: ExpressionGrammar) NodeId {
        return self.parse_cast_after(self.parse_unary_mode(grammar));
    }

    // The binary operator at the cursor. The lexer emits only single '>' tokens (so nested generics
    // can close); adjacent ones glue back into '>>', '>=' and '>>='. RightShiftEqual (precedence 0)
    // ends every binary chain, so the expression level reads it as an assignment.
    const fn binary_op(self: &Self) TokenType {
        let k = self.peek_type();
        if k != TokenType::GreaterThan || !self.glued(1) {
            return k;
        }
        let k1 = self.tokens[self.current + 1].kind();
        if k1 == TokenType::Equal {
            return GreaterThanEqual;
        }
        if k1 != TokenType::GreaterThan {
            return k;
        }
        if self.glued(2) && self.tokens[self.current + 2].kind() == TokenType::Equal {
            return RightShiftEqual;
        }
        return RightShift;
    }

    // The number of tokens `binary_op` glued into `op`.
    const fn op_tokens(op: TokenType) usize {
        return switch op {
            RightShiftEqual => 3,
            RightShift | GreaterThanEqual => 2,
            _ => 1,
        };
    }

    // Whether token `current + k` starts where token `current + k - 1` ends.
    const fn glued(self: &Self, k: usize) bool {
        return self.tokens[self.current + k - 1].end() == self.tokens[self.current + k].start();
    }

    // Precedence climbing: one call per operand. Every binary operator but `==>` is left-associative;
    // the call returns at the first operator that binds looser than `level` (at least 1).
    fn parse_binary_level_from_mode(self: &mut Self, left: NodeId, level: i32, grammar: ExpressionGrammar) NodeId {
        let mut expression = left;
        let mut chain: u32 = 0;
        loop {
            let op = self.binary_op();
            let prec = Parser::precedence(op);
            if prec < level {
                break;
            }
            chain = chain + 1;
            if chain > 4096 {
                self.error_here("expression nested too deeply");
                break;
            }
            self.current = self.current + Parser::op_tokens(op);
            let mut right = self.parse_cast_mode(grammar);
            // `a ==> b ==> c` is `a ==> (b ==> c)`.
            let rassoc = op == TokenType::Implies;
            if Parser::precedence(self.binary_op()) > prec || rassoc && self.binary_op() == TokenType::Implies {
                right = self.parse_binary_level_from_mode(right, pick(rassoc, prec, prec + 1), grammar);
            }
            expression = self.add_binary(expression, op, right);
        }
        return expression;
    }

    fn parse_binary_level_mode(self: &mut Self, level: i32, grammar: ExpressionGrammar) NodeId {
        return self.parse_binary_level_from_mode(self.parse_cast_mode(grammar), level, grammar);
    }

    fn parse_expression_from_mode(self: &mut Self, first: NodeId, grammar: ExpressionGrammar) NodeId {
        let left = self.parse_binary_level_from_mode(first, 1, grammar);
        if self.check(TokenType::Range) || self.check(TokenType::RangeInclusive) {
            return self.parse_range_value_mode(left, grammar);
        }
        let op = self.binary_op();
        if !Parser::assignment_operator(op) {
            return left;
        }
        if self.depth >= PARSE_MAX_DEPTH {
            self.error_here("expression nested too deeply");
            return left;
        }
        self.depth = self.depth + 1;
        self.current = self.current + Parser::op_tokens(op);
        let right = self.parse_expression_mode(grammar);
        self.depth = self.depth - 1;
        return self.mk(
            NodeKind::NODE_ASSIGNMENT,
            Span::new(self.outer(left).start, self.outer(right).end),
            NodeAs { binary: BinaryData { op: op, left: left, right: right } },
        );
    }

    fn parse_expression_mode(self: &mut Self, grammar: ExpressionGrammar) NodeId {
        if self.check(TokenType::Range) || self.check(TokenType::RangeInclusive) {
            return self.parse_range_value_mode(NODE_NONE, grammar);
        }
        return self.parse_expression_from_mode(self.parse_cast_mode(grammar), grammar);
    }

    pub(package) fn parse_expression(self: &mut Self) NodeId {
        return self.parse_expression_mode(ExpressionGrammar::EXPR_FULL);
    }

    pub(package) fn parse_condition_expression(self: &mut Self) NodeId {
        return self.parse_expression_mode(ExpressionGrammar::EXPR_CONDITION);
    }

    fn parse_range_bound_mode(self: &mut Self, context: RangeContext, grammar: ExpressionGrammar) NodeId {
        if context == RangeContext::RANGE_PATTERN {
            return self.parse_pattern_atom();
        }
        return self.parse_expression_mode(grammar);
    }

    pub(package) const fn starts_range_bound(self: &Self, context: RangeContext) bool {
        let t = self.peek_type();
        if context == RangeContext::RANGE_PATTERN {
            return Parser::is_literal_token(t) || Parser::is_identifier_token(t) || t == TokenType::LeftParen || t == TokenType::Minus;
        }
        return Parser::is_literal_token(t) || Parser::is_identifier_token(t) || t == TokenType::LeftParen || t == TokenType::SelfLower || t == TokenType::SelfUpper || t == TokenType::Switch || t == TokenType::Sizeof || t == TokenType::Alignof || t == TokenType::MatchertextBegin || Parser::unary_operator(
            t,
        );
    }

    fn parse_range_mode(self: &mut Self, context: RangeContext, grammar: ExpressionGrammar) NodeId {
        let open_start = self.check(TokenType::Range) || self.check(TokenType::RangeInclusive);
        let start_node = if open_start {
            NODE_NONE
        } else {
            self.parse_range_bound_mode(context, grammar)
        };
        if !self.check(TokenType::Range) && !self.check(TokenType::RangeInclusive) {
            return start_node;
        }
        let op_start = self.raw_peek().start();
        let inclusive = self.advance().kind() == TokenType::RangeInclusive;
        let end = if self.starts_range_bound(context) {
            self.parse_range_bound_mode(context, grammar)
        } else {
            NODE_NONE
        };
        if context != RangeContext::RANGE_PATTERN {
            return self.finish_range(NodeKind::NODE_RANGE, start_node, op_start, inclusive, end);
        }
        self.pattern_bound(start_node);
        self.pattern_bound(end);
        return self.finish_range(NodeKind::NODE_PATTERN_RANGE, start_node, op_start, inclusive, end);
    }

    // Range pattern bound `b` is a value: a plain name there names a constant, and turns into the
    // constant pattern of that name; any other pattern is an error.
    fn pattern_bound(self: &mut Self, b: NodeId) {
        if b == NODE_NONE {
            return;
        }
        let n = *self.ast.at_const(b);
        if n.kind == NodeKind::NODE_PATTERN_LITERAL {
            return;
        }
        let pd = n.as_data.pattern;
        if n.kind == NodeKind::NODE_PATTERN_NAME && pd.children.len == 0 && !self.ast.at_const(pd.name).as_name().is_mutable {
            self.ast.at(b).kind = NODE_PATTERN_LITERAL;
            self.ast.at(b).as_data = NodeAs { single: SingleData { value: pd.name } };
            return;
        }
        self.errors.emit_span(dc::RANGE_BOUND_MUST_CONSTANT, n.span, format("a range bound must be a constant"));
    }

    // The range node from its parts; `op_start` is where the `..` or `..=` starts.
    fn finish_range(self: &mut Self, kind: NodeKind, start_node: NodeId, op_start: u32, inclusive: bool, end: NodeId) NodeId {
        if start_node == NODE_NONE && end == NODE_NONE {
            self.error_here("a range needs a start and/or an end");
        } else if inclusive && end == NODE_NONE {
            self.error_here("an inclusive range '..=' needs an end");
        }
        let lo = if start_node != NODE_NONE {
            self.outer(start_node).start
        } else {
            op_start
        };
        let hi = if end != NODE_NONE {
            self.outer(end).end
        } else {
            self.previous_end()
        };
        return self.mk(
            kind,
            Span::new(lo, hi),
            NodeAs { pattern_range: PatternRangeData { start: start_node, end: end, inclusive: inclusive } },
        );
    }

    pub(package) fn parse_range(self: &mut Self, context: RangeContext) NodeId {
        return self.parse_range_mode(context, ExpressionGrammar::EXPR_FULL);
    }

    fn parse_range_value_mode(self: &mut Self, start_node: NodeId, grammar: ExpressionGrammar) NodeId {
        let op_start = self.raw_peek().start();
        let inclusive = self.advance().kind() == TokenType::RangeInclusive;
        let end = if self.starts_range_bound(RangeContext::RANGE_EXPR) {
            self.parse_binary_level_mode(1, grammar)
        } else {
            NODE_NONE
        };
        return self.finish_range(NodeKind::NODE_RANGE, start_node, op_start, inclusive, end);
    }

    pub(package) fn parse_let(self: &mut Self) NodeId {
        let start = self.raw_peek().start();
        self.advance();
        let is_mutable = self.match(TokenType::Mut);
        let name = if self.check(TokenType::LeftParen) {
            let tstart = self.raw_peek().start();
            self.advance();
            let mark = self.ast.mark();
            while !self.check(TokenType::RightParen) && !self.at_end() {
                self.ast.push(self.binder_name());
                if !self.match(TokenType::Comma) {
                    break;
                }
            }
            let children = self.ast.commit(mark);
            self.expect(TokenType::RightParen, "')'");
            self.fin(NodeKind::NODE_PATTERN_TUPLE, tstart, NodeAs { pattern: PatternData { children: children } })
        } else {
            self.identifier()
        };
        let mut ty = NODE_NONE;
        let mut value = NODE_NONE;
        if self.match(TokenType::Colon) {
            ty = self.parse_type();
            if self.match(TokenType::Equal) {
                value = self.parse_expression();
            }
        } else if self.match(TokenType::Equal) {
            value = self.parse_expression();
        } else {
            self.error_here("expected type annotation or initializer");
        }
        self.expect(TokenType::Semicolon, "';'");
        return self.fin(
            NodeKind::NODE_LET,
            start,
            NodeAs { let_stmt: LetData { name: name, ty: ty, value: value, is_mutable: is_mutable } },
        );
    }

    pub(package) fn desugar_let_match(
        self: &mut Self,
        start: u32,
        pattern: NodeId,
        value: NodeId,
        then_block: NodeId,
        mut else_branch: NodeId,
    ) NodeId {
        let end = self.previous_end();
        if else_branch == NODE_NONE {
            else_branch = self.mk(
                NodeKind::NODE_BLOCK,
                Span::new(end, end),
                NodeAs { block: BlockData { statements: NodeList { start: 0, len: 0 } } },
            );
        }
        let wild = self.ast.add(Node { kind: NODE_PATTERN_WILDCARD, span: Span::new(start, start) });
        let mark = self.ast.mark();
        self.ast.push(
            self.mk(
                NodeKind::NODE_MATCH_ARM,
                self.node_span(then_block),
                NodeAs { match_arm: MatchArmData { pattern: pattern, body: then_block } },
            ),
        );
        self.ast.push(
            self.mk(
                NodeKind::NODE_MATCH_ARM,
                self.node_span(else_branch),
                NodeAs { match_arm: MatchArmData { pattern: wild, body: else_branch } },
            ),
        );
        let arms = self.ast.commit(mark);
        return self.mk(
            NodeKind::NODE_MATCH,
            Span::new(start, end),
            NodeAs { match_expr: MatchData { value: value, arms: arms } },
        );
    }

    pub(package) fn parse_if(self: &mut Self) NodeId {
        let start = self.raw_peek().start();
        self.advance();
        if self.check(TokenType::Let) {
            self.advance();
            let pattern = self.parse_pattern_alts(start);
            self.expect(TokenType::Equal, "'='");
            let value = self.parse_condition_expression();
            let then_branch = self.parse_block();
            let mut else_branch = NODE_NONE;
            if self.match(TokenType::Else) {
                if self.check(TokenType::If) {
                    else_branch = self.parse_if();
                } else {
                    else_branch = self.parse_block();
                }
            }
            return self.desugar_let_match(start, pattern, value, then_branch, else_branch);
        }
        let condition = self.parse_condition_expression();
        let then_branch = self.parse_block();
        let mut else_branch = NODE_NONE;
        if self.match(TokenType::Else) {
            if self.check(TokenType::If) {
                else_branch = self.parse_if();
            } else {
                else_branch = self.parse_block();
            }
        }
        let id = self.mk(
            NodeKind::NODE_IF,
            Span::new(
                start,
                self.node_span(
                    if else_branch != NODE_NONE {
                        else_branch
                    } else {
                        then_branch
                    },
                ).end,
            ),
            NodeAs { if_stmt: IfData { condition: condition, then_branch: then_branch, else_branch: else_branch } },
        );
        if self.bc_cond(condition, false) {
            let _ = self.bc_cond(condition, true);
            self.ast.bc_sites.push(id);
        }
        return id;
    }

    pub(package) fn parse_loop_stmt(self: &mut Self, start: u32, label: Span) NodeId {
        let mut result = NODE_NONE;
        let mut invariants = Vector::<Contract>::new();
        switch self.peek_type() {
            While => {
                self.advance();
                // while-let desugars to: loop { match value { pattern => body, _ => break } }
                if self.check(TokenType::Let) {
                    self.advance();
                    let pattern = self.parse_pattern_alts(start);
                    self.expect(TokenType::Equal, "'='");
                    let value = self.parse_condition_expression();
                    let body = self.parse_block();
                    let end = self.previous_end();
                    let brk = self.ast.add(Node { kind: NODE_BREAK, span: Span::new(end, end) });
                    let brk_block = self.one_block(brk, Span::new(end, end));
                    let m = self.desugar_let_match(start, pattern, value, body, brk_block);
                    let lbody = self.one_block(self.expr_stmt(m), Span::new(start, end));
                    result = self.mk(
                        NodeKind::NODE_WHILE,
                        Span::new(start, end),
                        NodeAs { while_stmt: WhileData { body: lbody, label: label } },
                    );
                } else {
                    let condition = self.parse_condition_expression();
                    self.parse_loop_invariants(&mut invariants);
                    let body = self.parse_block();
                    result = self.mk(
                        NodeKind::NODE_WHILE,
                        Span::new(start, self.node_span(body).end),
                        NodeAs { while_stmt: WhileData { condition: condition, body: body, label: label } },
                    );
                }
            },
            Do => {
                self.advance();
                let body = self.parse_block();
                self.expect(TokenType::While, "'while'");
                let condition = self.parse_expression();
                self.expect(TokenType::Semicolon, "';'");
                result = self.fin(
                    NodeKind::NODE_WHILE,
                    start,
                    NodeAs { while_stmt: WhileData { condition: condition, body: body, is_do: true, label: label } },
                );
            },
            For | InlineFor | ParallelFor => {
                let mut kind = NodeKind::NODE_FOR;
                if self.check(TokenType::InlineFor) {
                    kind = NODE_INLINE_FOR;
                } else if self.check(TokenType::ParallelFor) {
                    kind = NODE_PARALLEL_FOR;
                    self.ast.sugar_marks |= SUGAR_PARFOR;
                }
                self.advance();
                if kind != NodeKind::NODE_FOR {
                    // The modifier token spans only `inline`/`parallel`; the `for` itself follows.
                    // (A label cannot reach here: the Label arm admits only while/do/for/loop.)
                    self.expect(TokenType::For, "'for'");
                }
                let binding = if kind == NodeKind::NODE_FOR {
                    self.parse_for_binding()
                } else {
                    self.identifier()
                };
                self.expect(TokenType::In, "'in'");
                let iterable = self.parse_range_mode(RangeContext::RANGE_FOR, ExpressionGrammar::EXPR_CONDITION);
                if kind == NodeKind::NODE_FOR {
                    self.parse_loop_invariants(&mut invariants);
                }
                let mut body = self.parse_block();
                if kind == NodeKind::NODE_PARALLEL_FOR {
                    // The body IS a closure over the binding: built here so resolve treats it as one
                    // and fills its captures; desugar then only wraps it in the std range() call.
                    let pmark = self.ast.mark();
                    self.ast.push(
                        self.mk(
                            NodeKind::NODE_PARAMETER,
                            self.node_span(binding),
                            NodeAs { parameter: ParameterData { name: binding } },
                        ),
                    );
                    let params = self.ast.commit(pmark);
                    body = self.mk_ext(
                        NodeKind::NODE_CLOSURE,
                        Span::new(start, self.node_span(body).end),
                        NodeExt { closure: ClosureData { params: params, body: body } },
                    );
                }
                result = self.mk_ext(
                    kind,
                    Span::new(start, self.node_span(body).end),
                    NodeExt { for_stmt: ForData { binding: binding, iterable: iterable, body: body, label: label } },
                );
            },
            _ => {
                self.advance();
                self.parse_loop_invariants(&mut invariants);
                let body = self.parse_block();
                result = self.mk(
                    NodeKind::NODE_WHILE,
                    Span::new(start, self.node_span(body).end),
                    NodeAs { while_stmt: WhileData { body: body, label: label } },
                );
            },
        }
        self.ast.set_contracts(result, &invariants);
        return result;
    }

    pub(package) fn parse_statement(self: &mut Self) NodeId {
        if self.depth >= PARSE_MAX_DEPTH {
            return self.error_skip("statement nested too deeply");
        }
        self.depth = self.depth + 1;
        let s = self.parse_statement_inner();
        self.depth = self.depth - 1;
        return s;
    }

    pub(package) fn parse_statement_inner(self: &mut Self) NodeId {
        let start = self.raw_peek().start();
        if self.check(TokenType::StaticAssert) {
            return self.parse_static_assert();
        }
        if self.at_assert_by() {
            return self.parse_assert_by();
        }
        if self.at_calc_stmt() {
            return self.parse_calc_stmt();
        }
        if self.at_ghost_stmt() {
            return self.parse_ghost_stmt();
        }
        let mut result = NODE_NONE;
        switch self.peek_type() {
            LeftBrace => {
                result = self.parse_block();
            },
            Let => {
                result = self.parse_let();
            },
            Const => {
                // A local constant is an item with an initializer: module syntax, whatever body
                // holds it (its value may enter a type, and the emitter materializes it).
                let outer_sink = self.ast.sink_body;
                self.ast.sink_body = false;
                result = self.parse_const();
                self.ast.sink_body = outer_sink;
                if result != NODE_NONE && self.ast.at(result).kind == NodeKind::NODE_CONST {
                    self.ast.at(result).as_data.const_def.is_local = true;
                }
            },
            Return => {
                self.advance();
                let mark = self.ast.mark();
                if !self.check(TokenType::Semicolon) {
                    loop {
                        self.ast.push(self.parse_expression());
                        if !self.match(TokenType::Comma) {
                            break;
                        }
                    }
                } else if self.nrets.len() != 0 {
                    // bare `return;` in a named-return fn: return the named bindings (the synthetic
                    // identifiers keep the signature spans, so the formatter prints `return;` back)
                    for i in 0..self.nrets.len() {
                        self.ast.push(self.nret_name(*self.nrets.at(i)));
                    }
                }
                let mut values = self.ast.commit(mark);
                if values.len > 1 {
                    // `return a, b;` and a bare `return;` of named results return the tuple `(a, b)`.
                    let tuple = self.mk(
                        NodeKind::NODE_TUPLE,
                        Span::new(
                            self.node_span(self.ast.list(values)[0]).start,
                            self.node_span(self.ast.list(values)[(values.len - 1) as usize]).end,
                        ),
                        NodeAs { array_literal: ArrayLiteralData { elements: values } },
                    );
                    values = self.one_list(tuple);
                }
                self.expect(TokenType::Semicolon, "';'");
                result = self.fin(NodeKind::NODE_RETURN, start, NodeAs { return_stmt: ReturnData { values: values } });
            },
            Break | Continue => {
                let kind = pick(self.check(TokenType::Break), NodeKind::NODE_BREAK, NodeKind::NODE_CONTINUE);
                self.advance();
                let mut label = Span::empty();
                if self.check(TokenType::Label) {
                    let lt = self.raw_peek();
                    label = lt.span();
                    self.advance();
                }
                let mut value = NODE_NONE;
                if kind == NodeKind::NODE_BREAK && !self.check(TokenType::Semicolon) {
                    value = self.parse_expression();
                }
                self.expect(TokenType::Semicolon, "';'");
                result = self.fin(kind, start, NodeAs { flow: FlowData { value: value, label: label } });
            },
            Defer => {
                self.advance();
                let mut mode: u8 = DEFER_ALWAYS;
                if self.check(TokenType::LeftParen) && self.current + 2 < self.tokens.len() && self.tokens[self.current + 1].kind() == TokenType::Identifier && self.tokens[self.current + 2].kind() == TokenType::RightParen {
                    let arg_tok = self.tokens[self.current + 1];
                    if self.text_is(arg_tok, "ok") {
                        self.advance();
                        self.advance();
                        self.advance();
                        mode = DEFER_OK;
                    } else if self.text_is(arg_tok, "err") {
                        self.advance();
                        self.advance();
                        self.advance();
                        mode = DEFER_ERR;
                    } else if self.current + 3 < self.tokens.len() && self.tokens[self.current + 3].kind() != TokenType::Semicolon {
                        self.advance();
                        self.error_here("expected 'ok' or 'err' in 'defer(...)'");
                        self.advance();
                        self.advance();
                    }
                }
                let is_block = self.check(TokenType::LeftBrace);
                let value = if is_block {
                    self.parse_block()
                } else {
                    self.parse_expression()
                };
                if !is_block {
                    self.expect(TokenType::Semicolon, "';'");
                }
                result = self.fin(
                    NodeKind::NODE_DEFER,
                    start,
                    NodeAs { single: SingleData { value: value, mode: mode } },
                );
            },
            Asm => {
                result = self.parse_asm();
            },
            Launch => {
                // Sugar keyword: `launch <closure>;`. Built as an expression-statement marker wrapping a call
                // to a placeholder callee (its name is never read). The HIR lowering seeds the callee's
                // resolution to the runtime shim and flips NODE_LAUNCH to NODE_EXPRESSION_STATEMENT before
                // typecheck, so downstream it is an ordinary `submit(<closure>);` statement.
                let kwspan = self.raw_peek().span();
                self.advance();
                let operand = self.parse_expression();
                self.expect(TokenType::Semicolon, "';'");
                let callee = self.make_name(kwspan);
                let args = self.one_list(operand);
                let inner = self.fin(
                    NodeKind::NODE_CALL,
                    start,
                    NodeAs { call: CallData { callee: callee, args: args } },
                );
                self.ast.sugar_marks |= SUGAR_LAUNCH;
                result = self.fin(NodeKind::NODE_LAUNCH, start, NodeAs { single: SingleData { value: inner } });
            },
            Select => {
                result = self.parse_select();
            },
            Switch => {
                // A statement `switch` ends at its `}`, as `if` and `loop` do.
                let s = self.parse_switch();
                if self.check(TokenType::Semicolon) {
                    self.error_here("a 'switch' statement ends at its '}': remove the ';'");
                    self.advance();
                }
                result = self.fin(
                    NodeKind::NODE_EXPRESSION_STATEMENT,
                    start,
                    NodeAs { single: SingleData { value: s } },
                );
            },
            If => {
                let f = self.parse_if();
                // if-let desugars to a match EXPRESSION; wrap it so it statement-positions, also as
                // the last `else` of an `if` chain (`} else if let ..`), which is a statement there too.
                // An if-let's `else if` chain is the match's other arm: a statement in a block there, so its
                // last `if` needs no `else`.
                let mut c = f;
                while c != NODE_NONE {
                    let k = self.ast.at_const(c).kind;
                    if k == NodeKind::NODE_IF {
                        let e = self.ast.at_const(c).as_data.if_stmt.else_branch;
                        if e != NODE_NONE && self.ast.at_const(e).kind == NodeKind::NODE_MATCH {
                            self.ast.at(c).as_data.if_stmt.else_branch = self.expr_stmt(e);
                        }
                        c = e;
                    } else if k == NodeKind::NODE_MATCH {
                        let arm = self.ast.list(self.ast.at_const(c).as_data.match_expr.arms)[1];
                        let b = self.ast.at_const(arm).as_data.match_arm.body;
                        if self.ast.at_const(b).kind == NodeKind::NODE_IF {
                            self.ast.at(arm).as_data.match_arm.body = self.one_block(b, self.node_span(b));
                        }
                        c = b;
                    } else {
                        c = NODE_NONE;
                    }
                }
                result = if f != NODE_NONE && self.ast.at_const(f).kind == NodeKind::NODE_MATCH {
                    self.expr_stmt(f)
                } else {
                    f
                };
            },
            Label => {
                let label = self.raw_peek().span();
                self.advance();
                self.expect(TokenType::Colon, "':'");
                if !self.check(TokenType::While) && !self.check(TokenType::Do) && !self.check(TokenType::For) && !self.check(
                    TokenType::Loop,
                ) {
                    self.error_here("a label must be followed by 'loop', 'while', 'do', or 'for'");
                    result = NODE_NONE;
                } else {
                    result = self.parse_loop_stmt(start, label);
                }
            },
            While | Do | For | Loop | InlineFor | ParallelFor => {
                result = self.parse_loop_stmt(start, Span::empty());
            },
            Unsafe => {
                let op = self.advance();
                let is_block = self.check(TokenType::LeftBrace);
                let operand = if is_block {
                    self.parse_block()
                } else {
                    self.parse_unary_mode(ExpressionGrammar::EXPR_FULL)
                };
                let unary = self.mk(
                    NodeKind::NODE_UNARY,
                    Span::new(start, self.outer(operand).end),
                    NodeAs { unary: UnaryData { op: op.kind(), operand: operand, qualifier: TYPE_QUAL_NONE } },
                );
                let cast = self.parse_cast_after(unary);
                let expression = self.parse_expression_from_mode(cast, ExpressionGrammar::EXPR_FULL);
                // a bare 'unsafe { ... }' statement needs no ';'; if the block turned out to be only
                // the prefix of a larger expression, the statement does, unless it ends its block
                let semi = (!is_block || expression != unary) && !self.check(TokenType::RightBrace);
                if semi {
                    self.expect(TokenType::Semicolon, "';'");
                }
                result = self.fin(
                    NodeKind::NODE_EXPRESSION_STATEMENT,
                    start,
                    NodeAs { single: SingleData { value: expression, semi: semi } },
                );
            },
            _ => {
                let expression = self.parse_expression();
                // The last expression of a block may omit its `;`: then it is the block's value.
                let semi = !self.check(TokenType::RightBrace);
                if semi {
                    self.expect(TokenType::Semicolon, "';'");
                }
                result = self.fin(
                    NodeKind::NODE_EXPRESSION_STATEMENT,
                    start,
                    NodeAs { single: SingleData { value: expression, semi: semi } },
                );
            },
        }
        return result;
    }

    // `select { <arm>* }` -- wait on several channel operations at once. Each arm is
    //     [<name> '='] <operation> '=>' <block>
    // with <operation> one of `ch.recv()`, `ch.send(v)`, `timeout(d)` or `default`. Single-token LL(1): the
    // arm's expression is parsed by the ordinary expression grammar (which already folds `name = ..` into an
    // assignment), and the binding falls out of that node rather than out of lookahead.
    fn parse_select(self: &mut Self) NodeId {
        let kw = self.raw_peek().span();
        self.advance();
        self.expect(TokenType::LeftBrace, "'{'");
        let mark = self.ast.mark();
        let mut timeouts = 0;
        let mut defaults = 0;
        let mut channels = 0;
        while !self.check(TokenType::RightBrace) && !self.at_end() {
            let before = self.current;
            let arm = self.parse_select_arm();
            if arm != NODE_NONE {
                let k = self.ast.at_const(arm).as_select_arm().kind;
                if k == SelectArmKind::SELECT_TIMEOUT {
                    timeouts = timeouts + 1;
                } else if k == SelectArmKind::SELECT_DEFAULT {
                    defaults = defaults + 1;
                } else {
                    channels = channels + 1;
                }
                self.ast.push(arm);
            }
            if self.current == before {
                self.advance(); // progress guarantee: a failed arm that consumed nothing must not loop
            }
        }
        let arms = self.ast.commit(mark);
        self.expect(TokenType::RightBrace, "'}'");
        if channels == 0 {
            self.errors.emit_span(
                dc::SELECT_NEEDS_LEAST_ONE_CH_RECV,
                kw,
                String::from_str("'select' needs at least one 'ch.recv()' or 'ch.send(v)' arm"),
            );
        }
        if timeouts > 1 || defaults > 1 {
            self.errors.emit_span(
                dc::SELECT_ALLOWS_MOST_ONE_TIMEOUT_ONE,
                kw,
                String::from_str("'select' allows at most one 'timeout' and one 'default' arm"),
            );
        }
        if timeouts != 0 && defaults != 0 {
            // `default` means "never wait", which makes any deadline unreachable.
            self.errors.emit_span(
                dc::SELECT_CANNOT_HAVE_BOTH_TIMEOUT_DEFAULT,
                kw,
                String::from_str("'select' cannot have both a 'timeout' and a 'default' arm"),
            );
        }
        self.ast.sugar_marks |= SUGAR_SELECT;
        return self.fin(NodeKind::NODE_SELECT, kw.start, NodeAs { block: BlockData { statements: arms } });
    }

    // One `select` arm. The operation call is taken APART here -- `ch.recv()` keeps only `ch` -- so the
    // resolver never meets the `recv`/`send`/`timeout` names, which are syntax, not values.
    fn parse_select_arm(self: &mut Self) NodeId {
        let start = self.raw_peek().start();
        let mut expr = self.parse_expression();
        let mut binding = NODE_NONE;
        let mut bad = false;
        if expr != NODE_NONE && self.ast.at_const(expr).kind == NodeKind::NODE_ASSIGNMENT && self.ast.at_const(expr).as_binary().op == TokenType::Equal {
            let name = self.ast.at_const(expr).as_data.binary.left;
            if self.ast.at_const(name).kind != NodeKind::NODE_IDENTIFIER {
                self.error_here("a 'select' arm binds a plain name");
                bad = true;
            } else {
                // A value-less `let`: the resolver declares it (so the body can use the name) and the
                // desugar fills in the operation as its initializer.
                binding = self.mk(NodeKind::NODE_LET, self.node_span(name), NodeAs { let_stmt: LetData { name: name } });
            }
            expr = self.ast.at_const(expr).as_data.binary.right;
        }
        let mut kind = SelectArmKind::SELECT_DEFAULT;
        let mut op = NODE_NONE;
        let mut value = NODE_NONE;
        let ek = if expr == NODE_NONE {
            NodeKind::NODE_NONE_KIND
        } else {
            self.ast.at_const(expr).kind
        };
        if ek == NodeKind::NODE_IDENTIFIER && self.span_text_is(self.ast.at_const(expr).as_data.name.text, "default") {
            kind = SELECT_DEFAULT;
        } else if ek == NodeKind::NODE_CALL {
            let cd = self.ast.at_const(expr).as_data.call;
            let ck = self.ast.at_const(cd.callee).kind;
            let cn = if ck == NodeKind::NODE_IDENTIFIER {
                self.ast.at_const(cd.callee).as_data.name.text
            } else {
                Span::empty()
            };
            if ck == NodeKind::NODE_IDENTIFIER && self.span_text_is(cn, "timeout") {
                kind = SELECT_TIMEOUT;
                if cd.args.len != 1 {
                    self.error_here("'timeout' takes one duration");
                    bad = true;
                } else {
                    op = self.ast.list(cd.args)[0];
                }
            } else if ck == NodeKind::NODE_MEMBER {
                let md = self.ast.at_const(cd.callee).as_member();
                let mname = self.ast.at_const(md.member).as_data.name.text;
                if self.span_text_is(mname, "recv") && cd.args.len == 0 {
                    kind = SELECT_RECV;
                    op = md.object;
                } else if self.span_text_is(mname, "send") && cd.args.len == 1 {
                    kind = SELECT_SEND;
                    op = md.object;
                    value = self.ast.list(cd.args)[0];
                } else {
                    self.error_here("a 'select' arm operation is 'ch.recv()', 'ch.send(v)', 'timeout(d)' or 'default'");
                    bad = true;
                }
            } else {
                self.error_here("a 'select' arm operation is 'ch.recv()', 'ch.send(v)', 'timeout(d)' or 'default'");
                bad = true;
            }
        } else {
            self.error_here("a 'select' arm operation is 'ch.recv()', 'ch.send(v)', 'timeout(d)' or 'default'");
            bad = true;
        }
        if !bad && binding != NODE_NONE && (kind == SelectArmKind::SELECT_TIMEOUT || kind == SelectArmKind::SELECT_DEFAULT) {
            self.error_here("a 'timeout' or 'default' arm binds nothing");
            bad = true;
        }
        // The channel is named twice by the lowering (arm it, then take from it), so it has to be a place
        // whose evaluation means the same both times. Anything else: bind it to a local first.
        if !bad && (kind == SelectArmKind::SELECT_RECV || kind == SelectArmKind::SELECT_SEND) && !self.is_select_place(
            op,
        ) {
            self.error_here("a 'select' arm's channel must be a name or a field path");
            bad = true;
        }
        // Consume the rest of the arm even after an error, so the next arm still parses.
        self.expect(TokenType::FatArrow, "'=>'");
        let body = self.parse_block();
        if bad {
            return NODE_NONE;
        }
        return self.fin(
            NodeKind::NODE_SELECT_ARM,
            start,
            NodeAs { select_arm: SelectArmData { binding: binding, op: op, value: value, body: body, kind: kind } },
        );
    }

    const fn is_select_place(self: &Self, id: NodeId) bool {
        let k = self.ast.at_const(id).kind;
        if k == NodeKind::NODE_IDENTIFIER {
            return true;
        }
        if k == NodeKind::NODE_MEMBER {
            return self.is_select_place(self.ast.at_const(id).as_data.member.object);
        }
        return false;
    }

    const fn span_text_is(self: &Self, sp: Span, s: str) bool {
        return self.text_is(Token::new(TokenType::Identifier, sp.start, sp.end - sp.start), s);
    }

    pub(package) fn parse_block(self: &mut Self) NodeId {
        let start = self.raw_peek().start();
        self.expect(TokenType::LeftBrace, "'{'");
        let mark = self.ast.mark();
        while !self.check(TokenType::RightBrace) && !self.at_end() {
            let before = self.current;
            self.ast.push(self.parse_statement());
            if self.current == before {
                self.advance(); // progress guarantee: a failed statement that consumed nothing must not loop
            }
        }
        let statements = self.ast.commit(mark);
        self.expect(TokenType::RightBrace, "'}'");
        return self.fin(NodeKind::NODE_BLOCK, start, NodeAs { block: BlockData { statements: statements } });
    }

    pub(package) const fn attr_kind_of(self: &Self, name: Token, wants_str: &mut bool, wants_int: &mut bool) i32 {
        let t: [](str<'static>, AttrKind) = C_ATTRS;
        for i in 0..t.len() {
            if self.text_is(name, t[i].0) {
                *wants_str = i > C_ATTR_ALIGN && i < C_ATTR_STR_END;
                *wants_int = i == C_ATTR_ALIGN;
                return t[i].1 as i32;
            }
        }
        *wants_str = false;
        *wants_int = false;
        return -1;
    }

    fn parse_attribute_syntax(self: &mut Self) AttrSyntax {
        self.advance();
        let empty = Token::new(TokenType::Eof, self.previous_end(), 0);
        if !Parser::is_identifier_token(self.peek_type()) && !self.check(TokenType::Unsafe) && !self.check(
            TokenType::Import,
        ) {
            self.error_here("expected an attribute path after '@'");
            return AttrSyntax { namespace: empty, name: empty, arg_start: self.current, arg_end: self.current };
        }
        let namespace = self.advance();
        let mut name = namespace;
        let mut parts: u32 = 1;
        while self.match(TokenType::Dot) {
            if !Parser::is_identifier_token(self.peek_type()) && !self.check(TokenType::Import) {
                self.error_here("expected an attribute name after '.'");
                break;
            }
            name = self.advance();
            parts = parts + 1;
        }
        let has_args = self.match(TokenType::LeftParen);
        let arg_start = self.current;
        let mut expr = NODE_NONE;
        if has_args && !self.check(TokenType::RightParen) {
            let mut ws = false;
            let mut wi = false;
            let k = if parts == 1 && self.text_is(namespace, "target_feature") {
                AttrKind::ATTR_TARGET_FEATURE as i32
            } else if parts == 1 && self.text_is(namespace, "simd_impl") {
                AttrKind::ATTR_SIMD_IMPL as i32
            } else if parts == 1 && self.text_is(namespace, "layout") {
                AttrKind::ATTR_LAYOUT as i32
            } else if parts == 1 && self.text_is(namespace, "refines") {
                AttrKind::ATTR_REFINES as i32
            } else if parts == 1 {
                self.attr_kind_of(namespace, &mut ws, &mut wi)
            } else {
                -1
            };
            if k >= 0 && attr_expr_args(k as u8) != 0 {
                expr = self.parse_attr_expr(k == AttrKind::ATTR_ALIGN as i32);
            }
        }
        if has_args {
            let mut depth: u32 = 1;
            while depth > 0 && !self.at_end() {
                if self.check(TokenType::LeftParen) {
                    depth = depth + 1;
                } else if self.check(TokenType::RightParen) {
                    depth = depth - 1;
                    if depth == 0 {
                        break;
                    }
                }
                self.advance();
            }
        }
        let arg_end = self.current;
        if has_args {
            self.expect(TokenType::RightParen, "')'");
        }
        return AttrSyntax {
            namespace: namespace,
            name: name,
            parts: parts,
            has_args: has_args,
            arg_start: arg_start,
            arg_end: arg_end,
            expr: expr,
        };
    }

    // The arguments of an attribute that takes constant expressions, parsed into the module arena
    // (they are checked with their owner): one expression, or a NODE_TUPLE of several spanning the
    // text between the parentheses; for `@align` (`lit`) NODE_NONE for a lone integer literal (the
    // literal form, read from its token). Stops before the closing ')'.
    fn parse_attr_expr(self: &mut Self, lit: bool) NodeId {
        let outer_sink = self.ast.sink_body;
        self.ast.sink_body = false;
        let mut expr = NODE_NONE;
        if !lit {
            // Several arguments: a tuple whose span starts at the attribute's `(`, unlike a
            // parenthesized tuple argument (`expr_args`). A trailing comma adds none.
            let start = self.tokens[self.current - 1].start();
            expr = self.parse_expression();
            if self.check(TokenType::Comma) {
                let mark = self.ast.mark();
                self.ast.push(expr);
                let mut n: u32 = 1;
                while self.match(TokenType::Comma) && !self.check(TokenType::RightParen) && !self.at_end() {
                    self.ast.push(self.parse_expression());
                    n += 1;
                }
                let elems = self.ast.commit(mark);
                if n > 1 {
                    expr = self.mk(
                        NodeKind::NODE_TUPLE,
                        Span::new(start, self.previous_end()),
                        NodeAs { array_literal: ArrayLiteralData { elements: elems } },
                    );
                }
            }
        } else if self.check(TokenType::IntegerLiteral) {
            let lit = self.advance();
            if !self.check(TokenType::RightParen) {
                let head = self.mk(
                    NodeKind::NODE_LITERAL,
                    lit.span(),
                    NodeAs { literal: LiteralData { raw: lit.span(), token_type: lit.kind() } },
                );
                expr = self.parse_expression_from_mode(
                    self.parse_cast_after(self.parse_postfix_after_mode(head, ExpressionGrammar::EXPR_FULL)),
                    ExpressionGrammar::EXPR_FULL,
                );
            }
        } else {
            expr = self.parse_expression();
        }
        self.ast.sink_body = outer_sink;
        if !self.check(TokenType::RightParen) {
            self.error_here("expected ')' after the attribute argument");
        }
        return expr;
    }

    const fn attr_arg(self: &Self, syntax: &AttrSyntax, offset: usize) Token {
        return self.tokens[syntax.arg_start + offset];
    }

    const fn attr_arg_count(syntax: &AttrSyntax) usize {
        return syntax.arg_end - syntax.arg_start;
    }

    // An integer-literal attribute argument, decoded with the lexer's rules: a 0x/0o/0b prefix selects the
    // base (a leading 0 alone does not), `_` separates digits, and a type suffix is ignored. A value that
    // does not fit in u32 is diagnosed.
    fn parse_attr_int(self: &mut Self, lit: Token) u32 {
        let mut end = lit.end();
        ast_numeric_suffix(self.source, lit.start(), lit.end(), &mut end);
        let mut i = lit.start();
        let mut base: u64 = 10;
        if end - i > 2 && self.source[i as usize] == b'0' {
            let c = self.source[(i + 1) as usize] | 0x20u8;
            if c == b'x' {
                base = 16;
            } else if c == b'o' {
                base = 8;
            } else if c == b'b' {
                base = 2;
            }
            if base != 10 {
                i = i + 2;
            }
        }
        let mut v: u64 = 0;
        while i < end {
            let ch = self.source[i as usize];
            if ch != b'_' {
                let d = if ch <= b'9' {
                    ch - b'0'
                } else {
                    (ch | 0x20u8) - b'a' + 10u8
                };
                v = v * base + d as u64;
                if v > 0xFFFFFFFF {
                    self.errors.emit_span(
                        dc::INTEGER_ARGUMENT_DOES_NOT_FIT_U32,
                        lit.span(),
                        String::from_str("integer argument does not fit in u32"),
                    );
                    return 0;
                }
            }
            i = i + 1;
        }
        return v as u32;
    }

    // The `@test(...)` list: `should_panic` and `timeout = N` (seconds, at least 1), each at most once, in
    // any order, separated by commas. Encoded in `out.arg`: TEST_SHOULD_PANIC, and the timeout shifted by
    // TEST_TIMEOUT_SHIFT (0: the run's global timeout).
    fn parse_test_args(self: &mut Self, syntax: &AttrSyntax, ns: Token, out: &mut Attr) {
        let argc = Parser::attr_arg_count(syntax);
        let mut panic_seen = false;
        let mut timeout: u32 = 0;
        let mut i: usize = 0;
        let mut bad = argc == 0;
        while i < argc && !bad {
            let t = self.attr_arg(syntax, i);
            if t.kind() == TokenType::Identifier && self.text_is(t, "should_panic") && !panic_seen {
                panic_seen = true;
                i = i + 1;
            } else if t.kind() == TokenType::Identifier && self.text_is(t, "timeout") && timeout == 0 && i + 2 < argc && self.attr_arg(
                syntax,
                i + 1,
            ).kind() == TokenType::Equal && self.attr_arg(syntax, i + 2).kind() == TokenType::IntegerLiteral {
                timeout = self.parse_attr_int(self.attr_arg(syntax, i + 2));
                if timeout == 0 || timeout > 0x7FFFFFFF {
                    bad = true;
                }
                i = i + 3;
            } else {
                bad = true;
            }
            if !bad && i < argc {
                bad = self.attr_arg(syntax, i).kind() != TokenType::Comma || i + 1 == argc;
                i = i + 1;
            }
        }
        if bad {
            self.errors.emit_span(
                dc::ATTRIBUTE_TEST_ACCEPTS_SHOULD_PANIC_TIMEOUT_N,
                ns.span(),
                String::from_str(
                    "attribute '@test' accepts 'should_panic' and 'timeout = N' (N seconds, at least 1), each at most once",
                ),
            );
            return;
        }
        out.arg = pick(panic_seen, TEST_SHOULD_PANIC, 0u32) | timeout << TEST_TIMEOUT_SHIFT;
    }

    // `@platform(...)` (is_arch false) or `@arch(...)`, its sibling on the instruction-set axis: the list
    // grammar is identical, only the axis's names differ.
    fn parse_axis_attr(self: &mut Self, syntax: &AttrSyntax, out: &mut Attr, is_arch: bool) {
        if !syntax.has_args {
            self.errors.emit_span(
                dc::INVALID_PLATFORM_ATTRIBUTE,
                syntax.namespace.span(),
                String::from_str(
                    pick(
                        is_arch,
                        "attribute '@arch' requires an architecture list, e.g. '@arch(x86_64)' or '@arch(x86_64 | aarch64)'",
                        "attribute '@platform' requires a platform list, e.g. '@platform(windows)' or '@platform(linux | macos)'",
                    ),
                ),
            );
            return;
        }
        let names = tgt::axis_names(is_arch);
        let count = Parser::attr_arg_count(syntax);
        let mut i: usize = 0;
        let mut mask: u32 = 0;
        let mut valid = count != 0;
        while valid && i < count {
            let neg = self.attr_arg(syntax, i).kind() == TokenType::Bang;
            if neg {
                i = i + 1;
            }
            if i >= count || self.attr_arg(syntax, i).kind() != TokenType::Identifier {
                valid = false;
                break;
            }
            // An unknown name is no target of this compiler: it adds no bit, so an item it alone admits is
            // never compiled, and a new target's name needs no release first.
            let p = self.attr_arg(syntax, i);
            let mut bit: u32 = 0;
            for k in 0..names.len() {
                if self.text_is(p, names[k]) {
                    bit = 1u32 << k as u32;
                }
            }
            // `!x` is every OTHER platform: the complement over the whole set, which grows with it.
            let all = (1u32 << names.len() as u32) - 1;
            mask = mask | pick(neg, bit ^ all, bit);
            i = i + 1;
            if i < count {
                if self.attr_arg(syntax, i).kind() != TokenType::Pipe {
                    valid = false;
                    break;
                }
                i = i + 1;
            }
        }
        if !valid {
            let t = if i < count {
                self.attr_arg(syntax, i)
            } else {
                syntax.name
            };
            self.errors.emit_span(
                pick(is_arch, dc::EXPECTED_ARCHITECTURE_NAME, dc::EXPECTED_PLATFORM_NAME),
                t.span(),
                format("expected {} name: {}", pick(is_arch, "an architecture", "a platform"), tgt::axis_list(is_arch)),
            );
            return;
        }
        out.arg = mask;
    }

    // `@when(c)`: `c` over the boolean build constants (`bc_is_bool`) with `!`, `&&`, `||` and
    // parentheses, kept as its truth table in `out.arg`: bit `k` is the value of `c` when bit
    // `when_var(K)` of `k` is the value of constant `K`. The build filter reads the bit of its settings.
    fn parse_when_attr(self: &mut Self, syntax: &AttrSyntax, out: &mut Attr) {
        let count = Parser::attr_arg_count(syntax);
        let mut i: usize = 0;
        let mut table: u32 = 0;
        if count != 0 && self.when_or(syntax, &mut i, &mut table, 0) && i == count {
            out.arg = table;
            return;
        }
        let t = if i < count {
            self.attr_arg(syntax, i)
        } else {
            syntax.name
        };
        self.errors.emit_span(
            dc::WHEN_TAKES_CONDITION_OVER_TEST_THREAD_SANITIZER,
            t.span(),
            format(
                "'@when' takes a condition over TEST, LOCKDEP and OVERFLOW_CHECKS with '!', '&&', '||' and parentheses",
            ),
        );
    }

    // `a || b || ..` of `@when` arguments from token `*i`: its truth table into `*t`; false on a
    // syntax error, with `*i` at the token.
    fn when_or(self: &Self, syntax: &AttrSyntax, i: &mut usize, t: &mut u32, depth: u32) bool {
        if !self.when_and(syntax, i, t, depth) {
            return false;
        }
        while *i < Parser::attr_arg_count(syntax) && self.attr_arg(syntax, *i).kind() == TokenType::PipePipe {
            *i += 1;
            let mut r: u32 = 0;
            if !self.when_and(syntax, i, &mut r, depth) {
                return false;
            }
            *t = *t | r;
        }
        return true;
    }

    // `a && b && ..` of `@when` arguments, as `when_or`.
    fn when_and(self: &Self, syntax: &AttrSyntax, i: &mut usize, t: &mut u32, depth: u32) bool {
        if !self.when_unary(syntax, i, t, depth) {
            return false;
        }
        while *i < Parser::attr_arg_count(syntax) && self.attr_arg(syntax, *i).kind() == TokenType::AmpersandAmpersand {
            *i += 1;
            let mut r: u32 = 0;
            if !self.when_unary(syntax, i, &mut r, depth) {
                return false;
            }
            *t = *t & r;
        }
        return true;
    }

    // A constant, `!x` or `(c)` of `@when` arguments, as `when_or`. Nesting stops at 32 levels.
    fn when_unary(self: &Self, syntax: &AttrSyntax, i: &mut usize, t: &mut u32, depth: u32) bool {
        if *i >= Parser::attr_arg_count(syntax) || depth >= 32 {
            return false;
        }
        let tk = self.attr_arg(syntax, *i);
        if tk.kind() == TokenType::Bang {
            *i += 1;
            if !self.when_unary(syntax, i, t, depth + 1) {
                return false;
            }
            *t = ~*t;
            return true;
        }
        if tk.kind() == TokenType::LeftParen {
            *i += 1;
            if !self.when_or(syntax, i, t, depth + 1) {
                return false;
            }
            if *i >= Parser::attr_arg_count(syntax) || self.attr_arg(syntax, *i).kind() != TokenType::RightParen {
                return false;
            }
            *i += 1;
            return true;
        }
        if tk.kind() != TokenType::Identifier {
            return false;
        }
        let k = bc_index(diag::span_str(self.source, tk.start(), tk.end()));
        if !bc_is_bool(k) {
            return false;
        }
        // The constant is true at the indices whose bit `when_var(k)` is set.
        let j = when_var(k);
        *t = 0;
        for x in 0..32u32 {
            if (x >> j & 1u32) != 0 {
                *t = *t | 1u32 << x;
            }
        }
        *i += 1;
        return true;
    }

    // `asm("template" : outs : ins : clobbers);` -- GCC extended assembly, passed through verbatim.
    // Every section is optional from the left, exactly as in C. Operands are `"constraint"(expr)` and are
    // stored as flat constraint/expression pairs; clobbers are bare string literals.
    fn parse_asm(self: &mut Self) NodeId {
        let start = self.raw_peek().start();
        self.advance(); // `asm`
        self.expect(TokenType::LeftParen, "'('");
        let template = self.parse_asm_string("an asm template");
        let mut outs = NodeList { start: 0, len: 0 };
        let mut ins = NodeList { start: 0, len: 0 };
        let mut clob = NodeList { start: 0, len: 0 };
        if self.match(TokenType::Colon) {
            outs = self.parse_asm_operands();
            if self.match(TokenType::Colon) {
                ins = self.parse_asm_operands();
                if self.match(TokenType::Colon) {
                    clob = self.parse_asm_clobbers();
                }
            }
        }
        self.expect(TokenType::RightParen, "')'");
        self.expect(TokenType::Semicolon, "';'");
        return self.fin_ext(
            NodeKind::NODE_ASM,
            start,
            NodeExt { asm_stmt: AsmData { template: template, outputs: outs, inputs: ins, clobbers: clob } },
        );
    }

    fn parse_asm_operands(self: &mut Self) NodeList {
        let mark = self.ast.mark();
        while !self.check(TokenType::Colon) && !self.check(TokenType::RightParen) && !self.at_end() {
            // The constraint is a bare string literal, NOT an expression: `"=r"(out)` would otherwise
            // parse as a call of the string.
            let c = self.parse_asm_string("an asm constraint");
            self.expect(TokenType::LeftParen, "'('");
            let e = self.parse_expression();
            self.expect(TokenType::RightParen, "')'");
            self.ast.push(c);
            self.ast.push(e);
            if !self.match(TokenType::Comma) {
                break;
            }
        }
        return self.ast.commit(mark);
    }

    fn parse_asm_clobbers(self: &mut Self) NodeList {
        let mark = self.ast.mark();
        while !self.check(TokenType::RightParen) && !self.at_end() {
            self.ast.push(self.parse_asm_string("an asm clobber"));
            if !self.match(TokenType::Comma) {
                break;
            }
        }
        return self.ast.commit(mark);
    }

    // A string literal in operand position. Parsed directly so a following '(' stays the operand's,
    // not a call's.
    fn parse_asm_string(self: &mut Self, what: str) NodeId {
        if self.check(TokenType::StringLiteral) || self.check(TokenType::MatchertextLiteral) {
            return self.literal();
        }
        let t = self.raw_peek();
        self.errors.emit_span(dc::MUST_STRING_LITERAL, t.span(), format("{} must be a string literal", what));
        self.advance();
        return NODE_NONE;
    }

    // Classify one attribute into `out`; true when it keeps an Attr record. `out.kind` names every
    // recognized attribute, record or not (`@derive`/`@reflect` take the ATTR_SEEN_* pseudo-kinds), for
    // the duplicate check in parse_attributes; it stays ATTR_SEEN_NONE otherwise.
    fn parse_attribute(self: &mut Self, syntax: AttrSyntax, out: &mut Attr) bool {
        if syntax.parts == 0 {
            return false;
        }
        let ns = syntax.namespace;
        let argc = Parser::attr_arg_count(&syntax);
        // The flag attributes: no arguments.
        let mut flag: i32 = -1;
        if syntax.parts == 1 {
            for i in 0..FLAG_ATTR_COUNT {
                let (nm, k) = NAMED_ATTRS[i];
                if self.text_is(ns, nm) {
                    flag = k as i32;
                    break;
                }
            }
        }
        if flag >= 0 {
            *out = Attr { kind: flag as u8, str_span: Span::empty() };
            if syntax.has_args {
                self.errors.emit_span(
                    dc::ATTRIBUTE_TAKES_NO_ARGUMENTS,
                    ns.span(),
                    format("attribute '@{}' takes no arguments", diag::span_str(self.source, ns.start(), ns.end())),
                );
            }
            return true;
        }
        if syntax.parts == 1 && (self.text_is(ns, "counter") || self.text_is(ns, "intrinsic")) {
            let is_ctr = self.text_is(ns, "counter");
            *out = Attr {
                kind: pick(is_ctr, AttrKind::ATTR_COUNTER, AttrKind::ATTR_INTRINSIC) as u8,
                str_span: Span::empty(),
            };
            if argc == 1 && self.attr_arg(&syntax, 0).kind() == TokenType::StringLiteral {
                let arg = self.attr_arg(&syntax, 0);
                out.str_span = Span::new(arg.start() + 1, arg.end() - 1);
            } else {
                self.errors.emit_span(
                    pick(
                        is_ctr,
                        dc::ATTRIBUTE_COUNTER_TAKES_ONE_STRING_ARGUMENT,
                        dc::ATTRIBUTE_INTRINSIC_TAKES_ONE_STRING_ARGUMENT,
                    ),
                    ns.span(),
                    String::from_str(
                        pick(
                            is_ctr,
                            "attribute '@counter' takes one string argument: the guard's spec function",
                            "attribute '@intrinsic' takes one string argument",
                        ),
                    ),
                );
            }
            return true;
        }
        if syntax.parts == 1 && ns.kind() == TokenType::Unsafe {
            // `@unsafe(safe, const, naked, link_section = "s")`: claims that the compiler cannot
            // verify, so they are spelled as unsafe. Any order; each claim once.
            let mut claims: u32 = 0;
            let mut section = Span::empty();
            let mut ok = syntax.has_args && argc != 0;
            let mut i: usize = 0;
            while ok && i < argc {
                let arg = self.attr_arg(&syntax, i);
                let bit = if arg.kind() == TokenType::Const {
                    UNSAFE_CONST
                } else if arg.kind() == TokenType::Identifier && self.text_is(arg, "safe") {
                    UNSAFE_SAFE
                } else if arg.kind() == TokenType::Identifier && self.text_is(arg, "naked") {
                    UNSAFE_NAKED
                } else if arg.kind() == TokenType::Identifier && self.text_is(arg, "link_section") {
                    UNSAFE_LINK_SECTION
                } else {
                    0u32
                };
                if bit == 0 {
                    ok = false;
                    break;
                }
                if bit == UNSAFE_LINK_SECTION {
                    // `link_section = "name"`: the string is the section, without its quotes.
                    if i + 2 >= argc || self.attr_arg(&syntax, i + 1).kind() != TokenType::Equal || self.attr_arg(
                        &syntax,
                        i + 2,
                    ).kind() != TokenType::StringLiteral {
                        ok = false;
                        break;
                    }
                    let v = self.attr_arg(&syntax, i + 2);
                    section = Span::new(v.start() + 1, v.end() - 1);
                    i = i + 2;
                }
                if (claims & bit) != 0 {
                    self.errors.emit_span(
                        dc::CLAIM_LISTED_TWICE_UNSAFE,
                        arg.span(),
                        format(
                            "claim '{}' is listed twice in '@unsafe(...)'",
                            diag::span_str(self.source, arg.start(), arg.end()),
                        ),
                    );
                }
                claims = claims | bit;
                i = i + 1;
                if i < argc {
                    if self.attr_arg(&syntax, i).kind() != TokenType::Comma || i + 1 == argc {
                        ok = false;
                        break;
                    }
                    i = i + 1;
                }
            }
            *out = Attr { kind: AttrKind::ATTR_UNSAFE as u8, arg: claims, str_span: section };
            if !ok {
                self.errors.emit_span(
                    dc::ATTRIBUTE_UNSAFE_TAKES_LIST_CLAIMS_SAFE,
                    ns.span(),
                    format(
                        "attribute '@unsafe' takes a list of the claims 'safe', 'const', 'naked' and 'link_section = \"name\"', e.g. '@unsafe(safe, const)'",
                    ),
                );
            }
            // The valid claims stay: the declaration's other checks then report no follow-on errors.
            return claims != 0;
        }
        if syntax.parts == 1 && self.text_is(ns, "bench") {
            // `arg` is 1 when the benchmark reports for itself: `@bench(log_results = false)` suppresses the
            // line the runner would otherwise print, for a benchmark whose output IS its own table.
            *out = Attr { kind: AttrKind::ATTR_BENCH as u8, str_span: Span::empty() };
            if syntax.has_args {
                let mut ok = false;
                if argc == 3 && self.attr_arg(&syntax, 0).kind() == TokenType::Identifier && self.text_is(
                    self.attr_arg(&syntax, 0),
                    "log_results",
                ) && self.attr_arg(&syntax, 1).kind() == TokenType::Equal {
                    let val = self.attr_arg(&syntax, 2).kind();
                    ok = val == TokenType::True || val == TokenType::False;
                    if val == TokenType::False {
                        out.arg = 1;
                    }
                }
                if !ok {
                    self.errors.emit_span(
                        dc::ATTRIBUTE_BENCH_ACCEPTS_ONLY_LOG_RESULTS_TRUE,
                        ns.span(),
                        format("attribute '@bench' accepts only '(log_results = true)' or '(log_results = false)'"),
                    );
                }
            }
            return true;
        }
        let test_kind = if self.text_is(ns, "test") {
            AttrKind::ATTR_TEST as i32
        } else if self.text_is(ns, "test_init") {
            AttrKind::ATTR_TEST_INIT as i32
        } else if self.text_is(ns, "test_free") {
            AttrKind::ATTR_TEST_FREE as i32
        } else {
            -1
        };
        if syntax.parts == 1 && test_kind >= 0 {
            *out = Attr { kind: test_kind as u8, str_span: Span::empty() };
            if syntax.has_args && test_kind == AttrKind::ATTR_TEST as i32 {
                self.parse_test_args(&syntax, ns, out);
            } else if syntax.has_args {
                let valid = argc == 1 && self.attr_arg(&syntax, 0).kind() == TokenType::Identifier && self.text_is(
                    self.attr_arg(&syntax, 0),
                    "global",
                );
                if valid {
                    out.arg = 1;
                } else {
                    self.errors.emit_span(
                        dc::TEST_INIT_TEST_FREE_ACCEPT_ONLY_GLOBAL,
                        ns.span(),
                        String::from_str("'@test_init' / '@test_free' accept only '(global)'"),
                    );
                }
            }
            return true;
        }
        if syntax.parts == 1 && self.text_is(ns, "derive") {
            out.kind = ATTR_SEEN_DERIVE;
            // Sugar, fully expanded at parse: each listed interface becomes an empty
            // `extend T as I {}` sibling of the next struct/union/enum, which then INHERITS the
            // interface's default bodies. No Attr record survives -- the extends are the record.
            if !syntax.has_args || Parser::attr_arg_count(&syntax) == 0 {
                self.errors.emit_span(
                    dc::ATTRIBUTE_DERIVE_REQUIRES_INTERFACE_LIST_E,
                    ns.span(),
                    format(
                        "attribute '@derive' requires an interface list, e.g. '@derive(Format)' or '@derive(Format, Hash)'",
                    ),
                );
                return false;
            }
            self.derive_start = ns.start();
            self.derive_end = self.previous_end();
            if self.expand_derive {
                // Re-parse the captured token range as types: `current` rewinds into the argument
                // slice and is restored, so `@derive(Conv<i32>)` gets a real generic type node.
                let save = self.current;
                self.current = syntax.arg_start;
                while self.current < syntax.arg_end {
                    let t = self.parse_type_path();
                    if t != NODE_NONE {
                        self.derive_ifaces.push(t);
                    }
                    if self.current < syntax.arg_end && !self.match(TokenType::Comma) {
                        let bad = self.raw_peek();
                        self.errors.emit_span(
                            dc::EXPECTED_BETWEEN_DERIVE_INTERFACE_NAMES,
                            bad.span(),
                            format("expected ',' between '@derive' interface names"),
                        );
                        break;
                    }
                }
                self.current = save;
            }
            return false;
        }
        if syntax.parts == 1 && self.text_is(ns, "reflect") {
            out.kind = ATTR_SEEN_REFLECT;
            // User metadata for the reflection descriptor: `@reflect(hidden)`,
            // `@reflect(label = "Speed", max = 100)`. Keys with no value read as `true`. Stored in
            // the metas side table; no Attr record survives.
            if !syntax.has_args || Parser::attr_arg_count(&syntax) == 0 {
                self.errors.emit_span(
                    dc::ATTRIBUTE_REFLECT_REQUIRES_ENTRIES_E_G,
                    ns.span(),
                    format(
                        "attribute '@reflect' requires entries, e.g. '@reflect(hidden)' or '@reflect(label = \"x\", max = 100)'",
                    ),
                );
                return false;
            }
            let count = Parser::attr_arg_count(&syntax);
            let mut i: usize = 0;
            while i < count {
                let k = self.attr_arg(&syntax, i);
                if k.kind() != TokenType::Identifier {
                    self.errors.emit_span(
                        dc::EXPECTED_REFLECT_KEY_NAME,
                        k.span(),
                        format("expected a '@reflect' key name"),
                    );
                    break;
                }
                let mut ma = MetaAttr { ival: 1, key: k.span(), vspan: Span::empty() };
                i = i + 1;
                if i < count && self.attr_arg(&syntax, i).kind() == TokenType::Equal {
                    i = i + 1;
                    let mut vok = i < count;
                    if vok {
                        let v = self.attr_arg(&syntax, i);
                        if v.kind() == TokenType::True {
                            ma.ival = 1;
                        } else if v.kind() == TokenType::False {
                            ma.ival = 0;
                        } else if v.kind() == TokenType::IntegerLiteral {
                            ma.vkind = 1;
                            ma.ival = self.parse_attr_int(v);
                        } else if v.kind() == TokenType::StringLiteral {
                            ma.vkind = 2;
                            ma.vspan = Span::new(v.start() + 1, v.end() - 1);
                        } else {
                            vok = false;
                        }
                    }
                    if !vok {
                        let at = if i < count {
                            self.attr_arg(&syntax, i)
                        } else {
                            syntax.name
                        };
                        self.errors.emit_span(
                            dc::REFLECT_VALUE_INTEGER_STRING_TRUE_FALSE,
                            at.span(),
                            format("a '@reflect' value is an integer, a string, 'true', or 'false'"),
                        );
                        break;
                    }
                    i = i + 1;
                }
                self.pending_metas.push(ma);
                if i < count {
                    if self.attr_arg(&syntax, i).kind() != TokenType::Comma {
                        let at = self.attr_arg(&syntax, i);
                        self.errors.emit_span(
                            dc::EXPECTED_BETWEEN_REFLECT_ENTRIES,
                            at.span(),
                            format("expected ',' between '@reflect' entries"),
                        );
                        break;
                    }
                    i = i + 1;
                }
            }
            return false;
        }
        if syntax.parts == 1 && (self.text_is(ns, "platform") || self.text_is(ns, "arch")) {
            let is_arch = self.text_is(ns, "arch");
            *out = Attr {
                kind: pick(is_arch, AttrKind::ATTR_ARCH, AttrKind::ATTR_PLATFORM) as u8,
                str_span: Span::empty(),
            };
            self.parse_axis_attr(&syntax, out, is_arch);
            return true;
        }
        if syntax.parts == 1 && self.text_is(ns, "when") {
            *out = Attr { kind: AttrKind::ATTR_WHEN as u8, str_span: Span::empty() };
            self.parse_when_attr(&syntax, out);
            return true;
        }
        if syntax.parts == 1 && self.text_is(ns, "attribute") {
            *out = Attr { kind: AttrKind::ATTR_ATTRIBUTE as u8, arg: ATTR_TGT_ALL, str_span: Span::empty() };
            self.parse_attribute_schema(&syntax, out);
            return true;
        }
        if self.text_is(ns, "fmt") {
            if syntax.parts == 2 && self.text_is(syntax.name, "skip") {
                *out = Attr { kind: AttrKind::ATTR_FMT_SKIP as u8, str_span: Span::empty() };
                if syntax.has_args {
                    self.errors.emit_span(
                        dc::ATTRIBUTE_FMT_SKIP_TAKES_NO_ARGUMENTS,
                        ns.span(),
                        format("attribute '@fmt.skip' takes no arguments"),
                    );
                }
                return true;
            }
            self.errors.emit_span(
                dc::UNKNOWN_ATTRIBUTE_FMT_NAMESPACE_SUPPORTS_ONLY,
                syntax.name.span(),
                format("unknown attribute; the 'fmt' namespace supports only '@fmt.skip'"),
            );
            return false;
        }
        if syntax.parts == 1 && (self.text_is(ns, "target_feature") || self.text_is(ns, "simd_impl") || self.text_is(
            ns,
            "layout",
        ) || self.text_is(ns, "refines")) {
            let k = if self.text_is(ns, "simd_impl") {
                AttrKind::ATTR_SIMD_IMPL
            } else if self.text_is(ns, "layout") {
                AttrKind::ATTR_LAYOUT
            } else if self.text_is(ns, "refines") {
                AttrKind::ATTR_REFINES
            } else {
                AttrKind::ATTR_TARGET_FEATURE
            };
            *out = Attr { kind: k as u8, str_span: Span::empty() };
            return self.expr_args(&syntax, out);
        }
        let mut wants_str = false;
        let mut wants_int = false;
        let kind = if syntax.parts == 1 {
            self.attr_kind_of(ns, &mut wants_str, &mut wants_int)
        } else {
            -1
        };
        if kind < 0 {
            if !self.bootstrap_tags {
                self.errors.emit_span(
                    dc::UNKNOWN_ATTRIBUTE_PASS_BOOTSTRAP_TAGS_ACCEPT,
                    ns.span(),
                    format(
                        "unknown attribute '@{}'; pass --bootstrap-tags to accept unknown attributes",
                        diag::span_str(self.source, ns.start(), syntax.name.end()),
                    ),
                );
            }
            return false;
        }
        *out = Attr { kind: kind as u8, str_span: Span::empty() };
        if kind != AttrKind::ATTR_ALIGN as i32 && attr_expr_args(kind as u8) != 0 {
            return self.expr_args(&syntax, out);
        }
        if syntax.expr != NODE_NONE {
            out.expr = true;
            out.arg = syntax.expr;
            // The text between the parentheses: the formatter replaces it whole.
            out.str_span = Span::new(self.tokens[syntax.arg_start - 1].end(), self.tokens[syntax.arg_end].start());
        } else if wants_str || wants_int {
            if !syntax.has_args {
                self.errors.emit_span(
                    dc::ATTRIBUTE_REQUIRES_ARGUMENT,
                    syntax.name.span(),
                    format(
                        "attribute '@{}' requires an argument",
                        diag::span_str(self.source, ns.start(), syntax.name.end()),
                    ),
                );
            } else if argc != 1 || wants_int && self.attr_arg(&syntax, 0).kind() != TokenType::IntegerLiteral || wants_str && self.attr_arg(
                &syntax,
                0,
            ).kind() != TokenType::StringLiteral {
                let t = if argc != 0 {
                    self.attr_arg(&syntax, 0)
                } else {
                    syntax.name
                };
                self.errors.emit_span(
                    dc::EXPECTED_INTEGER_ARGUMENT,
                    t.span(),
                    String::from_str(
                        if wants_int {
                            "expected an integer argument"
                        } else {
                            "expected a string argument"
                        },
                    ),
                );
            } else {
                let arg = self.attr_arg(&syntax, 0);
                if wants_int {
                    let ne = self.errors.errors.len();
                    out.arg = self.parse_attr_int(arg);
                    if self.errors.errors.len() == ne && !c_align_ok(out.arg) {
                        self.errors.emit_span(dc::INVALID_ALIGNMENT, arg.span(), c_align_error(out.arg));
                    }
                } else {
                    out.str_span = Span::new(arg.start() + 1, arg.end() - 1);
                }
            }
        } else if syntax.has_args {
            self.errors.emit_span(
                dc::ATTRIBUTE_TAKES_NO_ARGUMENTS,
                syntax.name.span(),
                format("attribute '@{}' takes no arguments", diag::span_str(self.source, ns.start(), syntax.name.end())),
            );
        }
        return true;
    }

    // The constant-expression arguments of attribute `out` (`attr_expr_args`): their count must match.
    // The text between the parentheses is `str_span`: the formatter replaces it whole.
    fn expr_args(self: &mut Self, syntax: &AttrSyntax, out: &mut Attr) bool {
        let want = attr_arity(attr_expr_args(out.kind));
        let e = syntax.expr;
        let n: u32 = if e == NODE_NONE {
            0
        } else if self.ast.at_const(e).kind == NodeKind::NODE_TUPLE && self.ast.at_const(e).span.start == self.tokens[syntax.arg_start - 1].start() {
            self.ast.at_const(e).as_data.array_literal.elements.len
        } else {
            1
        };
        if n != want {
            self.errors.emit_span(
                dc::ATTRIBUTE_TAKES,
                syntax.namespace.span(),
                format(
                    "attribute '@{}' takes {} {}",
                    diag::span_str(self.source, syntax.namespace.start(), syntax.name.end()),
                    want,
                    if want == 1 {
                        "argument"
                    } else {
                        "arguments"
                    },
                ),
            );
            return false;
        }
        out.expr = true;
        out.arg = e;
        out.str_span = Span::new(self.tokens[syntax.arg_start - 1].end(), self.tokens[syntax.arg_end].start());
        return true;
    }

    // Parse `@attribute` options: `targets = [Struct, Field, ...]` (or single target) and `repeatable [= bool]`.
    fn parse_attribute_schema(self: &mut Self, syntax: &AttrSyntax, out: &mut Attr) {
        if !syntax.has_args {
            return;
        }
        let count = Parser::attr_arg_count(syntax);
        let mut mask: u32 = 0;
        let mut has_targets = false;
        let mut repeatable = false;
        let mut i: usize = 0;
        while i < count {
            let k = self.attr_arg(syntax, i);
            if k.kind() != TokenType::Identifier {
                self.errors.emit_span(
                    dc::SYNTAX_ERROR,
                    k.span(),
                    format("expected '@attribute' option 'targets' or 'repeatable'"),
                );
                return;
            }
            if self.text_is(k, "repeatable") {
                i += 1;
                if i < count && self.attr_arg(syntax, i).kind() == TokenType::Equal {
                    i += 1;
                    if i >= count {
                        self.errors.emit_span(
                            dc::SYNTAX_ERROR,
                            k.span(),
                            format("expected 'true' or 'false' after 'repeatable ='"),
                        );
                        return;
                    }
                    let v = self.attr_arg(syntax, i);
                    if v.kind() == TokenType::True {
                        repeatable = true;
                    } else if v.kind() == TokenType::False {
                        repeatable = false;
                    } else {
                        self.errors.emit_span(
                            dc::SYNTAX_ERROR,
                            v.span(),
                            format("'repeatable' expects 'true' or 'false'"),
                        );
                        return;
                    }
                    i += 1;
                } else {
                    repeatable = true;
                }
            } else if self.text_is(k, "targets") {
                has_targets = true;
                i += 1;
                if i >= count || self.attr_arg(syntax, i).kind() != TokenType::Equal {
                    self.errors.emit_span(dc::SYNTAX_ERROR, k.span(), format("expected '=' after 'targets'"));
                    return;
                }
                i += 1;
                if i >= count {
                    self.errors.emit_span(
                        dc::SYNTAX_ERROR,
                        k.span(),
                        format("expected target list '[...]' after 'targets ='"),
                    );
                    return;
                }
                if self.attr_arg(syntax, i).kind() == TokenType::LeftBracket {
                    i += 1;
                    let mut n_t: u32 = 0;
                    while i < count && self.attr_arg(syntax, i).kind() != TokenType::RightBracket {
                        let t = self.attr_arg(syntax, i);
                        let bit = self.attr_target_bit(t);
                        if bit == 0 {
                            self.errors.emit_span(
                                dc::SYNTAX_ERROR,
                                t.span(),
                                format(
                                    "unknown '@attribute' target '{}'; expected Struct, Enum, Union, Field, Variant, Fn, Method, Extend, Interface, Const, Static, or All",
                                    diag::span_str(self.source, t.start(), t.end()),
                                ),
                            );
                            return;
                        }
                        mask |= bit;
                        n_t += 1;
                        i += 1;
                        if i < count && self.attr_arg(syntax, i).kind() == TokenType::Comma {
                            i += 1;
                        } else if i < count && self.attr_arg(syntax, i).kind() != TokenType::RightBracket {
                            self.errors.emit_span(
                                dc::SYNTAX_ERROR,
                                self.attr_arg(syntax, i).span(),
                                format("expected ',' or ']' in '@attribute(targets = [...])'"),
                            );
                            return;
                        }
                    }
                    if i >= count || self.attr_arg(syntax, i).kind() != TokenType::RightBracket {
                        self.errors.emit_span(
                            dc::SYNTAX_ERROR,
                            k.span(),
                            format("expected ']' to close '@attribute' target list"),
                        );
                        return;
                    }
                    if n_t == 0 {
                        self.errors.emit_span(
                            dc::SYNTAX_ERROR,
                            k.span(),
                            format("'targets' requires at least one target"),
                        );
                        return;
                    }
                    i += 1;
                } else {
                    let t = self.attr_arg(syntax, i);
                    let bit = self.attr_target_bit(t);
                    if bit == 0 {
                        self.errors.emit_span(
                            dc::SYNTAX_ERROR,
                            t.span(),
                            format(
                                "unknown '@attribute' target '{}'; expected Struct, Enum, Union, Field, Variant, Fn, Method, Extend, Interface, Const, Static, or All",
                                diag::span_str(self.source, t.start(), t.end()),
                            ),
                        );
                        return;
                    }
                    mask |= bit;
                    i += 1;
                }
            } else {
                self.errors.emit_span(
                    dc::SYNTAX_ERROR,
                    k.span(),
                    format(
                        "unknown '@attribute' option '{}'; expected 'targets' or 'repeatable'",
                        diag::span_str(self.source, k.start(), k.end()),
                    ),
                );
                return;
            }
            if i < count {
                if self.attr_arg(syntax, i).kind() != TokenType::Comma {
                    self.errors.emit_span(
                        dc::SYNTAX_ERROR,
                        self.attr_arg(syntax, i).span(),
                        format("expected ',' between '@attribute' options"),
                    );
                    return;
                }
                i += 1;
            }
        }
        if !has_targets {
            mask = ATTR_TGT_ALL;
        }
        if repeatable {
            mask |= ATTR_FLAG_REPEATABLE;
        }
        out.arg = mask;
    }

    const fn attr_target_bit(self: &Self, t: Token) u32 {
        if t.kind() != TokenType::Identifier {
            return 0;
        }
        if self.text_is(t, "Struct") {
            return ATTR_TGT_STRUCT;
        }
        if self.text_is(t, "Enum") {
            return ATTR_TGT_ENUM;
        }
        if self.text_is(t, "Union") {
            return ATTR_TGT_UNION;
        }
        if self.text_is(t, "Field") {
            return ATTR_TGT_FIELD;
        }
        if self.text_is(t, "Variant") {
            return ATTR_TGT_VARIANT;
        }
        if self.text_is(t, "Fn") {
            return ATTR_TGT_FN;
        }
        if self.text_is(t, "Method") {
            return ATTR_TGT_METHOD;
        }
        if self.text_is(t, "Extend") {
            return ATTR_TGT_EXTEND;
        }
        if self.text_is(t, "Interface") {
            return ATTR_TGT_INTERFACE;
        }
        if self.text_is(t, "Const") {
            return ATTR_TGT_CONST;
        }
        if self.text_is(t, "Static") {
            return ATTR_TGT_STATIC;
        }
        if self.text_is(t, "All") {
            return ATTR_TGT_ALL;
        }
        return 0;
    }

    // Whether the current `@` begins a typed custom attribute (`@Validate(...)` or `@pkg::Attr(...)`):
    // any `::`-qualified path or any PascalCase identifier not followed by `.`.
    const fn is_custom_attr_start(self: &Self) bool {
        if self.current + 1 >= self.tokens.len() {
            return false;
        }
        let t1 = self.tokens[self.current + 1];
        if t1.kind() != TokenType::Identifier {
            return false;
        }
        if self.current + 2 < self.tokens.len() {
            let k2 = self.tokens[self.current + 2].kind();
            if k2 == TokenType::PathSeparator {
                return true;
            }
            if k2 == TokenType::Dot {
                return false;
            }
        }
        if t1.start() >= t1.end() {
            return false;
        }
        let b0 = self.source.byte_at(t1.start() as usize);
        return b0 >= b'A' && b0 <= b'Z';
    }

    // Parse `@Path`, `@Path(...)`, `@Path::<T>(...)`, or `@mod::Path<T>(...)` into a module-arena
    // `NODE_STRUCT_INITIALIZER` and queue it on `pending_custom_attrs`.
    fn parse_custom_attribute(self: &mut Self) {
        let outer_sink = self.ast.sink_body;
        self.ast.sink_body = false;
        let at_tok = self.advance(); // '@'
        let start = at_tok.start();
        let path_start = self.raw_peek().start();
        let mark = self.ast.mark();
        self.ast.push(self.identifier());
        while self.check(TokenType::PathSeparator) {
            if self.current + 1 < self.tokens.len() && self.tokens[self.current + 1].kind() == TokenType::LessThan {
                self.advance(); // consume '::' before '<' for turbofish `@Input::<Post>`
                break;
            }
            self.advance();
            self.ast.push(self.identifier());
        }
        let tp = self.type_path_tail(mark, path_start);
        let path_end = self.previous_end();
        let mut arg_span = Span::empty();
        let fmark = self.ast.mark();
        if self.match(TokenType::LeftParen) {
            let a_start = self.tokens[self.current - 1].end();
            while !self.check(TokenType::RightParen) && !self.at_end() {
                let fstart = self.raw_peek().start();
                let fname = self.identifier();
                let val = if self.match(TokenType::Equal) {
                    self.parse_expression()
                } else {
                    let fsp = self.node_span(fname);
                    self.mk(NodeKind::NODE_LITERAL, fsp, NodeAs { literal: LiteralData { token_type: True, raw: fsp } })
                };
                let fi = self.mk(
                    NodeKind::NODE_FIELD_INITIALIZER,
                    Span::new(fstart, self.node_span(val).end),
                    NodeAs { field_initializer: FieldInitializerData { name: fname, value: val } },
                );
                self.ast.push(fi);
                if !self.match(TokenType::Comma) {
                    break;
                }
            }
            let a_end = self.raw_peek().start();
            arg_span = Span::new(a_start, a_end);
            self.expect(TokenType::RightParen, "')'");
        }
        let fields = self.ast.commit(fmark);
        let end = self.previous_end();
        let expr = self.mk(
            NodeKind::NODE_STRUCT_INITIALIZER,
            Span::new(start, end),
            NodeAs { struct_initializer: StructInitializerData { ty: tp, fields: fields, base: NODE_NONE } },
        );
        self.ast.sink_body = outer_sink;
        self.pending_custom_attrs.push(
            CustomAttr {
                owner: NODE_NONE,
                expr: expr,
                span: Span::new(start, end),
                path_span: Span::new(path_start, path_end),
                arg_span: arg_span,
                owner_kind: 0,
            },
        );
    }

    // `expected` only sizes the first allocation; every parsed attribute is kept.
    pub(package) fn parse_attributes(self: &mut Self, expected: usize) Vector<Attr> {
        // A stray pending `@reflect` or custom attribute (its position never reached add_attrs_to)
        // is an error, not a silent transfer to whatever declaration comes next.
        if self.pending_metas.len() > 0 {
            self.flush_metas_to(NODE_NONE);
        }
        if self.pending_custom_attrs.len() > 0 {
            self.flush_custom_attrs_to(NODE_NONE);
        }
        self.intrinsic_next = false;
        let mut attrs = Vector::<Attr>::new();
        if !self.check(TokenType::At) {
            return attrs;
        }
        attrs.reserve(expected);
        // One declaration's attributes arrive together here, so a kind bitmask catches every repeat.
        let mut seen: u64 = 0;
        // Unknown attributes (accepted under --bootstrap-tags) have no kind: their names, compared as text.
        let mut unknown = Vector::<Span>::new();
        while self.check(TokenType::At) {
            if self.is_custom_attr_start() {
                self.parse_custom_attribute();
                continue;
            }
            let at = self.raw_peek().start();
            let syntax = self.parse_attribute_syntax();
            let mut attr = Attr { kind: ATTR_SEEN_NONE, str_span: Span::empty() };
            let keep = self.parse_attribute(syntax, &mut attr);
            if attr.kind != ATTR_SEEN_NONE {
                let bit = 1u64 << attr.kind as u64;
                if (seen & bit) != 0 {
                    self.errors.emit(
                        dc::DUPLICATE_ATTRIBUTE,
                        at,
                        syntax.name.end() - at,
                        format(
                            "duplicate attribute '@{}'",
                            diag::span_str(self.source, syntax.namespace.start(), syntax.name.end()),
                        ),
                    );
                    if attr.kind == AttrKind::ATTR_UNSAFE as u8 {
                        self.errors.note(format("list every claim in one '@unsafe(...)', e.g. '@unsafe(safe, const)'"));
                        // Merged into the first, so no claim goes missing from the later checks.
                        for k in 0..attrs.len() {
                            if attrs[k].kind == attr.kind {
                                attrs.index_mut(k).arg = attrs[k].arg | attr.arg;
                                if (attr.arg & UNSAFE_LINK_SECTION) != 0 {
                                    attrs.index_mut(k).str_span = attr.str_span;
                                }
                            }
                        }
                    }
                    continue;
                }
                seen = seen | bit;
            } else if self.bootstrap_tags && syntax.name.end() > syntax.namespace.start() {
                let name = Span::new(syntax.namespace.start(), syntax.name.end());
                let text = diag::span_str(self.source, name.start, name.end);
                let mut dup = false;
                for k in 0..unknown.len() {
                    if diag::span_str(self.source, unknown[k].start, unknown[k].end) == text {
                        dup = true;
                    }
                }
                if dup {
                    self.errors.emit(
                        dc::DUPLICATE_ATTRIBUTE,
                        at,
                        syntax.name.end() - at,
                        format("duplicate attribute '@{}'", text),
                    );
                    continue;
                }
                unknown.push(name);
            }
            if keep {
                self.intrinsic_next = self.intrinsic_next || attr.kind == AttrKind::ATTR_INTRINSIC as u8;
                attrs.push(attr);
            }
        }
        return attrs;
    }

    pub(package) fn add_attrs_to(self: &mut Self, attrs: &mut Vector<Attr>, owner: NodeId) {
        let has_owner = owner != NODE_NONE;
        let okind = if has_owner {
            self.ast.at_const(owner).kind
        } else {
            NodeKind::NODE_NONE_KIND
        };
        let fnk = okind == NodeKind::NODE_FUNCTION;
        let in_extern = fnk && self.ast.ext(owner).function.is_extern();
        let has_body = fnk && self.ast.ext(owner).function.body != NODE_NONE;
        let is_stat = okind == NodeKind::NODE_CONST && self.ast.at_const(owner).as_const_def().is_static_mut;
        let is_nonext_stat = is_stat && !self.ast.at_const(owner).as_const_def().is_extern;
        let is_opaque = self.in_extern && okind == NodeKind::NODE_TYPE_ALIAS && self.ast.at_const(owner).as_data.type_alias.ty == NODE_NONE;
        let err_sp = if has_owner {
            self.node_span(owner)
        } else {
            self.raw_peek().span()
        };
        for i in 0..attrs.len() {
            let mut attr = attrs[i];
            if attr.kind == AttrKind::ATTR_UNSAFE as u8 {
                let def = fnk && !in_extern && has_body;
                let why = if (attr.arg & (UNSAFE_SAFE | UNSAFE_CONST)) != 0 && !in_extern {
                    "'@unsafe(safe)' and '@unsafe(const)' may only be applied to a function in an 'extern \"C\"' block"
                } else if (attr.arg & UNSAFE_NAKED) != 0 && !def {
                    "'@unsafe(naked)' may only be applied to a function with a body outside an 'extern \"C\"' block"
                } else if (attr.arg & UNSAFE_LINK_SECTION) != 0 && !def && !is_nonext_stat {
                    "'@unsafe(link_section = ...)' may only be applied to a function with a body outside an 'extern \"C\"' block, or to a 'static mut' outside one"
                } else {
                    ""
                };
                if why.len() != 0 {
                    self.errors.emit_span(dc::MISPLACED_UNSAFE_ATTRIBUTE, err_sp, String::from_str(why));
                    continue;
                }
            }
            if attr.kind == AttrKind::ATTR_NO_CONST as u8 && fnk && self.ast.ext(owner).function.is_const() {
                self.errors.emit_span(
                    dc::NO_CONST_FUNCTION_CANNOT_CONST_FN,
                    err_sp,
                    String::from_str("a '@no_const' function cannot be a 'const fn'"),
                );
            }
            if attr.kind == AttrKind::ATTR_C_VALUE as u8 {
                self.ast.has_c_value = true;
            }
            let place = switch attr.kind as AttrKind {
                AttrKind::ATTR_TARGET_FEATURE | AttrKind::ATTR_SIMD_IMPL | AttrKind::ATTR_TRUSTED | AttrKind::ATTR_CALLER_LOCATION => pick(
                    fnk,
                    "",
                    "may only be applied to a function",
                ),
                AttrKind::ATTR_TAIL_RECURSE | AttrKind::ATTR_TAIL_CALL | AttrKind::ATTR_ASSOCIATIVE_MATH | AttrKind::ATTR_PROVE_EXHAUSTIVE => pick(
                    has_body,
                    "",
                    "may only be applied to a function with a body",
                ),
                AttrKind::ATTR_OPAQUE => pick(
                    has_body && self.ast.ext(owner).function.is_spec(),
                    "",
                    "may only be applied to a spec function with a body",
                ),
                AttrKind::ATTR_CONSTANT_TIME | AttrKind::ATTR_REFINES => pick(
                    has_body && !self.ast.ext(owner).function.is_ghost(),
                    "",
                    "may only be applied to a function with a body, not a spec function or a lemma",
                ),
                AttrKind::ATTR_THREAD_LOCAL => pick(is_stat, "", "may only be applied to a 'static mut'"),
                AttrKind::ATTR_ORDERED => pick(
                    okind == NodeKind::NODE_STRUCT || okind == NodeKind::NODE_FIELD,
                    "",
                    "may only be applied to a struct or a field",
                ),
                AttrKind::ATTR_OWNED | AttrKind::ATTR_COUNTER | AttrKind::ATTR_COUNTER_LOCK => pick(
                    okind == NodeKind::NODE_FIELD,
                    "",
                    "may only be applied to a field",
                ),
                AttrKind::ATTR_LAYOUT | AttrKind::ATTR_C_VALUE => pick(
                    is_opaque,
                    "",
                    "may only be applied to an opaque type ('type T;') in an 'extern \"C\"' block",
                ),
                AttrKind::ATTR_C_READS | AttrKind::ATTR_C_WRITES | AttrKind::ATTR_C_LANE_ACCESS => pick(
                    fnk && (in_extern || self.ast.ext(owner).function.is_intrinsic()),
                    "",
                    "may only be applied to a function in an 'extern \"C\"' block or an '@intrinsic' function",
                ),
                AttrKind::ATTR_ALIGN => pick(
                    okind == NodeKind::NODE_STRUCT || is_nonext_stat,
                    "",
                    "may only be applied to a struct, a union, or a 'static mut' outside an 'extern \"C\"' block",
                ),
                AttrKind::ATTR_PACKED => pick(
                    okind == NodeKind::NODE_STRUCT,
                    "",
                    "may only be applied to a struct or a union",
                ),
                _ => "",
            };
            if place.len() != 0 {
                let mut c = String::new();
                known_attr_name(attr.kind, &mut c);
                self.errors.emit_span(dc::MISPLACED_ATTRIBUTE, err_sp, format("'@{}' {}", c.as_str(), place));
                continue;
            }
            if fnk && (attr.kind == AttrKind::ATTR_TARGET_FEATURE as u8 || attr.kind == AttrKind::ATTR_SIMD_IMPL as u8) {
                self.ast.ext_mut(owner).function.set(FN_FEATURES, true);
            }
            if attr.kind == AttrKind::ATTR_INTRINSIC as u8 && (!fnk || !self.ast.ext(owner).function.is_intrinsic()) {
                self.errors.emit_span(
                    dc::INTRINSIC_MAY_ONLY_APPLIED_FUNCTION_OUTSIDE,
                    err_sp,
                    String::from_str(
                        "'@intrinsic' may only be applied to a function outside an extern block or interface",
                    ),
                );
                continue;
            }
            if attr.kind == AttrKind::ATTR_ATTRIBUTE as u8 {
                let is_plain_struct = has_owner && !self.in_extern && okind == NodeKind::NODE_STRUCT && !self.ast.ext_agg(
                    owner,
                ).is_union;
                if !is_plain_struct {
                    self.errors.emit_span(
                        dc::MISPLACED_ATTRIBUTE,
                        err_sp,
                        format("'@attribute' may only be applied to a non-union, non-extern struct declaration"),
                    );
                    continue;
                }
                let nsp = self.ast.at_const(self.ast.ext(owner).aggregate.name).as_data.name.text;
                if nsp.start >= nsp.end || self.source.byte_at(nsp.start as usize) < b'A' || self.source.byte_at(
                    nsp.start as usize,
                ) > b'Z' {
                    self.errors.emit_span(
                        dc::SYNTAX_ERROR,
                        nsp,
                        format("an '@attribute' struct name must start with an uppercase letter"),
                    );
                    continue;
                }
            }
            attr.owner = owner;
            self.ast.add_attr(attr);
        }
        if fnk {
            self.check_feature_gate(owner, ~0u32);
        } else if okind == NodeKind::NODE_EXTEND {
            if let Some(g) = self.ast.attr_ref(owner, AttrKind::ATTR_ARCH) {
                let mask = g.arg;
                let its = self.ast.ext(owner).extend_def.items;
                for i in 0..its.len {
                    let f = self.ast.list(its)[i as usize];
                    if self.ast.at_const(f).kind == NodeKind::NODE_FUNCTION {
                        self.check_feature_gate(f, mask);
                    }
                }
            }
        }
        self.flush_metas_to(owner);
        self.flush_custom_attrs_to(owner);
    }

    // The features a function's `@target_feature` or `@simd_impl` list names as `cpu::Feature`
    // variants, against its `@arch` gate and its extend's (`ext`, all ones for none): checked at
    // the parse, so a gated item the build removes reports as one it keeps does. A function without
    // a gate, or a list that is not variant paths, the type checker checks.
    fn check_feature_gate(self: &mut Self, f: NodeId, ext: u32) {
        let g = self.ast.attr_ref(f, AttrKind::ATTR_ARCH);
        if g.is_none() && ext == ~0u32 {
            return;
        }
        let mut mask = ext;
        if let Some(ga) = g {
            mask &= ga.arg;
        }
        let ks: [AttrKind; 2] = [AttrKind::ATTR_TARGET_FEATURE, AttrKind::ATTR_SIMD_IMPL];
        for k in ks {
            let at = self.ast.attr_ref(f, k);
            if at.is_none() || at.unwrap().arg == NODE_NONE {
                continue;
            }
            let mut list = at.unwrap().arg;
            if k == AttrKind::ATTR_SIMD_IMPL {
                let es = self.ast.at_const(list).as_data.array_literal.elements;
                list = if self.ast.at_const(list).kind == NodeKind::NODE_TUPLE && es.len == 2 {
                    self.ast.list(es)[1]
                } else {
                    NODE_NONE
                };
            }
            if list == NODE_NONE || self.ast.at_const(list).kind != NodeKind::NODE_ARRAY_LITERAL {
                continue;
            }
            let es = self.ast.at_const(list).as_data.array_literal.elements;
            for i in 0..es.len {
                let e = *self.ast.at_const(self.ast.list(es)[i as usize]);
                if e.kind != NodeKind::NODE_MEMBER || !e.as_member().path {
                    continue;
                }
                let nsp = self.ast.at_const(e.as_data.member.member).span;
                let r = cf::find_variant(diag::span_str(self.source, nsp.start, nsp.end));
                if r >= 0 && (mask >> cf::row(r as usize).arch as u32 & 1) == 0 {
                    let an = tgt::axis_names(true)[cf::row(r as usize).arch as usize];
                    self.errors.emit_span(
                        dc::FEATURE_BELONGS_FUNCTION_NEEDS_ARCH,
                        e.span,
                        format(
                            "feature '{}' belongs to {}: the function needs '@arch({})'",
                            cf::row(r as usize).name,
                            an,
                            an,
                        ),
                    );
                }
            }
        }
    }

    // Attach pending `@reflect` entries to their declaration -- or reject the position.
    fn flush_metas_to(self: &mut Self, owner: NodeId) {
        if self.pending_metas.len() == 0 {
            return;
        }
        let mut ok = owner != NODE_NONE;
        if ok {
            let k = self.ast.at_const(owner).kind;
            ok = k == NodeKind::NODE_STRUCT || k == NodeKind::NODE_ENUM || k == NodeKind::NODE_FIELD || k == NodeKind::NODE_VARIANT || k == NodeKind::NODE_FUNCTION;
        }
        for i in 0..self.pending_metas.len() {
            let mut ma = *self.pending_metas.at(i);
            if !ok {
                self.errors.emit_span(
                    dc::REFLECT_APPLIES_STRUCT_ENUM_FIELD_VARIANT,
                    ma.key,
                    format("'@reflect' applies to a struct, enum, field, variant, or function declaration"),
                );
                break;
            }
            ma.owner = owner;
            self.ast.add_meta(ma);
        }
        self.pending_metas.clear();
    }

    // Attach pending typed custom attributes to their declaration -- or reject unsupported positions.
    fn flush_custom_attrs_to(self: &mut Self, owner: NodeId) {
        if self.pending_custom_attrs.len() == 0 {
            return;
        }
        let mut ok = false;
        let mut okind: u8 = 0;
        if owner != NODE_NONE && !self.in_extern {
            let k = self.ast.at_const(owner).kind;
            if k == NodeKind::NODE_STRUCT {
                ok = true;
                okind = pick(self.ast.ext_agg(owner).is_union, ATTR_OK_UNION, ATTR_OK_STRUCT);
            } else if k == NodeKind::NODE_ENUM {
                ok = true;
                okind = ATTR_OK_ENUM;
            } else if k == NodeKind::NODE_FIELD {
                ok = true;
                okind = ATTR_OK_FIELD;
            } else if k == NodeKind::NODE_VARIANT {
                ok = true;
                okind = ATTR_OK_VARIANT;
            } else if k == NodeKind::NODE_FUNCTION {
                ok = true;
                okind = pick(self.in_extend, ATTR_OK_METHOD, ATTR_OK_FN);
            } else if k == NodeKind::NODE_EXTEND {
                ok = true;
                okind = ATTR_OK_EXTEND;
            } else if k == NodeKind::NODE_INTERFACE {
                ok = true;
                okind = ATTR_OK_INTERFACE;
            } else if k == NodeKind::NODE_CONST {
                ok = true;
                okind = pick(self.ast.at_const(owner).as_const_def().is_static_mut, ATTR_OK_STATIC, ATTR_OK_CONST);
            }
        }
        for i in 0..self.pending_custom_attrs.len() {
            let mut ca = *self.pending_custom_attrs.at(i);
            if !ok {
                self.errors.emit_span(
                    dc::MISPLACED_ATTRIBUTE,
                    ca.span,
                    format("custom attributes cannot be applied to this declaration"),
                );
                break;
            }
            ca.owner = owner;
            ca.owner_kind = okind;
            self.ast.add_custom_attr(ca);
        }
        self.pending_custom_attrs.clear();
    }

    // The generated benchmark runner calls a `@bench` function by its module path, which a method has not.
    fn reject_method_bench(self: &mut Self, attrs: &Vector<Attr>, f: NodeId) {
        for i in 0..attrs.len() {
            if attrs.at(i).kind == AttrKind::ATTR_BENCH as u8 {
                self.errors.emit_span(
                    dc::BENCH_MAY_ONLY_APPLIED_TOP_LEVEL,
                    self.ast.at_const(f).span,
                    format("'@bench' may only be applied to a top-level function"),
                );
            }
        }
    }

    pub(package) fn validate_item_attrs(self: &mut Self, attrs: &mut Vector<Attr>, owner: NodeId) {
        for i in 0..attrs.len() {
            let attr = attrs.at(i);
            let mut sp = Span::empty();
            let mut valid_test = false;
            let mut generic_aggregate = false;
            if owner != NODE_NONE {
                let d = self.ast.at_const(owner);
                sp = d.span;
                valid_test = d.kind == NodeKind::NODE_FUNCTION && self.ast.ext(owner).function.generics.len == 0;
                generic_aggregate = (d.kind == NodeKind::NODE_STRUCT || d.kind == NodeKind::NODE_ENUM) && self.ast.ext(
                    owner,
                ).aggregate.generics.len != 0;
            }
            if attr.kind == AttrKind::ATTR_BENCH as u8 && !valid_test {
                self.errors.emit_span(
                    dc::BENCH_MAY_ONLY_APPLIED_NON_GENERIC,
                    sp,
                    format("'@bench' may only be applied to a non-generic function"),
                );
            } else if attr.kind == AttrKind::ATTR_BENCH as u8 && self.ast.ext(owner).function.is_unsafe() {
                // The generated runner names it as a value, which an `unsafe fn` cannot be without `unsafe`.
                self.errors.emit_span(
                    dc::BENCH_MAY_NOT_APPLIED_UNSAFE_FN,
                    sp,
                    format("'@bench' may not be applied to an 'unsafe fn'"),
                );
            }
            if (attr.kind == AttrKind::ATTR_TEST as u8 || attr.kind == AttrKind::ATTR_TEST_INIT as u8 || attr.kind == AttrKind::ATTR_TEST_FREE as u8) && !valid_test {
                self.errors.emit_span(
                    dc::TEST_TEST_INIT_TEST_FREE_MAY_ONLY_APPLIED,
                    sp,
                    format("'@test' / '@test_init' / '@test_free' may only be applied to a non-generic function"),
                );
            }
            if attr.kind == AttrKind::ATTR_C_LINK as u8 && (owner == NODE_NONE || self.ast.at_const(owner).kind != NodeKind::NODE_EXTERN_BLOCK) {
                self.errors.emit_span(
                    dc::LINK_MAY_ONLY_APPLIED_EXTERN_C,
                    sp,
                    format("'@link' may only be applied to an 'extern \"C\"' block"),
                );
            }
            if attr.kind == AttrKind::ATTR_NO_CONST as u8 && (owner == NODE_NONE || self.ast.at_const(owner).kind != NodeKind::NODE_STRUCT && self.ast.at_const(
                owner,
            ).kind != NodeKind::NODE_ENUM && self.ast.at_const(owner).kind != NodeKind::NODE_FUNCTION) {
                self.errors.emit_span(
                    dc::NO_CONST_MAY_ONLY_APPLIED_STRUCT_UNION,
                    sp,
                    format("'@no_const' may only be applied to a struct, union, enum, or function declaration"),
                );
            }
            if attr.kind == AttrKind::ATTR_EMIT_MACRO as u8 && !generic_aggregate {
                self.errors.emit_span(
                    dc::EMIT_MACRO_MAY_ONLY_APPLIED_GENERIC_STRUCT,
                    sp,
                    format("'@emit_macro' may only be applied to a generic struct or enum"),
                );
                self.errors.note(
                    format("write it before a declaration like 'struct Box<T> {{ ... }}' or 'enum Option<T> {{ ... }}'"),
                );
            }
        }
    }

    pub(package) fn parse_import(self: &mut Self) NodeId {
        let start = self.raw_peek().start();
        self.advance();
        let mark = self.ast.mark();
        let first = self.identifier();
        self.ast.push(first);
        while self.match(TokenType::PathSeparator) {
            self.ast.push(self.identifier());
        }
        let path = self.ast.commit(mark);
        let mut alias = NODE_NONE;
        let mut glob = false;
        if self.match(TokenType::As) {
            if self.match(TokenType::Star) {
                glob = true;
            } else {
                alias = self.identifier();
            }
        }
        self.expect(TokenType::Semicolon, "';'");
        return self.fin(
            NodeKind::NODE_IMPORT,
            start,
            NodeAs { import_decl: ImportData { path: path, alias: alias, glob: glob } },
        );
    }

    pub(package) const fn is_literal_token(kind: TokenType) bool {
        return kind == TokenType::IntegerLiteral || kind == TokenType::FloatLiteral || kind == TokenType::CharacterLiteral || kind == TokenType::ByteCharacterLiteral || kind == TokenType::StringLiteral || kind == TokenType::MatchertextLiteral || kind == TokenType::ByteStringLiteral || kind == TokenType::True || kind == TokenType::False || kind == TokenType::Null;
    }

    pub(package) const fn unary_operator(kind: TokenType) bool {
        return kind == TokenType::Bang || kind == TokenType::Tilde || kind == TokenType::Minus || kind == TokenType::Star || kind == TokenType::Ampersand || kind == TokenType::Move || kind == TokenType::Unsafe;
    }

    pub(package) const fn precedence(kind: TokenType) i32 {
        return switch kind {
            Star | Slash | Percent => 12,
            Plus | Minus => 11,
            LeftShift | RightShift => 10,
            LessThan | LessThanEqual | GreaterThan | GreaterThanEqual => 9,
            EqualEqual | BangEqual => 8,
            Ampersand => 7,
            Caret => 6,
            Pipe => 5,
            AmpersandAmpersand => 4,
            PipePipe => 3,
            PipeGreater => 2,
            Implies => 1,
            _ => 0,
        };
    }

    pub(package) const fn assignment_operator(kind: TokenType) bool {
        return kind == TokenType::Equal || kind == TokenType::PlusEqual || kind == TokenType::MinusEqual || kind == TokenType::StarEqual || kind == TokenType::SlashEqual || kind == TokenType::PercentEqual || kind == TokenType::AmpersandEqual || kind == TokenType::PipeEqual || kind == TokenType::CaretEqual || kind == TokenType::LeftShiftEqual || kind == TokenType::RightShiftEqual;
    }

    pub(package) fn build_ast(self: &mut Self) {
        self.defer_on = true;
        self.build_items();
        if self.defers.len() != 0 && (self.errors.has_errors() || self.errors.has_warnings() || self.errors.fixes.len() != 0) {
            // A diagnostic: the module parses again in source order, so the diagnostics keep their order
            // and their recovery.
            self.current = 0;
            self.depth = 0;
            self.ast = Ast::new(self.tokens.len());
            self.errors = diag::Errors::new();
            self.parens.clear();
            self.nrets.clear();
            self.olds.clear();
            self.bind_buf.clear();
            self.derive_ifaces.clear();
            self.pending_metas.clear();
            self.pending_custom_attrs.clear();
            self.in_extend = false;
            self.pin_scope = false;
            self.in_extern = false;
            self.spec = 0;
            self.intrinsic_next = false;
            self.lemma_next = false;
            self.ghost_next = false;
            self.defers.clear();
            self.dcons.clear();
            self.defer_on = false;
            self.build_items();
        }
    }

    // The token past the `}` that closes the block whose `{` is the current token, 0 when the module ends
    // first (the block parses in place).
    const fn block_end(self: &Self) usize {
        let mut depth = 0u32;
        for i in self.current..self.tokens.len() {
            let k = self.tokens[i].kind();
            if k == TokenType::LeftBrace {
                depth += 1;
            } else if k == TokenType::RightBrace {
                depth -= 1;
                if depth == 0 {
                    return i + 1;
                }
            } else if k == TokenType::Eof {
                return 0;
            }
        }
        return 0;
    }

    // The bodies `parse_function` skipped, in source order, into the module arena past the root
    // (`Ast.decl_end`), with their named returns and their `old` clauses. A body's block is the last
    // node of its run (its named returns' bindings parse first): `ItemSched.pin_hi` finds the owner.
    fn parse_deferred(self: &mut Self) {
        self.ast.decl_end = self.ast.nodes.len() as u32;
        self.defer_on = false;
        let at = self.current;
        let outer_pin = self.pin_scope;
        let mut contracts = Vector::<Contract>::new();
        let mut lets = Vector::<NodeId>::new();
        for k in 0..self.defers.len() {
            let d = self.defers[k];
            self.current = d.tok as usize;
            self.pin_scope = d.pin;
            let named = self.ast.ext(d.func).function.named_returns;
            for i in 0..named.len {
                self.nrets.push(self.ast.list(named)[i as usize]);
            }
            lets.clear();
            self.named_lets(&mut lets);
            let omark = self.olds.len();
            let body = self.parse_block();
            if lets.len() != 0 {
                self.prepend_stmts(body, &lets);
            }
            self.nrets.clear();
            contracts.clear();
            for i in d.clo..d.chi {
                contracts.push(self.dcons[i as usize]);
            }
            for i in omark..self.olds.len() {
                let o = self.olds[i];
                contracts.push(
                    Contract { owner: NODE_NONE, binder: NODE_NONE, expr: o, kind: CT_OLD, at: self.node_span(o).start },
                );
            }
            self.olds.truncate(omark);
            self.ast.set_contracts(d.func, &contracts);
            self.ast.ext_mut(d.func).function.body = body;
        }
        self.pin_scope = outer_pin;
        self.current = at;
    }

    fn build_items(self: &mut Self) {
        let mark = self.ast.mark();
        while !self.at_end() {
            let before = self.current;
            let item = self.parse_item();
            if item != NODE_NONE {
                self.ast.push(item);
            }
            // progress guarantee: a failed item that consumed nothing must not loop forever
            if self.current == before && !self.at_end() {
                self.advance();
            }
        }
        let items = self.ast.commit(mark);
        self.ast.root = self.mk(
            NodeKind::NODE_PROGRAM,
            Span::new(0, self.source.len() as u32),
            NodeAs { program: ProgramData { items: items } },
        );
        self.parse_deferred();
        self.errors.finalize(self.source, self.file);
    }

    pub(package) const fn has_errors(self: &Self) bool {
        return self.errors.has_errors();
    }
    pub(package) fn log_errors(self: &Self) {
        self.errors.log();
    }
}

/// Every attribute spelling this parser classifies, exactly as written after `@` (namespace-qualified
/// where required). The inventory mirrors `attr_kind_of` and `parse_attribute` above -- update all
/// three together when an attribute is added; LSP completion serves this list, and LSP hover
/// documents each entry (`ATTR_DOCS` in src/lsp/features.spc).
pub(package) fn known_attributes(out: &mut Vector<String>) {
    let names: []str = ATTR_NAMES;
    for i in 0..names.len() {
        out.push(String::from_str(names[i]));
    }
    let t: [](str<'static>, AttrKind) = C_ATTRS;
    for i in 0..t.len() {
        out.push(String::from_str(t[i].0));
    }
}

// The spelling of attribute `kind` after '@', for the expression-argument and placement kinds.
fn known_attr_name(kind: u8, out: &mut String) {
    let n: [](str<'static>, AttrKind) = NAMED_ATTRS;
    let c: [](str<'static>, AttrKind) = C_ATTRS;
    for i in 0..n.len() {
        if n[i].1 as u8 == kind {
            out.push_str(n[i].0);
            return;
        }
    }
    for i in 0..c.len() {
        if c[i].1 as u8 == kind {
            out.push_str(c[i].0);
            return;
        }
    }
}

const FLAG_ATTR_COUNT: usize = 15;
const NAMED_ATTRS: [(str<'static>, AttrKind); 20] = [
    ("emit_macro", AttrKind::ATTR_EMIT_MACRO),
    ("blocking", AttrKind::ATTR_BLOCKING),
    ("no_const", AttrKind::ATTR_NO_CONST),
    ("tail_recurse", AttrKind::ATTR_TAIL_RECURSE),
    ("tail_call", AttrKind::ATTR_TAIL_CALL),
    ("thread_local", AttrKind::ATTR_THREAD_LOCAL),
    ("ordered", AttrKind::ATTR_ORDERED),
    ("owned", AttrKind::ATTR_OWNED),
    ("associative_math", AttrKind::ATTR_ASSOCIATIVE_MATH),
    ("prove_exhaustive", AttrKind::ATTR_PROVE_EXHAUSTIVE),
    ("trusted", AttrKind::ATTR_TRUSTED),
    ("constant_time", AttrKind::ATTR_CONSTANT_TIME),
    ("counter_lock", AttrKind::ATTR_COUNTER_LOCK),
    ("opaque", AttrKind::ATTR_OPAQUE),
    ("caller_location", AttrKind::ATTR_CALLER_LOCATION),
    ("target_feature", AttrKind::ATTR_TARGET_FEATURE),
    ("simd_impl", AttrKind::ATTR_SIMD_IMPL),
    ("counter", AttrKind::ATTR_COUNTER),
    ("layout", AttrKind::ATTR_LAYOUT),
    ("refines", AttrKind::ATTR_REFINES),
];

// The attributes that are not C-facing, as `known_attributes` gives them.
const ATTR_NAMES: [str<'static>; 35] = [
    "emit_macro",
    "bench",
    "test",
    "test_init",
    "test_free",
    "blocking",
    "no_const",
    "derive",
    "reflect",
    "attribute",
    "platform",
    "arch",
    "fmt.skip",
    "unsafe(safe)",
    "unsafe(const)",
    "unsafe(safe, const)",
    "unsafe(naked)",
    "unsafe(link_section = \"name\")",
    "intrinsic",
    "target_feature",
    "simd_impl",
    "tail_recurse",
    "tail_call",
    "thread_local",
    "layout",
    "when",
    "ordered",
    "owned",
    "associative_math",
    "prove_exhaustive",
    "trusted",
    "constant_time",
    "opaque",
    "caller_location",
    "refines",
];

// The C-facing attributes (`@inline`) and their kinds. The first eight take no argument,
// `align` takes an integer or a constant expression, `export` to `link` take a string, `value`,
// `reads` and `writes` take constant expressions (`attr_expr_args`), and `lane_access` none.
const C_ATTRS: [(str<'static>, AttrKind); 16] = [
    ("inline", AttrKind::ATTR_INLINE),
    ("always_inline", AttrKind::ATTR_ALWAYS_INLINE),
    ("noinline", AttrKind::ATTR_NOINLINE),
    ("cold", AttrKind::ATTR_COLD),
    ("noreturn", AttrKind::ATTR_NORETURN),
    ("packed", AttrKind::ATTR_PACKED),
    ("used", AttrKind::ATTR_USED),
    ("unused", AttrKind::ATTR_UNUSED),
    ("align", AttrKind::ATTR_ALIGN),
    ("export", AttrKind::ATTR_EXPORT),
    ("import", AttrKind::ATTR_IMPORT),
    ("link", AttrKind::ATTR_C_LINK),
    ("value", AttrKind::ATTR_C_VALUE),
    ("reads", AttrKind::ATTR_C_READS),
    ("writes", AttrKind::ATTR_C_WRITES),
    ("lane_access", AttrKind::ATTR_C_LANE_ACCESS),
];
const C_ATTR_ALIGN: usize = 8;
const C_ATTR_STR_END: usize = 12;

// Duplicate-check kinds beyond AttrKind (every kind stays below 64, the width of the seen mask):
// `@derive` and `@reflect` keep no Attr record, and an unrecognized attribute has no kind.
const ATTR_SEEN_DERIVE: u8 = 62;
const ATTR_SEEN_REFLECT: u8 = 63;
const ATTR_SEEN_NONE: u8 = 255;
