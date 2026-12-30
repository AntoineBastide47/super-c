// Parser state, types, generics, contracts, and item declarations.
import ast::parser::exprs as *;
import ast::parser::attrs as *;
import lexer::token as *;
import lexer::token_type as *;
import ast::ast as *;
import utils::errors as diag;
import utils::diag_codes as dc;

pub(package) const PARSE_MAX_DEPTH: u32 = 256;
pub(package) const PARSE_MAX_CONTRACTS: usize = 256;

/// Syntactic context for range (`..`/`..=`) parsing: governs whether bounds may be omitted
/// and whether struct literals are permitted inside the upper bound.
pub(package) enum RangeContext {
    RANGE_FOR,
    RANGE_PATTERN,
    RANGE_EXPR,
}

// `EXPR_CONDITION` disables struct initializers on `Ident {` so `{` starts the body block;
// delimited subexpressions reset to `EXPR_FULL`.
pub(module) enum ExpressionGrammar {
    EXPR_FULL,
    EXPR_CONDITION,
}

// Attribute arguments are captured as a raw token slice (`arg_start..arg_end`) and parsed per attribute,
// keeping attribute forms decoupled from the main grammar.
pub(module) struct AttrSyntax {
    pub(package) namespace: Token,
    pub(package) name: Token,
    pub(package) parts: u32,
    pub(package) has_args: bool,
    pub(package) arg_start: usize,
    pub(package) arg_end: usize,
    pub(package) expr: NodeId,
}

/// LL(1) recursive-descent parser state for a single module.
/// Owns the output `Ast` and diagnostics; tracks declaration deferral, spec/ghost scopes,
/// pending `@derive`/`@reflect`/custom attributes, and nesting depth (`<= PARSE_MAX_DEPTH`).
pub(package) struct Parser<'a> {
    pub(package) source: str<'a>,
    pub(package) tokens: Vector<Token>,
    pub(package) current: usize,
    pub(package) depth: u32, // Current expression/type/statement recursion depth
    pub(package) ast: Ast,
    pub(package) file: str<'a>,
    pub(package) errors: diag::Errors,
    pub(package) bootstrap_tags: bool, // Accept unknown `@attr` names for bootstrap compatibility
    pub(package) nrets: Vector<NodeId>, // Active named-return bindings for bare `return;`
    pub(package) derive_ifaces: Vector<NodeId>, // Pending `@derive(...)` interface type paths
    pub(package) derive_start: u32,
    pub(package) derive_end: u32,
    pub(package) expand_derive: bool,
    pub(package) pending_metas: Vector<MetaAttr>, // Queued `@reflect(...)` entries for next decl
    pub(package) pending_custom_attrs: Vector<CustomAttr>, // Queued user-defined `@Attr(...)` items
    pub(package) in_extend: bool,
    /// Bodies parsed while set stay in the module arena (interface and generic `extend` members).
    pub(package) pin_scope: bool,
    pub(package) bind_buf: Vector<NodeId>,
    pub(package) intrinsic_next: bool,
    pub(package) lemma_next: bool,
    pub(package) ghost_next: bool,
    pub(package) spec: u32, // Spec/contract nesting depth; enables `old(...)` and quantifiers
    pub(package) olds: Vector<NodeId>, // `old(...)` nodes collected in the current postcondition
    pub(package) in_extern: bool,
    pub(package) inv_self: Span,
    pub(module) ghost_ok: bool,
    pub(module) ghosts: Vector<NodeId>,
    pub(package) static_ty: usize,
    pub(package) static_val: usize,
    // Sparse `(start << 32 | end)` map for parenthesized expressions instead of a dense per-node array.
    pub(package) parens: Map<NodeId, u64>,
    // During `build_ast`, pinned bodies are skipped into `defers` and parsed after the last item
    // (`parse_deferred`) so module declarations keep stable `NodeId`s across pinned-body edits.
    pub(module) defer_on: bool,
    pub(module) defers: Vector<Deferred>,
    pub(module) dcons: Vector<Contract>,
}

// Skipped pinned function body queued for `parse_deferred` after top-level declarations settle.
// `tok` is the body's opening `{` token index; `clo..chi` slices saved contract clauses in `dcons`.
pub(module) struct Deferred {
    pub(module) func: NodeId,
    pub(module) tok: u32,
    pub(module) pin: bool, // Restores `pin_scope` when the deferred body is parsed
    pub(module) clo: u32,
    pub(module) chi: u32,
}

// Placeholder body id for a function whose pinned body parses in `parse_deferred`.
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

    @always_inline
    pub(module) fn mk(self: &mut Self, kind: NodeKind, span: Span, data: NodeAs) NodeId {
        return self.ast.add(Node { kind: kind, span: span, as_data: data });
    }

    @always_inline
    pub(module) fn fin(self: &mut Self, kind: NodeKind, start: u32, data: NodeAs) NodeId {
        return self.mk(kind, Span::new(start, self.previous_end()), data);
    }

    @always_inline
    pub(module) fn mk_ext(self: &mut Self, kind: NodeKind, span: Span, data: NodeExt) NodeId {
        return self.ast.add_ext(kind, span, data);
    }

    @always_inline
    pub(module) fn fin_ext(self: &mut Self, kind: NodeKind, start: u32, data: NodeExt) NodeId {
        return self.mk_ext(kind, Span::new(start, self.previous_end()), data);
    }

    pub(package) const fn node_span(self: &Self, id: NodeId) Span {
        if id == NODE_NONE {
            return Span::empty();
        }
        return self.ast.at_const(id).span;
    }

    pub(module) const fn outer(self: &Self, id: NodeId) Span {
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

    @cold
    pub(module) fn error_skip(self: &mut Self, message: str) NodeId {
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

    pub(package) fn parse_lifetime(self: &mut Self) NodeId {
        if !self.check(TokenType::Label) {
            self.error_here("expected a lifetime");
            return NODE_NONE;
        }
        let token = self.advance();
        return self.mk(NodeKind::NODE_LIFETIME, token.span(), NodeAs { name: NameData { text: token.span() } });
    }

    pub(package) fn parse_lifetime_bounds(self: &mut Self) NodeList {
        let mark = self.ast.mark();
        self.ast.push(self.parse_lifetime());
        while self.match(TokenType::Plus) {
            self.ast.push(self.parse_lifetime());
        }
        return self.ast.commit(mark);
    }

    const fn at_field_type(self: &Self) bool {
        return Parser::is_identifier_token(self.peek_type()) && self.current + 2 < self.tokens.len() && self.tokens[self.current + 1].kind() == TokenType::Dot && self.tokens[self.current + 2].kind() == TokenType::Type;
    }

    fn parse_field_type(self: &mut Self, start: u32) NodeId {
        let b = self.identifier();
        self.advance();
        let tend = self.advance().end();
        return self.mk(NodeKind::NODE_FIELD_TYPE, Span::new(start, tend), NodeAs { single: SingleData { value: b } });
    }

    pub(module) fn maybe_field_name(self: &mut Self, name: NodeId) NodeId {
        if self.check(TokenType::Dot) && self.current + 1 < self.tokens.len() && self.text_is(
            self.tokens[self.current + 1],
            "name",
        ) {
            self.advance();
            let nend = self.advance().end();
            return self.mk(
                NodeKind::NODE_FIELD_NAME,
                Span::new(self.node_span(name).start, nend),
                NodeAs { single: SingleData { value: name } },
            );
        }
        return name;
    }

    pub(package) fn literal(self: &mut Self) NodeId {
        let token = self.advance();
        return self.mk(
            NodeKind::NODE_LITERAL,
            token.span(),
            NodeAs { literal: LiteralData { raw: token.span(), token_type: token.kind() } },
        );
    }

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

    pub(module) fn parse_matchertext_interp(self: &mut Self) NodeId {
        let begin = self.advance();
        let start = begin.start();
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
            let arg = if self.check(TokenType::Label) {
                self.parse_lifetime()
            } else if self.check(TokenType::IntegerLiteral) {
                self.literal()
            } else if self.check(TokenType::LeftBrace) {
                self.advance();
                let e = self.parse_expression();
                self.expect(TokenType::RightBrace, "'}'");
                e
            } else if self.at_field_type() {
                self.parse_field_type(self.raw_peek().start())
            } else if Parser::is_identifier_token(self.peek_type()) || self.check(TokenType::SelfUpper) {
                let st = self.raw_peek().start();
                self.pattern_type_after(self.parse_type_arg_path(), st)
            } else {
                self.parse_type()
            };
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
        self.expect(TokenType::GreaterThan, "'>'");
        return args;
    }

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

    pub(module) fn type_path_tail(self: &mut Self, mark: u32, start: u32) NodeId {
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

    // `dyn fn` signature nodes are type identities shared across equal signatures and read during emission
    // after body syntax is released, so they must allocate in the module arena.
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

    pub(module) fn parse_pattern_literal_opt(self: &mut Self) NodeId {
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

    fn parse_indirect_type(self: &mut Self, opener: TokenType, start: u32) NodeId {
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
        let hr = self.parse_hrtb();
        if hr.len != 0 && !self.check(TokenType::Fn) {
            return self.error_skip("expected 'fn' after 'for<..>' in a type");
        }
        if self.match(TokenType::Fn) {
            return self.parse_fn_type_after_fn(start, hr, false);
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
        if self.at_field_type() {
            return self.parse_field_type(start);
        }
        if Parser::is_identifier_token(self.peek_type()) || self.check(TokenType::SelfUpper) {
            return self.parse_type_path();
        }
        return self.error_skip("expected type");
    }

    pub(package) fn parse_hrtb(self: &mut Self) NodeList {
        if !self.match(TokenType::For) {
            return NodeList { start: 0, len: 0 };
        }
        self.expect(TokenType::LessThan, "'<'");
        let mark = self.ast.mark();
        while self.check(TokenType::Label) && !self.at_end() {
            // Wrapped as `NODE_GENERIC_PARAM` to match `parse_generics_split` so all lifetime-list consumers
            // read one node layout (a bare `NODE_LIFETIME` would read the wrong union member).
            let lstart = self.raw_peek().start();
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

    fn parse_fn_type_after_fn(self: &mut Self, start: u32, hr: NodeList, allow_move: bool) NodeId {
        let is_move = allow_move && self.match(TokenType::Move);
        self.expect(TokenType::LeftParen, "'('");
        let params = self.parse_comma_types(TokenType::RightParen);
        self.expect(TokenType::RightParen, "')'");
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

    pub(package) fn parse_bound(self: &mut Self) NodeId {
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
        return self.parse_fn_type_after_fn(start, hr, true);
    }

    pub(package) fn parse_bounds(self: &mut Self) NodeList {
        let mark = self.ast.mark();
        self.ast.push(self.parse_bound());
        while self.match(TokenType::Plus) {
            self.ast.push(self.parse_bound());
        }
        return self.ast.commit(mark);
    }

    /// Parses `<'a, 'b: 'a, T, const N: usize>`, splitting leading lifetimes into `out_lifetimes`
    /// so lifetime erasure is structural for consumers that pair `generics` with instance arguments.
    pub(package) fn parse_generics_split(self: &mut Self, out_lifetimes: &mut NodeList) NodeList {
        if !self.match(TokenType::LessThan) {
            return NodeList { start: 0, len: 0 };
        }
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
        self.expect(TokenType::GreaterThan, "'>'");
        return self.ast.commit(mark);
    }

    pub(module) const fn at_word(self: &Self, w: str) bool {
        return self.check(TokenType::Identifier) && self.text_is(self.raw_peek(), w);
    }

    const fn at_ghost_fn(self: &Self) bool {
        let i = self.current;
        if !self.check(TokenType::Identifier) || i + 1 >= self.tokens.len() {
            return false;
        }
        let nk = self.tokens[i + 1].kind();
        return self.text_is(self.raw_peek(), "spec") && nk == TokenType::Fn || self.text_is(self.raw_peek(), "lemma") && nk == TokenType::Identifier;
    }

    pub(module) const fn at_quantifier(self: &Self) bool {
        let i = self.current;
        if i + 2 >= self.tokens.len() || self.tokens[i + 1].kind() != TokenType::Identifier || self.tokens[i + 2].kind() != TokenType::In {
            return false;
        }
        return self.text_is(self.raw_peek(), "forall") || self.text_is(self.raw_peek(), "exists");
    }

    pub(module) fn parse_quantifier(self: &mut Self) NodeId {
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

    fn parse_ghost_fn(self: &mut Self, is_decl: bool, in_iface: bool) NodeId {
        let start = self.raw_peek().start();
        let lemma = self.text_is(self.raw_peek(), "lemma");
        self.advance();
        self.lemma_next = lemma;
        self.ghost_next = true;
        self.spec += 1;
        let f = self.parse_function(is_decl, in_iface);
        self.spec -= 1;
        self.ast.ext_mut(f).function.set(pick(lemma, FN_LEMMA, FN_SPEC), true);
        self.ast.at(f).span.start = start;
        return f;
    }

    pub(module) const fn at_assert_by(self: &Self) bool {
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

    pub(module) fn parse_assert_by(self: &mut Self) NodeId {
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

    pub(module) const fn at_calc_stmt(self: &Self) bool {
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

    pub(module) fn parse_calc_stmt(self: &mut Self) NodeId {
        let calc_at = self.raw_peek().start();
        self.advance();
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
                    self.advance();
                    self.advance();
                    binder = self.parse_binary_level_mode(10, ExpressionGrammar::EXPR_CONDITION);
                    self.expect(TokenType::RightParen, "')'");
                    let sm = self.ast.mark();
                    let sl = self.ast.commit(sm);
                    step_blk = self.fin(NodeKind::NODE_BLOCK, step_at, NodeAs { block: BlockData { statements: sl } });
                } else if self.at_word("rewrite") && self.current + 1 < self.tokens.len() && self.tokens[self.current + 1].kind() == TokenType::LeftParen {
                    hint = CALC_HINT_REWRITE;
                    self.advance();
                    self.advance();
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

    pub(module) const fn at_ghost_stmt(self: &Self) bool {
        if !self.at_word("ghost") || self.current + 1 >= self.tokens.len() {
            return false;
        }
        let nk = self.tokens[self.current + 1].kind();
        if nk == TokenType::LeftParen {
            return self.current + 2 < self.tokens.len() && self.tokens[self.current + 2].kind() == TokenType::Star;
        }
        return nk == TokenType::Let || nk == TokenType::Identifier || nk == TokenType::Unsafe || nk == TokenType::SelfLower;
    }

    pub(module) fn parse_ghost_stmt(self: &mut Self) NodeId {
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

    const fn at_fn_contract(self: &Self) bool {
        return self.at_word("requires") || self.at_word("ensures") || self.at_word("decreases") || self.at_word(
            "panics",
        );
    }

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

    pub(module) fn parse_loop_invariants(self: &mut Self, out: &mut Vector<Contract>) {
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

    pub(module) fn binder_name(self: &mut Self) NodeId {
        let is_mut = self.match(TokenType::Mut);
        let id = self.identifier();
        if is_mut && id != NODE_NONE && self.ast.at_const(id).kind == NodeKind::NODE_IDENTIFIER {
            self.ast.at(id).as_data.name.is_mutable = true;
        }
        return id;
    }

    pub(package) fn parse_parameters(self: &mut Self, out_variadic: &mut bool) NodeList {
        self.expect(TokenType::LeftParen, "'('");
        let params_mark = self.ast.mark();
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
                let name_node = self.ast.at_const(name);
                let is_mutable = name_node.kind == NodeKind::NODE_IDENTIFIER && name_node.as_name().is_mutable;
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

    /// Parses a function; `pinned` keeps the body in the module arena (generic functions, `const fn`,
    /// interface members, and generic `extend` members are also pinned).
    pub(package) fn parse_function(self: &mut Self, require_body: bool, pinned: bool) NodeId {
        let start = self.raw_peek().start();
        let omark = self.olds.len();
        let lemma = replace(&mut self.lemma_next, false);
        if !lemma {
            self.expect(TokenType::Fn, "'fn'");
        }
        let mut name = self.identifier();
        if self.in_extend {
            name = self.maybe_field_name(name);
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
        let outer_nrets = replace(&mut self.nrets, Vector::<NodeId>::new());
        for i in 0..named.len {
            self.nrets.push(self.ast.list(named)[i as usize]);
        }
        let mut body = NODE_NONE;
        let mut defer_tok = u32::MAX;
        let outer_sink = self.ast.sink_body;
        self.ast.sink_body = !(pinned || self.pin_scope || generics.len != 0);
        let mut contracts = Vector::<Contract>::new();
        self.parse_fn_contracts(&mut contracts);
        let intrinsic = replace(&mut self.intrinsic_next, false) && require_body;
        let ghost = replace(&mut self.ghost_next, false);
        if ghost && self.match(TokenType::Semicolon) {} else if intrinsic {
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
        if contracts.len() != 0 && intrinsic {
            self.error_here("an intrinsic function cannot have a contract");
        }
        if self.nrets.len() != 0 && body != NODE_NONE && body != BODY_DEFERRED {
            self.bind_named_returns(body);
        }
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

    pub(module) fn nret_name(self: &mut Self, r: NodeId) NodeId {
        let name = *self.ast.at_const(self.ast.at_const(r).as_data.parameter.name);
        return self.mk(NodeKind::NODE_IDENTIFIER, name.span, NodeAs { name: NameData { text: name.as_data.name.text } });
    }

    // Prepends synthetic `let mut <name>: <ty>;` statements with signature spans (before the block start);
    // downstream passes treat them as uninitialized locals and the formatter skips pre-block statements.
    fn bind_named_returns(self: &mut Self, body: NodeId) {
        let mut lets = Vector::<NodeId>::new();
        self.named_lets(&mut lets);
        self.prepend_stmts(body, &lets);
    }

    pub(module) fn named_lets(self: &mut Self, out: &mut Vector<NodeId>) {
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

    pub(module) fn prepend_stmts(self: &mut Self, body: NodeId, lets: &Vector<NodeId>) {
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
        let start = self.raw_peek().start();
        let vis = self.parse_vis();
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
        let name = self.maybe_field_name(self.identifier());
        self.expect(TokenType::Colon, "':'");
        let ty = self.parse_type();
        let fid = self.mk(
            NodeKind::NODE_FIELD,
            Span::new(start, self.node_span(ty).end),
            NodeAs { field: FieldData { name: name, ty: ty, vis: vis } },
        );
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

    fn parse_field_block(self: &mut Self, mode: u8, is_gen: &mut bool, pin_ext: bool) NodeId {
        let bstart = self.raw_peek().start();
        self.expect(TokenType::LeftBrace, "'{'");
        let outer_pin = self.pin_scope;
        if pin_ext && mode == 2 {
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
        if pin_ext {
            self.pin_scope = outer_pin;
        }
        self.expect(TokenType::RightBrace, "'}'");
        return self.fin(NodeKind::NODE_BLOCK, bstart, NodeAs { block: BlockData { statements: items } });
    }

    pub(module) fn parse_field_for(self: &mut Self, mode: u8, is_gen: &mut bool) NodeId {
        self.ast.has_gen_syntax = true;
        let start = self.raw_peek().start();
        self.advance();
        self.expect(TokenType::For, "'for'");
        let binding = self.identifier();
        self.expect(TokenType::In, "'in'");
        let iterable = self.parse_range_mode(RangeContext::RANGE_FOR, ExpressionGrammar::EXPR_CONDITION);
        let body = self.parse_field_block(mode, is_gen, true);
        return self.mk_ext(
            NodeKind::NODE_FIELD_FOR,
            Span::new(start, self.node_span(body).end),
            NodeExt { for_stmt: ForData { binding: binding, iterable: iterable, body: body } },
        );
    }

    pub(module) fn parse_field_if(self: &mut Self, mode: u8, is_gen: &mut bool) NodeId {
        let start = self.raw_peek().start();
        self.advance();
        let cond = self.parse_condition_expression();
        let then_br = self.parse_field_block(mode, is_gen, false);
        let mut else_br = NODE_NONE;
        if self.match(TokenType::Else) {
            if self.check(TokenType::If) {
                else_br = self.parse_field_if(mode, is_gen);
            } else {
                else_br = self.parse_field_block(mode, is_gen, false);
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

    fn parse_qualified_fn(self: &mut Self, start: u32, is_const: bool, is_unsafe: bool) NodeId {
        let f = self.parse_function(true, is_const);
        self.ast.ext_mut(f).function.set(FN_CONST, is_const);
        self.ast.ext_mut(f).function.set(FN_UNSAFE, is_unsafe);
        self.ast.at(f).span.start = start;
        return f;
    }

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

    pub(module) fn parse_closure_block(self: &mut Self) NodeId {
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
                let f = self.parse_ghost_fn(false, true);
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
                    if self.ast.at_const(f).kind == NodeKind::NODE_FUNCTION {
                        self.ast.ext_mut(f).function.vis = vis;
                        self.reject_method_bench(&attrs, f);
                        self.add_attrs_to(&mut attrs, f);
                        self.ast.push(f);
                    } else {
                        self.error_here("expected extension item");
                    }
                }
            } else if self.at_ghost_fn() {
                let f = self.parse_ghost_fn(true, false);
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

    /// Parse an `extern "<abi>" ["<header>"] { ... }` block and its C-FFI declarations.
    /// Enforces header requirements on structs, unions, enums, `@layout` opaque types, and valued
    /// C constants, and rejects bodies on extern functions except `@unsafe(const)` compile-time models.
    pub(package) fn parse_extern(self: &mut Self) NodeId {
        let start = self.raw_peek().start();
        self.advance();
        // Parse ABI and optional C header literal.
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
        // Parse extern declarations (functions, aggregates, opaque types, and C consts/statics).
        while !self.check(TokenType::RightBrace) && !self.at_end() {
            let mut attrs = self.parse_attributes(16);
            self.reject_derive_here();
            let vis = self.parse_vis();
            if self.check(TokenType::Fn) {
                let f = self.parse_function(false, true);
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
                let ed = self.parse_enum();
                if ed != NODE_NONE {
                    self.ast.ext_mut(ed).aggregate.vis = vis;
                    self.ast.ext_mut(ed).aggregate.is_extern = true;
                    self.add_attrs_to(&mut attrs, ed);
                    self.need_header(header, ed, "an enum");
                    self.ast.push(ed);
                }
            } else if self.check(TokenType::Struct) || self.check(TokenType::Union) {
                let is_union = self.check(TokenType::Union);
                let sd = self.parse_struct();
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
                self.add_attrs_to(&mut attrs, ta);
                if self.ast.attr_of(ta, AttrKind::ATTR_LAYOUT) != null {
                    self.need_header(header, ta, "an opaque type with a '@layout'");
                }
                self.ast.push(ta);
            } else if self.check(TokenType::Const) || self.check(TokenType::Static) {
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
            self.add_attrs_to(&mut attrs, id);
            return id;
        }
        if self.check(TokenType::Asm) {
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
                    if id != NODE_NONE && self.ast.at_const(id).kind == NodeKind::NODE_FUNCTION {
                        self.ast.ext_mut(id).function.vis = vis;
                    } else if id != NODE_NONE && vis != VIS_PRIVATE {
                        self.error_here("visibility modifier is not allowed on 'extend'");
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
                    id = self.parse_ghost_fn(true, false);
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

    // Expands static invariants into a spec predicate `I` and initial-value lemma `L` with synthetic
    // spans no written identifier spells, re-parsing type and initializer from `static_ty`/`static_val`.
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

    // Expands struct invariants into `extend<..> T<..> { spec fn invariant(self: &T<..>) bool { .. } }`.
    // Unions are excluded because their active variant is unknown.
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

    pub(module) fn one_list(self: &mut Self, id: NodeId) NodeList {
        let m = self.ast.mark();
        self.ast.push(id);
        return self.ast.commit(m);
    }

    pub(module) fn one_block(self: &mut Self, stmt: NodeId, sp: Span) NodeId {
        return self.mk(NodeKind::NODE_BLOCK, sp, NodeAs { block: BlockData { statements: self.one_list(stmt) } });
    }

    pub(module) fn expr_stmt(self: &mut Self, val: NodeId) NodeId {
        return self.mk(
            NodeKind::NODE_EXPRESSION_STATEMENT,
            self.node_span(val),
            NodeAs { single: SingleData { value: val } },
        );
    }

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

    pub(module) fn make_name(self: &mut Self, sp: Span) NodeId {
        return self.mk(NodeKind::NODE_IDENTIFIER, sp, NodeAs { name: NameData { text: sp } });
    }

    fn make_simple_type(self: &mut Self, sp: Span) NodeId {
        let mark = self.ast.mark();
        self.ast.push(self.make_name(sp));
        let parts = self.ast.commit(mark);
        return self.mk(NodeKind::NODE_TYPE_PATH, sp, NodeAs { type_path: TypePathData { parts: parts } });
    }

    // Expands `@derive(I, ..)` into empty `extend<..> T<..> as I {}` siblings reusing the aggregate's
    // generic/lifetime param nodes and forwarding its `@platform`/`@arch`/`@when` gates.
    // Disabled when `expand_derive` is false (formatter prints `@derive` verbatim).
    fn expand_derives(self: &mut Self, decl: NodeId, attrs: &Vector<Attr>) {
        if decl == NODE_NONE || self.ast.at_const(decl).kind != NodeKind::NODE_STRUCT && self.ast.at_const(decl).kind != NodeKind::NODE_ENUM {
            self.reject_derive_here();
            return;
        }
        let agg = self.ast.ext_agg(decl);
        let nsp = self.ast.at_const(agg.name).as_data.name.text;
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
}
