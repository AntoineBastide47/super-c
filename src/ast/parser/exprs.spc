// Parser rules for expressions, patterns, and statements.
import ast::parser::core as *;
import ast::parser::attrs as *;
import lexer::token as *;
import lexer::token_type as *;
import ast::ast as *;
import utils::errors as diag;
import utils::diag_codes as dc;

extend Parser {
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

    pub(module) fn parse_init_field_items(self: &mut Self, in_for: bool, base_out: &mut NodeId) NodeList {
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
            let name = self.maybe_field_name(self.identifier());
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

    fn bc_const(self: &Self, id: NodeId) i32 {
        let n = self.ast.at_const(id);
        if n.kind != NodeKind::NODE_IDENTIFIER {
            return -1;
        }
        let sp = n.as_data.name.text;
        return bc_index(self.source.slice(sp.start as usize, sp.end as usize));
    }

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
        let nm_node = self.ast.at_const(pn.as_data.pattern.name);
        if nm_node.kind != NodeKind::NODE_IDENTIFIER {
            return false;
        }
        let nm = nm_node.as_name();
        let first = self.source[nm.text.start as usize];
        if nm.is_mutable || first < b'A' || first > b'Z' {
            return false;
        }
        if report {
            self.bc_check_variant(k, pn.as_data.pattern.name);
        }
        return true;
    }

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
                            dc::SLICE_PATTERN_AT_MOST_ONE_REST,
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

    fn pattern_after_name(self: &mut Self, start: u32, mut name: NodeId) NodeId {
        let mut qual = NODE_NONE;
        if self.check(TokenType::PathSeparator) {
            let path = self.pattern_path(name);
            if path == NODE_NONE {
                return NODE_NONE;
            }
            if !self.check(TokenType::LeftParen) && !self.check(TokenType::LeftBrace) && !self.check(TokenType::At) {
                let nm_node = self.ast.at_const(name);
                if nm_node.kind == NodeKind::NODE_IDENTIFIER && nm_node.as_name().is_mutable {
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
        return self.fin(NodeKind::NODE_PATTERN_NAME, start, NodeAs { pattern: PatternData { name: name } });
    }

    pub(module) fn pattern_path(self: &mut Self, name: NodeId) NodeId {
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

    // Parse a primary expression under `grammar` (`EXPR_FULL` vs `EXPR_CONDITION`).
    // In `EXPR_CONDITION`, `Ident {` does not start a struct initializer so condition headers
    // terminate cleanly at the branch or loop body `{`; parenthesized subexpressions reset to full.
    fn parse_primary_mode(self: &mut Self, grammar: ExpressionGrammar) NodeId {
        let start = self.raw_peek().start();
        let kind = self.peek_type();
        // Literals, matchertext interpolation, `self`, varargs builtins, and spec/match forms.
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
        if Parser::is_identifier_token(kind) || kind == TokenType::SelfUpper {
            let value = self.identifier();
            if grammar == ExpressionGrammar::EXPR_FULL && self.check(TokenType::LeftBrace) {
                return self.parse_struct_initializer_after(value, start);
            }
            return value;
        }
        // Parenthesized expression or tuple literal; record paren spans sparsely in `self.parens`.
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
        // Block-like control expressions, sizeof/alignof, array literals, and closures.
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
            if !self.check(TokenType::LeftParen) && Parser::is_identifier_token(self.peek_type()) {
                self.error_here("named 'fn' is only allowed at item scope; omit the name for an anonymous function");
                self.advance();
            }
            let mut variadic = false;
            let params = self.parse_parameters(&mut variadic);
            if variadic {
                self.error_here("anonymous functions cannot be variadic");
            }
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

    pub(module) fn parse_postfix_after_mode(self: &mut Self, mut expr: NodeId, grammar: ExpressionGrammar) NodeId {
        loop {
            let start = self.outer(expr).start;
            // Parenthesized expression or tuple literal; record paren spans sparsely in `self.parens`.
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
                    let lp = self.advance().start();
                    let b = self.identifier();
                    self.advance();
                    self.advance();
                    let rp = self.advance().end();
                    self.mk(NodeKind::NODE_FIELD_NAME, Span::new(lp, rp), NodeAs { single: SingleData { value: b } })
                } else {
                    self.identifier()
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
                    let member = self.identifier();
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
    pub(module) fn add_binary(self: &mut Self, left: NodeId, op: TokenType, right: NodeId) NodeId {
        if op == TokenType::PipeGreater {
            self.ast.sugar_marks = self.ast.sugar_marks + 1;
        }
        return self.mk(
            NodeKind::NODE_BINARY,
            Span::new(self.outer(left).start, self.outer(right).end),
            NodeAs { binary: BinaryData { op: op, left: left, right: right } },
        );
    }

    pub(module) fn parse_cast_after(self: &mut Self, mut expr: NodeId) NodeId {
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

    // Glues adjacent single `>` tokens (emitted separately for nested generics) back into `>>`, `>=`,
    // and `>>=`. `RightShiftEqual` has precedence 0 so the expression level handles it as assignment.
    pub(module) const fn binary_op(self: &Self) TokenType {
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

    pub(module) const fn op_tokens(op: TokenType) usize {
        return switch op {
            RightShiftEqual => 3,
            RightShift | GreaterThanEqual => 2,
            _ => 1,
        };
    }

    const fn glued(self: &Self, k: usize) bool {
        return self.tokens[self.current + k - 1].end() == self.tokens[self.current + k].start();
    }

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
            let rassoc = op == TokenType::Implies;
            if Parser::precedence(self.binary_op()) > prec || rassoc && self.binary_op() == TokenType::Implies {
                right = self.parse_binary_level_from_mode(right, pick(rassoc, prec, prec + 1), grammar);
            }
            expression = self.add_binary(expression, op, right);
        }
        return expression;
    }

    pub(module) fn parse_binary_level_mode(self: &mut Self, level: i32, grammar: ExpressionGrammar) NodeId {
        return self.parse_binary_level_from_mode(self.parse_cast_mode(grammar), level, grammar);
    }

    pub(module) fn parse_expression_from_mode(self: &mut Self, first: NodeId, grammar: ExpressionGrammar) NodeId {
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

    pub(module) fn parse_range_mode(self: &mut Self, context: RangeContext, grammar: ExpressionGrammar) NodeId {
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

    fn pattern_bound(self: &mut Self, b: NodeId) {
        if b == NODE_NONE {
            return;
        }
        let n = *self.ast.at_const(b);
        if n.kind == NodeKind::NODE_PATTERN_LITERAL {
            return;
        }
        let pd = n.as_data.pattern;
        if n.kind == NodeKind::NODE_PATTERN_NAME && pd.children.len == 0 {
            let pnm = self.ast.at_const(pd.name);
            if pnm.kind == NodeKind::NODE_IDENTIFIER && !pnm.as_name().is_mutable {
                self.ast.at(b).kind = NODE_PATTERN_LITERAL;
                self.ast.at(b).as_data = NodeAs { single: SingleData { value: pd.name } };
                return;
            }
        }
        self.errors.emit_span(dc::RANGE_BOUND_MUST_CONSTANT, n.span, format("a range bound must be a constant"));
    }

    pub(module) fn finish_range(
        self: &mut Self,
        kind: NodeKind,
        start_node: NodeId,
        op_start: u32,
        inclusive: bool,
        end: NodeId,
    ) NodeId {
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

    /// Parse one statement (called inside depth-checked `parse_statement`).
    /// Desugars multi-value `return` into a tuple, lowers `launch expr;` into a synthetic call
    /// wrapped in `NODE_LAUNCH`, and normalizes `if`/`else if let` match chains into statement form.
    pub(package) fn parse_statement_inner(self: &mut Self) NodeId {
        let start = self.raw_peek().start();
        // Compile-time assertions and verification statements (`assert .. by`, `calc`, `ghost`).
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
                // Local `const` lives in the module arena (not the body arena) so const-eval and
                // downstream passes can reference it after body arenas are dropped.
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
                    for i in 0..self.nrets.len() {
                        self.ast.push(self.nret_name(*self.nrets.at(i)));
                    }
                }
                let mut values = self.ast.commit(mark);
                if values.len > 1 {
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
                // Wrap `NODE_MATCH` limbs produced by `if let` desugaring so statements remain uniform.
                let f = self.parse_if();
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
                self.advance();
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
            self.errors.emit_span(
                dc::SELECT_CANNOT_HAVE_BOTH_TIMEOUT_DEFAULT,
                kw,
                String::from_str("'select' cannot have both a 'timeout' and a 'default' arm"),
            );
        }
        self.ast.sugar_marks |= SUGAR_SELECT;
        return self.fin(NodeKind::NODE_SELECT, kw.start, NodeAs { block: BlockData { statements: arms } });
    }

    // Takes apart `ch.recv()`, `ch.send(v)`, and `timeout(d)` at parse time so the resolver never sees
    // those syntactic keywords as values; the lowered channel expression must be a repeatable place.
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
        if !bad && (kind == SelectArmKind::SELECT_RECV || kind == SelectArmKind::SELECT_SEND) && !self.is_select_place(
            op,
        ) {
            self.error_here("a 'select' arm's channel must be a name or a field path");
            bad = true;
        }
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
                self.advance();
            }
        }
        let statements = self.ast.commit(mark);
        self.expect(TokenType::RightBrace, "'}'");
        return self.fin(NodeKind::NODE_BLOCK, start, NodeAs { block: BlockData { statements: statements } });
    }
}
