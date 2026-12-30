// Parser rules for attributes, inline asm, imports, and deferred bodies.
import ast::parser::core as *;
import ast::parser::exprs as *;
import lexer::token as *;
import lexer::token_type as *;
import ast::ast as *;
import target::table as tgt;
import utils::errors as diag;
import ir::cpu_features as cf;
import utils::diag_codes as dc;

extend Parser {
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

    fn parse_attr_expr(self: &mut Self, lit: bool) NodeId {
        let outer_sink = self.ast.sink_body;
        self.ast.sink_body = false;
        let mut expr = NODE_NONE;
        if !lit {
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
            let p = self.attr_arg(syntax, i);
            let mut bit: u32 = 0;
            for k in 0..names.len() {
                if self.text_is(p, names[k]) {
                    bit = 1u32 << k as u32;
                }
            }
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

    // Encodes `@when(c)` over boolean build constants as a truth table in `out.arg`, where bit `k` is the
    // predicate value when bit `when_var(K)` of `k` holds constant `K`'s value.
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

    pub(module) fn parse_asm(self: &mut Self) NodeId {
        let start = self.raw_peek().start();
        self.advance();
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

    fn parse_asm_string(self: &mut Self, what: str) NodeId {
        if self.check(TokenType::StringLiteral) || self.check(TokenType::MatchertextLiteral) {
            return self.literal();
        }
        let t = self.raw_peek();
        self.errors.emit_span(dc::MUST_STRING_LITERAL, t.span(), format("{} must be a string literal", what));
        self.advance();
        return NODE_NONE;
    }

    // Validate and decode a single raw `AttrSyntax` into `out`.
    // Returns true when `out` should be attached to the target declaration; `@derive` and `@reflect`
    // side-effect into `derive_ifaces` / `pending_metas` and return false. Unknown attributes
    // diagnose unless `bootstrap_tags` is set.
    fn parse_attribute(self: &mut Self, syntax: AttrSyntax, out: &mut Attr) bool {
        if syntax.parts == 0 {
            return false;
        }
        let ns = syntax.namespace;
        let argc = Parser::attr_arg_count(&syntax);
        // Zero-argument flag attributes (`NAMED_ATTRS` table).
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
        // Structured built-in attributes with bespoke argument grammars (`@unsafe`, `@bench`, `@test*`).
        if syntax.parts == 1 && ns.kind() == TokenType::Unsafe {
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
            return claims != 0;
        }
        if syntax.parts == 1 && self.text_is(ns, "bench") {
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
        // Metadata-expanding attributes (`@derive`, `@reflect`) that populate parser queues.
        if syntax.parts == 1 && self.text_is(ns, "derive") {
            out.kind = ATTR_SEEN_DERIVE;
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
        // Target/feature predicates, namespaced `@fmt.skip`, expression-argument attrs, and fallbacks.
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
                    if wants_int {
                        dc::EXPECTED_INTEGER_ARGUMENT
                    } else {
                        dc::EXPECTED_STRING_ARGUMENT
                    },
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

    fn parse_attr_target_bit(self: &mut Self, t: Token) u32 {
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
        }
        return bit;
    }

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
                        let bit = self.parse_attr_target_bit(self.attr_arg(syntax, i));
                        if bit == 0 {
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
                    let bit = self.parse_attr_target_bit(self.attr_arg(syntax, i));
                    if bit == 0 {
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

    fn parse_custom_attribute(self: &mut Self) {
        let outer_sink = self.ast.sink_body;
        self.ast.sink_body = false;
        let at_tok = self.advance();
        let start = at_tok.start();
        let path_start = self.raw_peek().start();
        let mark = self.ast.mark();
        self.ast.push(self.identifier());
        while self.check(TokenType::PathSeparator) {
            if self.current + 1 < self.tokens.len() && self.tokens[self.current + 1].kind() == TokenType::LessThan {
                self.advance();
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

    pub(package) fn parse_attributes(self: &mut Self, expected: usize) Vector<Attr> {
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
        let mut seen: u64 = 0;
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

    /// Validate attribute placement rules against `owner`, attach surviving `Attr` records to
    /// `self.ast`, enforce `@arch`/`@target_feature` compatibility, and flush queued `@reflect`
    /// and custom attributes onto `owner`.
    pub(package) fn add_attrs_to(self: &mut Self, attrs: &mut Vector<Attr>, owner: NodeId) {
        let has_owner = owner != NODE_NONE;
        // Precompute owner classification flags used by placement checks.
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
        // Validate `@arch` / `@target_feature` gates and flush `@reflect` / custom attribute queues.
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
            self.ast.metas.push(ma);
        }
        self.pending_metas.clear();
    }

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
            self.ast.custom_attrs.push(ca);
        }
        self.pending_custom_attrs.clear();
    }

    pub(module) fn reject_method_bench(self: &mut Self, attrs: &Vector<Attr>, f: NodeId) {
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

    pub(module) const fn block_end(self: &Self) usize {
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

    // Parses deferred pinned bodies after `Ast.decl_end` in source order. Each body's block is the last
    // node of its run (after prepended named-return bindings) so `ItemSched.pin_hi` locates its owner.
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

/// Appends every attribute spelling classified by this parser (exact text after `@`).
/// Keep synchronized with `attr_kind_of`, `parse_attribute`, and `ATTR_DOCS` in `src/lsp/features.spc`.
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

const ATTR_SEEN_DERIVE: u8 = 62;
const ATTR_SEEN_REFLECT: u8 = 63;
const ATTR_SEEN_NONE: u8 = 255;
