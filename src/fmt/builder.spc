// AST-to-Doc builder for the canonical formatter (`fmt::doc` renderer).
// Reconstructs dropped parentheses via a precedence ladder matching `ast::parser`, scans inter-node
// gaps for comments and `@attr` trivia, and recovers written `if let` / `while let` syntax from
// parser-desugared two-arm match nodes. Returns emitted comment count so callers reject drops.
import lexer::token as tok;
import lexer::token_type as tt;
import lexer::lexer as lex;
import ast::ast as *;
import ast::parser as par;
import fmt::doc as d;

/// AST-to-Wadler-Lindig `DocPool` builder preserving every source comment (`emitted_trivia` invariant)
/// and `@fmt.skip` region while formatting declarations, statements, and expressions canonically.
pub(package) struct Builder<'a> {
    pub(package) p: d::DocPool<'a>,
    pub(package) ast: &'a Ast,
    pub(package) src: str<'a>,
    pub(package) emitted_trivia: usize, // comment segments emitted (excludes `@attr`)
    pub(package) skipped: Vector<NodeId>, // sorted `@fmt.skip` owners
    pub(package) attr_args: Vector<u64>, // sorted `(str_span.start << 32) | attr_idx` for expr attrs
    pub(package) st: Vector<d::DocId>, // shared scratch stack popped by `cat(mark)`
    pub(package) bin_spine: Vector<NodeId>,
    pub(package) cond_lits: Vector<NodeId>, // struct literals in conditions requiring parens
    cond_work: Vector<NodeId>,
    trivia: Vector<TriviaSeg>,
}

// Pre-scanned comment or attribute trivia span interleaved between AST nodes during formatting.
struct TriviaSeg {
    pub(package) start: u32,
    pub(package) end: u32,
    pub(package) trailing: bool,
    pub(package) is_attr: bool,
    pub(package) blank_before: bool,
    pub(package) embedded_comments: u32,
}

/// Format `ast` into `out` at `width` and return the count of emitted comment segments.
/// Callers compare this count against the lexer's comment count and abort on mismatch.
pub(package) fn format_program(ast: &Ast, source: str, width: i32, out: &mut String) usize {
    let root = ast.root;
    let mut skipped = Vector::<NodeId>::new();
    let mut attr_args = Vector::<u64>::new();
    let na = ast.attrs.len();
    for i in 0..na {
        let a = *ast.attrs.at(i);
        if a.kind == AttrKind::ATTR_FMT_SKIP as u8 {
            skipped.push(a.owner);
        }
        if a.expr {
            attr_args.push(a.str_span.start as u64 << 32 | i as u64);
        }
    }
    skipped.sort();
    attr_args.sort();
    let mut b = Builder {
        p: d::DocPool::with_capacity(source.ptr(), source.len()),
        ast: ast,
        src: source,
        emitted_trivia: 0,
        skipped: skipped,
        attr_args: attr_args,
        st: Vector::<d::DocId>::with_capacity(256),
        bin_spine: Vector::<NodeId>::new(),
        cond_lits: Vector::<NodeId>::new(),
        cond_work: Vector::<NodeId>::with_capacity(16),
        trivia: Vector::<TriviaSeg>::with_capacity(16),
    };
    let items = b.nd(root).as_data.program.items;
    let mut prev_end = 0u32;
    for i in 0..items.len {
        let iid = b.list_at(items, i);
        let isp = b.nd(iid).span;
        if i == 0 {
            b.emit_lead_list(0, isp.start);
        } else {
            b.emit_gap_vertical(prev_end, isp.start);
        }
        b.st.push(b.b_item(iid));
        prev_end = isp.end;
    }
    b.emit_tail_list(prev_end, source.len() as u32);
    let doc = b.cat(0);
    out.reserve(source.len());
    b.p.render(doc, width, out);
    return b.emitted_trivia;
}

// Precedence ladder matching `Parser::precedence` (binary ops occupy 1..=12).
pub(package) const PREC_ASSIGN: i32 = 0;
pub(package) const PREC_RANGE: i32 = 1;
pub(package) const PREC_CAST: i32 = 13;
pub(package) const PREC_UNARY: i32 = 14;
pub(package) const PREC_POSTFIX: i32 = 15;
pub(package) const PREC_PRIMARY: i32 = 20;

extend Builder {
    const fn nd(self: &Self, id: NodeId) Node {
        return *self.ast.at_const(id);
    }

    const fn ext(self: &Self, id: NodeId) NodeExt {
        return *self.ast.ext(id);
    }

    const fn ext_agg(self: &Self, id: NodeId) ast::AggregateData {
        return self.ast.ext_agg(id);
    }

    const fn ext_extend(self: &Self, id: NodeId) ast::ExtendData {
        return self.ast.ext_extend(id);
    }

    const fn ext_for(self: &Self, id: NodeId) ast::ForData {
        return self.ast.ext_for(id);
    }

    const fn ext_gparam(self: &Self, id: NodeId) ast::GenericParamData {
        return self.ast.ext_gparam(id);
    }

    const fn ext_closure(self: &Self, id: NodeId) ast::ClosureData {
        return self.ast.ext_closure(id);
    }

    const fn list_at(self: &Self, l: NodeList, i: u32) NodeId {
        return self.ast.list(l)[i as usize];
    }

    fn cat(self: &mut Self, mark: usize) d::DocId {
        let r = self.p.concat(&self.st, mark);
        self.st.truncate(mark);
        return r;
    }

    fn b_contracts(self: &mut Self, owner: NodeId, body: bool) bool {
        let (cs, ce) = self.ast.contracts_of(owner);
        let m = self.st.len();
        let mut any = false;
        let mut prev: u32 = 0;
        for i in cs..ce {
            let c = *self.ast.contracts.at(i as usize);
            if c.kind == CT_OLD || c.kind == CT_OLD_RUN {
                continue;
            }
            any = true;
            if prev != 0 {
                let tmark = self.trivia.len();
                let _ = self.scan_gap(prev, c.at);
                let tend = self.trivia.len();
                let i0 = self.push_trailing(tmark, tend);
                for k in i0..tend {
                    self.st.push(self.p.hardline());
                    let sg = *self.trivia.at(k);
                    self.push_seg(&sg);
                }
                self.trivia.truncate(tmark);
            }
            prev = self.nd(c.expr).span.end;
            self.st.push(self.p.hardline());
            self.st.push(self.p.txt(contract_word(c.kind)));
            self.st.push(self.p.txt(" "));
            if c.binder != NODE_NONE {
                self.st.push(self.p.txt("|"));
                self.st.push(self.node_text(self.nd(c.binder).as_data.parameter.name));
                self.st.push(self.p.txt("| "));
            }
            self.st.push(self.b_cond(c.expr));
        }
        if !any {
            return false;
        }
        let ic = self.cat(m);
        self.st.push(self.p.indent(ic));
        if body {
            self.st.push(self.p.hardline());
        }
        return true;
    }

    fn span_doc(self: &mut Self, s: tok::Span) d::DocId {
        return self.p.span(s.start, s.end);
    }

    fn node_text(self: &mut Self, id: NodeId) d::DocId {
        let s = self.nd(id).span;
        return self.p.span(s.start, s.end);
    }

    fn scan_gap(self: &mut Self, from: u32, to: u32) i32 {
        let s = self.src;
        let mut i = from as usize;
        let mut seen_nl = false;
        let mut nl_run = 0;
        let mut total_nls: i32 = 0;
        while i < to as usize {
            let c = s.byte_at(i);
            if c == b'\n' {
                seen_nl = true;
                nl_run = nl_run + 1;
                total_nls = total_nls + 1;
                i = i + 1;
                continue;
            }
            if c != b' ' && c != b'\t' && c != b'\r' {
                let st = i;
                let mut en = i;
                let mut is_seg = false;
                let mut is_attr = false;
                let mut embedded_comments: u32 = 0;
                if c == b'/' && i + 1 < to as usize && s.byte_at(i + 1) == b'/' {
                    en = i;
                    while en < to as usize && s.byte_at(en) != b'\n' {
                        en = en + 1;
                    }
                    is_seg = true;
                } else if c == b'/' && i + 1 < to as usize && s.byte_at(i + 1) == b'*' {
                    en = i + 2;
                    while en + 1 < to as usize && !(s.byte_at(en) == b'*' && s.byte_at(en + 1) == b'/') {
                        en = en + 1;
                    }
                    en = en + 2;
                    if en > to as usize {
                        en = to as usize;
                    }
                    is_seg = true;
                } else if c == b'@' {
                    en = i + 1;
                    let mut depth: i32 = 0;
                    let mut in_str = false;
                    let mut in_chr = false;
                    while en < to as usize {
                        let ch = s.byte_at(en);
                        if in_str {
                            if ch == b'\\' && en + 1 < to as usize {
                                en = en + 2;
                                continue;
                            }
                            if ch == b'"' {
                                in_str = false;
                            }
                            en = en + 1;
                            continue;
                        }
                        if in_chr {
                            if ch == b'\\' && en + 1 < to as usize {
                                en = en + 2;
                                continue;
                            }
                            if ch == b'\'' {
                                in_chr = false;
                            }
                            en = en + 1;
                            continue;
                        }
                        if ch == b'"' {
                            in_str = true;
                        } else if ch == b'\'' {
                            in_chr = true;
                        } else if ch == b'/' && en + 1 < to as usize && s.byte_at(en + 1) == b'/' {
                            if depth <= 0 {
                                break;
                            }
                            embedded_comments += 1;
                            while en < to as usize && s.byte_at(en) != b'\n' {
                                en = en + 1;
                            }
                            continue;
                        } else if ch == b'(' || ch == b'[' || ch == b'{' {
                            depth = depth + 1;
                        } else if ch == b')' || ch == b']' || ch == b'}' {
                            if depth > 0 {
                                depth = depth - 1;
                            }
                        } else if ch == b'\n' && depth <= 0 {
                            break;
                        }
                        en = en + 1;
                    }
                    while en > st && (s.byte_at(en - 1) == b' ' || s.byte_at(en - 1) == b'\t' || s.byte_at(en - 1) == b'\r') {
                        en = en - 1;
                    }
                    is_seg = true;
                    is_attr = true;
                }
                if is_seg {
                    let mut e2 = en;
                    while e2 > st && (s.byte_at(e2 - 1) == b' ' || s.byte_at(e2 - 1) == b'\t') {
                        e2 = e2 - 1;
                    }
                    self.trivia.push(
                        TriviaSeg {
                            start: st as u32,
                            end: e2 as u32,
                            trailing: !seen_nl,
                            is_attr: is_attr,
                            blank_before: nl_run >= 2,
                            embedded_comments: embedded_comments,
                        },
                    );
                    nl_run = 0;
                    i = en;
                    continue;
                }
                nl_run = 0;
            }
            i = i + 1;
        }
        return total_nls;
    }

    const fn count_gap_newlines(self: &Self, from: u32, to: u32) i32 {
        let mut c: i32 = 0;
        let mut i = from as usize;
        while i < to as usize {
            if self.src.byte_at(i) == b'\n' {
                c = c + 1;
            }
            i = i + 1;
        }
        return c;
    }

    fn emit_gap_vertical(self: &mut Self, from: u32, to: u32) {
        let mark = self.trivia.len();
        let nls = self.scan_gap(from, to);
        let end = self.trivia.len();
        let i = self.push_trailing(mark, end);
        let blank = if i < end {
            self.trivia.at(i).blank_before
        } else if end == mark {
            nls >= 2
        } else {
            self.count_gap_newlines(from, to) >= 2
        };
        if blank {
            self.st.push(self.p.blankline());
        } else {
            self.st.push(self.p.hardline());
        }
        self.push_leading(i, end, to);
        self.trivia.truncate(mark);
    }

    fn emit_lead_list(self: &mut Self, from: u32, to: u32) {
        let mark = self.trivia.len();
        let _ = self.scan_gap(from, to);
        let end = self.trivia.len();
        self.push_leading(mark, end, to);
        self.trivia.truncate(mark);
    }

    fn push_seg(self: &mut Self, sg: &TriviaSeg) {
        if !sg.is_attr {
            self.st.push(self.p.span(sg.start, sg.end));
            self.emitted_trivia = self.emitted_trivia + 1;
            return;
        }
        self.emitted_trivia = self.emitted_trivia + sg.embedded_comments as usize;
        let mut cur = sg.start;
        let mut k = switch self.attr_args.binary_search(&(sg.start as u64 << 32)) {
            Ok(x) => x,
            Err(x) => x,
        };
        while k < self.attr_args.len() && self.attr_args[k] >> 32 < sg.end as u64 {
            let at = *self.ast.attrs.at((self.attr_args[k] & 0xFFFFFFFFu64) as usize);
            k += 1;
            if self.fmt_skipped(at.owner) {
                continue;
            }
            self.st.push(self.p.span(cur, at.str_span.start));
            if attr_arity(attr_expr_args(at.kind)) > 1 {
                let es = self.ast.at_const(at.arg).as_data.array_literal.elements;
                for i in 0..es.len {
                    if i != 0 {
                        self.st.push(self.p.txt(", "));
                    }
                    self.st.push(self.b_expr(self.ast.list(es)[i as usize]));
                }
            } else {
                self.st.push(self.b_expr(at.arg));
            }
            cur = at.str_span.end;
        }
        self.st.push(self.p.span(cur, sg.end));
    }

    fn push_trailing(self: &mut Self, start: usize, end: usize) usize {
        let mut i = start;
        while i < end && self.trivia.at(i).trailing {
            self.st.push(self.p.txt(" "));
            let sg = *self.trivia.at(i);
            self.push_seg(&sg);
            i = i + 1;
        }
        return i;
    }

    fn push_leading(self: &mut Self, i: usize, end: usize, to: u32) {
        for k in i..end {
            let sg = *self.trivia.at(k);
            let nb = if k + 1 < end {
                self.trivia.at(k + 1).blank_before
            } else {
                self.count_gap_newlines(sg.end, to) >= 2
            };
            self.push_seg(&sg);
            if nb {
                self.st.push(self.p.blankline());
            } else {
                self.st.push(self.p.hardline());
            }
        }
    }

    fn emit_tail_list(self: &mut Self, from: u32, to: u32) {
        let mark = self.trivia.len();
        let _ = self.scan_gap(from, to);
        let end = self.trivia.len();
        for k in mark..end {
            let sg = *self.trivia.at(k);
            if from == 0 && k == mark {} else if sg.trailing {
                self.st.push(self.p.txt(" "));
            } else if sg.blank_before {
                self.st.push(self.p.blankline());
            } else {
                self.st.push(self.p.hardline());
            }
            self.push_seg(&sg);
        }
        self.trivia.truncate(mark);
    }

    const fn expr_prec(self: &Self, id: NodeId) i32 {
        let n = self.nd(id);
        switch n.kind {
            NODE_BINARY => {
                return par::Parser::precedence(n.as_binary().op);
            },
            NODE_ASSIGNMENT => {
                return PREC_ASSIGN;
            },
            NODE_RANGE => {
                return PREC_RANGE;
            },
            NODE_UNARY => {
                if n.as_unary().op == tt::TokenType::Question {
                    return PREC_POSTFIX;
                }
                return PREC_UNARY;
            },
            NODE_CAST => {
                return PREC_CAST;
            },
            NODE_CALL | NODE_INDEX | NODE_MEMBER | NODE_GENERIC_SPECIALIZATION => {
                return PREC_POSTFIX;
            },
            NODE_CLOSURE | NODE_MATCH => {
                return PREC_ASSIGN;
            },
            _ => {
                return PREC_PRIMARY;
            },
        }
    }

    fn b_cond(self: &mut Self, id: NodeId) d::DocId {
        let mark = self.cond_lits.len();
        self.cond_work.clear();
        self.cond_work.push(id);
        while let Some(x) = self.cond_work.pop() {
            if x == NODE_NONE {
                continue;
            }
            let n = self.nd(x);
            switch n.kind {
                NODE_STRUCT_INITIALIZER => self.cond_lits.push(x),
                NODE_BINARY => {
                    self.cond_work.push(n.as_data.binary.left);
                    self.cond_work.push(n.as_data.binary.right);
                },
                NODE_UNARY => self.cond_work.push(n.as_data.unary.operand),
                NODE_RANGE => {
                    self.cond_work.push(n.as_data.pattern_range.start);
                    self.cond_work.push(n.as_data.pattern_range.end);
                },
                NODE_CALL => self.cond_work.push(n.as_data.call.callee),
                NODE_INDEX => self.cond_work.push(n.as_data.index.object),
                NODE_MEMBER => self.cond_work.push(n.as_data.member.object),
                NODE_CAST => self.cond_work.push(n.as_data.cast.expression),
                NODE_GENERIC_SPECIALIZATION => self.cond_work.push(n.as_data.specialization.expression),
                _ => {},
            }
        }
        let e = self.b_expr(id);
        self.cond_lits.truncate(mark);
        return e;
    }

    fn b_expr_prec(self: &mut Self, id: NodeId, min_prec: i32) d::DocId {
        let e = self.b_expr(id);
        if self.expr_prec(id) < min_prec {
            let v = self.st.len();
            self.st.push(self.p.txt("("));
            self.st.push(e);
            self.st.push(self.p.txt(")"));
            return self.cat(v);
        }
        return e;
    }

    fn leftmost(self: &Self, id: NodeId) NodeId {
        let mut cur = id;
        loop {
            let n = self.nd(cur);
            let next = switch n.kind {
                NODE_BINARY | NODE_ASSIGNMENT => n.as_data.binary.left,
                NODE_CALL => n.as_data.call.callee,
                NODE_INDEX => n.as_data.index.object,
                NODE_MEMBER => n.as_data.member.object,
                NODE_GENERIC_SPECIALIZATION => n.as_data.specialization.expression,
                NODE_CAST => n.as_data.cast.expression,
                NODE_RANGE => n.as_data.pattern_range.start,
                NODE_UNARY => if n.as_unary().op == tt::TokenType::Question {
                    n.as_data.unary.operand
                } else {
                    NODE_NONE
                },
                _ => NODE_NONE,
            };
            if next == NODE_NONE {
                return cur;
            }
            cur = next;
        }
    }

    fn b_range_bound(self: &mut Self, id: NodeId) d::DocId {
        let first = self.nd(self.leftmost(id));
        let refused = first.kind == NodeKind::NODE_IF || first.kind == NodeKind::NODE_WHILE || self.src.byte_at(
            first.span.start as usize,
        ) == b'[';
        if !refused {
            return self.b_expr_prec(id, PREC_RANGE + 1);
        }
        let e = self.b_expr(id);
        let v = self.st.len();
        self.st.push(self.p.txt("("));
        self.st.push(e);
        self.st.push(self.p.txt(")"));
        return self.cat(v);
    }

    const fn gap_has_trivia(self: &Self, from: u32, to: u32) bool {
        let s = self.src;
        let hi = to as usize;
        let mut i = from as usize;
        while i < hi {
            let c = s.byte_at(i);
            if c == b'@' {
                return true;
            }
            if c == b'/' && i + 1 < hi {
                let n = s.byte_at(i + 1);
                if n == b'/' || n == b'*' {
                    return true;
                }
            }
            i = i + 1;
        }
        return false;
    }

    fn push_gap_inline(self: &mut Self, from: u32, to: u32, sep: d::DocId) {
        let mark = self.trivia.len();
        let _ = self.scan_gap(from, to);
        let end = self.trivia.len();
        let i = self.push_trailing(mark, end);
        self.st.push(sep);
        for k in i..end {
            let sg = *self.trivia.at(k);
            self.push_seg(&sg);
            self.st.push(self.p.hardline());
        }
        self.trivia.truncate(mark);
    }

    const fn find_close(self: &Self, from: u32, to: u32, close: u8) u32 {
        let src = self.src;
        let mut i = from as usize;
        let hi = if to as usize > src.len() {
            src.len()
        } else {
            to as usize
        };
        while i < hi {
            let c = src.byte_at(i);
            if c == b'/' && i + 1 < hi && src.byte_at(i + 1) == b'/' {
                while i < hi && src.byte_at(i) != b'\n' {
                    i = i + 1;
                }
                continue;
            }
            if c == b'/' && i + 1 < hi && src.byte_at(i + 1) == b'*' {
                i = i + 2;
                while i + 1 < hi && !(src.byte_at(i) == b'*' && src.byte_at(i + 1) == b'/') {
                    i = i + 1;
                }
                i = i + 2;
                continue;
            }
            if c == close {
                return i as u32;
            }
            i = i + 1;
        }
        return from;
    }

    fn list_has_trivia(self: &Self, ids: NodeList, open_end: u32, close_pos: u32) bool {
        let mut prev = open_end;
        for i in 0..ids.len {
            let sp = self.nd(self.list_at(ids, i)).span;
            if self.gap_has_trivia(prev, sp.start) {
                return true;
            }
            prev = sp.end;
        }
        return self.gap_has_trivia(prev, close_pos);
    }

    fn b_comma_list_tr(
        self: &mut Self,
        open: str<'static>,
        elems: usize,
        ids: NodeList,
        open_end: u32,
        close_pos: u32,
        close: str<'static>,
        trailing_comma: bool,
    ) d::DocId {
        if !self.list_has_trivia(ids, open_end, close_pos) {
            return self.b_comma_list(open, elems, close, trailing_comma);
        }
        return self.b_trivia_list(open, elems, ids, open_end, close_pos, close, trailing_comma);
    }

    fn b_wrap_list(self: &mut Self, open: str<'static>, elems: usize, ic: d::DocId, tail: d::DocId, close: str<'static>) d::DocId {
        self.st.truncate(elems);
        self.st.push(self.p.txt(open));
        self.st.push(self.p.indent(ic));
        self.st.push(tail);
        self.st.push(self.p.txt(close));
        let body = self.cat(elems);
        return self.p.group(body);
    }

    fn b_trivia_list(
        self: &mut Self,
        open: str<'static>,
        elems: usize,
        ids: NodeList,
        open_end: u32,
        close_pos: u32,
        close: str<'static>,
        trailing_comma: bool,
    ) d::DocId {
        let n = self.st.len() - elems;
        let inner = self.st.len();
        let mut prev = open_end;
        for i in 0..n {
            let sp = self.nd(self.list_at(ids, i as u32)).span;
            if i > 0 {
                self.st.push(self.p.txt(","));
            }
            let sep = self.p.hardline();
            self.push_gap_inline(prev, sp.start, sep);
            self.st.push(self.st[elems + i]);
            prev = sp.end;
        }
        if trailing_comma && n != 0 {
            self.st.push(self.p.txt(","));
        }
        let tmark = self.trivia.len();
        let _ = self.scan_gap(prev, close_pos);
        let tend = self.trivia.len();
        for k in tmark..tend {
            let sg = *self.trivia.at(k);
            if sg.trailing {
                self.st.push(self.p.txt(" "));
            } else {
                self.st.push(self.p.hardline());
            }
            self.push_seg(&sg);
        }
        self.trivia.truncate(tmark);
        let ic = self.cat(inner);
        return self.b_wrap_list(open, elems, ic, self.p.hardline(), close);
    }

    fn b_generic_arg(self: &mut Self, a: NodeId) {
        if self.nd(a).kind == NodeKind::NODE_LITERAL {
            self.st.push(self.node_text(a));
        } else if self.ast.is_const_expr_arg(a) {
            self.st.push(self.b_const_arg(a));
        } else {
            self.st.push(self.b_type(a));
        }
    }

    fn b_turbofish(self: &mut Self, types: NodeList) {
        let az = self.st.len();
        for i in 0..types.len {
            self.b_generic_arg(self.list_at(types, i));
        }
        let l = self.b_comma_list("<", az, ">", false);
        self.st.push(self.p.txt("::"));
        self.st.push(l);
    }

    fn b_comma_list(self: &mut Self, open: str<'static>, elems: usize, close: str<'static>, trailing_comma: bool) d::DocId {
        let n = self.st.len() - elems;
        if n == 0 {
            self.st.push(self.p.txt(open));
            self.st.push(self.p.txt(close));
            return self.cat(elems);
        }
        let inner = self.st.len();
        self.st.push(self.p.softline());
        for i in 0..n {
            if i > 0 {
                self.st.push(self.p.txt(","));
                self.st.push(self.p.line());
            }
            self.st.push(self.st[elems + i]);
        }
        if trailing_comma {
            self.st.push(self.p.ifbreak(","));
        }
        let ic = self.cat(inner);
        return self.b_wrap_list(open, elems, ic, self.p.softline(), close);
    }

    fn b_each(self: &mut Self, l: NodeList, what: i32) {
        if what == 3 {
            self.b_params(l);
            return;
        }
        for i in 0..l.len {
            let id = self.list_at(l, i);
            let doc = switch what {
                0 => self.b_expr(id),
                1 => self.b_type(id),
                2 => self.b_pattern(id),
                _ => self.b_generic_param(id),
            };
            self.st.push(doc);
        }
    }

    fn b_params(self: &mut Self, l: NodeList) {
        let mut i: u32 = 0;
        while i < l.len {
            let id = self.list_at(l, i);
            let n = self.nd(id);
            let named = n.kind == NodeKind::NODE_PARAMETER && n.as_data.parameter.name != NODE_NONE && n.as_data.parameter.ty != NODE_NONE;
            let mut j = i + 1;
            while named && j < l.len {
                let m = self.nd(self.list_at(l, j));
                if m.kind != NodeKind::NODE_PARAMETER || m.as_data.parameter.name == NODE_NONE || m.as_data.parameter.ty != n.as_data.parameter.ty {
                    break;
                }
                j += 1;
            }
            if j == i + 1 {
                self.st.push(self.b_param(id));
                i = j;
                continue;
            }
            let v = self.st.len();
            for k in i..j {
                let p = self.nd(self.list_at(l, k));
                if k > i {
                    self.st.push(self.p.txt(", "));
                }
                if p.as_parameter().is_mutable {
                    self.st.push(self.p.txt("mut "));
                }
                self.st.push(self.node_text(p.as_data.parameter.name));
            }
            self.st.push(self.p.txt(": "));
            self.st.push(self.b_type(n.as_data.parameter.ty));
            self.st.push(self.cat(v));
            i = j;
        }
    }

    fn b_borrow_prefix(self: &mut Self, prefix: str<'static>, lt: NodeId, qual: TypeQualifier) {
        self.st.push(self.p.txt(prefix));
        if lt != NODE_NONE {
            self.st.push(self.node_text(lt));
            self.st.push(self.p.txt(" "));
        }
        if qual == TypeQualifier::TYPE_QUAL_MUT {
            self.st.push(self.p.txt("mut "));
        }
    }

    fn b_type(self: &mut Self, id: NodeId) d::DocId {
        if id == NODE_NONE {
            return self.p.nil();
        }
        let n = self.nd(id);
        let v = self.st.len();
        switch n.kind {
            NODE_TYPE_PATH => {
                self.b_type_path(self.nd(id).as_data.type_path, self.ast.type_bindings(id), false);
            },
            NODE_FIELD_TYPE => {
                self.st.push(self.node_text(n.as_data.single.value));
                self.st.push(self.p.txt(".type"));
            },
            NODE_POINTER_TYPE => {
                self.st.push(
                    self.p.txt(pick(n.as_indirect_type().qualifier == TypeQualifier::TYPE_QUAL_MUT, "*mut ", "*const ")),
                );
                self.st.push(self.b_type(n.as_data.indirect_type.ty));
            },
            NODE_REFERENCE_TYPE | NODE_SLICE_TYPE => {
                self.b_borrow_prefix(
                    pick(n.kind == NodeKind::NODE_SLICE_TYPE, "[]", "&"),
                    n.as_data.indirect_type.lifetime,
                    n.as_indirect_type().qualifier,
                );
                self.st.push(self.b_type(n.as_data.indirect_type.ty));
            },
            NODE_PATTERN_TYPE => {
                let pt = n.as_data.pattern_type;
                self.st.push(self.b_type(pt.base));
                self.st.push(self.p.txt(" is "));
                let pn = self.nd(pt.pattern);
                if pt.pattern != NODE_NONE && pn.kind == NodeKind::NODE_PATTERN_STRUCT {
                    let pd = pn.as_data.pattern;
                    self.st.push(
                        if pd.qual != NODE_NONE {
                            self.node_text(pd.qual)
                        } else {
                            self.b_pattern_path(pd.name)
                        },
                    );
                    self.st.push(self.p.txt(" { .. }"));
                } else {
                    self.st.push(self.b_pattern(pt.pattern));
                }
            },
            NODE_ARRAY_TYPE => {
                self.st.push(self.p.txt("["));
                self.st.push(self.b_type(n.as_data.array_type.element));
                self.st.push(self.p.txt("; "));
                self.st.push(self.b_expr(n.as_data.array_type.length));
                self.st.push(self.p.txt("]"));
            },
            NODE_FUNCTION_TYPE => {
                self.b_hrtb(id);
                self.st.push(self.p.txt(pick(n.as_fn_type().is_move, "fn move", "fn")));
                let ps = self.st.len();
                self.b_each(n.as_data.function_type.params, 1);
                self.st.push(self.b_comma_list("(", ps, ")", false));
                let rets = n.as_data.function_type.returns;
                if rets.len > 0 {
                    self.st.push(self.p.txt(" "));
                    self.st.push(self.b_returns(rets));
                }
            },
            NODE_DYN_TYPE => {
                let qual = n.as_indirect_type().qualifier;
                if qual != TypeQualifier::TYPE_QUAL_NONE {
                    self.b_borrow_prefix("&", n.as_data.indirect_type.lifetime, qual);
                }
                self.st.push(self.p.txt("dyn "));
                self.st.push(self.b_type(n.as_data.indirect_type.ty));
            },
            NODE_TUPLE_TYPE => {
                let ts = self.st.len();
                self.b_each(n.as_data.array_literal.elements, 1);
                self.st.push(self.b_comma_list("(", ts, ")", false));
            },
            _ => {
                self.st.push(self.node_text(id));
            },
        }
        return self.cat(v);
    }

    fn b_returns(self: &mut Self, rets: NodeList) d::DocId {
        let __h = self.list_at(rets, 0);
        if rets.len == 1 && self.nd(__h).kind != NodeKind::NODE_PARAMETER {
            return self.b_type(__h);
        }
        let ts = self.st.len();
        self.b_each(rets, 1);
        return self.b_comma_list("(", ts, ")", false);
    }

    fn b_param(self: &mut Self, id: NodeId) d::DocId {
        let n = self.nd(id);
        let v = self.st.len();
        if n.kind != NodeKind::NODE_PARAMETER {
            return self.b_type(id);
        }
        if n.as_parameter().is_mutable {
            self.st.push(self.p.txt("mut "));
        }
        if n.as_data.parameter.name != NODE_NONE {
            self.st.push(self.node_text(n.as_data.parameter.name));
            if n.as_data.parameter.ty != NODE_NONE {
                self.st.push(self.p.txt(": "));
                self.st.push(self.b_type(n.as_data.parameter.ty));
            }
        } else if n.as_data.parameter.ty != NODE_NONE {
            self.st.push(self.b_type(n.as_data.parameter.ty));
        }
        return self.cat(v);
    }

    fn b_generic_param(self: &mut Self, id: NodeId) d::DocId {
        let g = self.ext_gparam(id);
        let v = self.st.len();
        if g.is_const {
            self.st.push(self.p.txt("const "));
        }
        self.st.push(self.node_text(g.name));
        if g.is_const && g.const_type != NODE_NONE {
            self.st.push(self.p.txt(": "));
            self.st.push(self.b_type(g.const_type));
        }
        if g.bounds.len > 0 {
            self.st.push(self.p.txt(": "));
            self.b_bounds(g.bounds);
        }
        if g.default_type != NODE_NONE {
            self.st.push(self.p.txt(" = "));
            self.b_generic_arg(g.default_type);
        }
        return self.cat(v);
    }

    fn b_hrtb(self: &mut Self, id: NodeId) {
        let lts = self.ast.lifetimes_of(id);
        if lts.len == 0 {
            return;
        }
        let gs = self.st.len();
        self.b_each(lts, 4);
        let l = self.b_comma_list("<", gs, ">", false);
        self.st.push(self.p.txt("for"));
        self.st.push(l);
        self.st.push(self.p.txt(" "));
    }

    fn b_generics_lt(self: &mut Self, lts: NodeList, gens: NodeList) {
        if lts.len == 0 && gens.len == 0 {
            return;
        }
        let gs = self.st.len();
        if lts.len != 0 {
            self.b_each(lts, 4);
        }
        if gens.len != 0 {
            self.b_each(gens, 4);
        }
        self.st.push(self.b_comma_list("<", gs, ">", false));
    }

    fn b_pattern(self: &mut Self, id: NodeId) d::DocId {
        if id == NODE_NONE {
            return self.p.nil();
        }
        let n = self.nd(id);
        let v = self.st.len();
        switch n.kind {
            NODE_PATTERN_WILDCARD => {
                self.st.push(self.p.txt(pick(n.span.end - n.span.start == 2, "..", "_")));
            },
            NODE_PATTERN_LITERAL | NODE_PATTERN_RANGE => {
                self.st.push(self.node_text(id));
            },
            NODE_PATTERN_NAME => {
                self.st.push(self.node_text(id));
            },
            NODE_PATTERN_TUPLE => {
                let p = n.as_data.pattern;
                if p.qual != NODE_NONE {
                    self.st.push(self.node_text(p.qual));
                } else if p.name != NODE_NONE {
                    self.st.push(self.b_pattern_path(p.name));
                }
                let cs = self.st.len();
                self.b_each(p.children, 2);
                self.st.push(self.b_comma_list("(", cs, ")", false));
            },
            NODE_PATTERN_SLICE => {
                let p = n.as_data.pattern;
                let cs = self.st.len();
                self.b_each(p.children, 2);
                self.st.push(self.b_comma_list("[", cs, "]", false));
            },
            NODE_PATTERN_REST => {
                let p = n.as_data.pattern;
                self.st.push(self.p.txt(".."));
                if p.name != NODE_NONE {
                    self.st.push(self.b_pattern(p.name));
                }
            },
            NODE_PATTERN_STRUCT => {
                let p = n.as_data.pattern;
                if p.qual != NODE_NONE {
                    self.st.push(self.node_text(p.qual));
                } else if p.name != NODE_NONE {
                    self.st.push(self.b_pattern_path(p.name));
                }
                self.st.push(self.p.txt(" { "));
                for i in 0..p.children.len {
                    if i > 0 {
                        self.st.push(self.p.txt(", "));
                    }
                    let __h = self.list_at(p.children, i);
                    self.st.push(self.b_pattern(__h));
                }
                let mut k = n.span.end;
                while k > n.span.start && (self.src.byte_at((k - 1) as usize) == b'}' || self.src.byte_at(
                    (k - 1) as usize,
                ) == b' ' || self.src.byte_at((k - 1) as usize) == b'\n') {
                    k -= 1;
                }
                if k >= n.span.start + 2 && self.src.byte_at((k - 1) as usize) == b'.' && self.src.byte_at(
                    (k - 2) as usize,
                ) == b'.' {
                    self.st.push(self.p.txt(pick(p.children.len == 0, "..", ", ..")));
                }
                self.st.push(self.p.txt(" }"));
            },
            NODE_PATTERN_FIELD => {
                let p = n.as_data.pattern;
                self.st.push(self.node_text(p.name));
                if p.children.len > 0 {
                    self.st.push(self.p.txt(": "));
                    let __h = self.list_at(p.children, 0);
                    self.st.push(self.b_pattern(__h));
                }
            },
            NODE_PATTERN_OR => {
                let p = n.as_data.pattern;
                for i in 0..p.children.len {
                    if i > 0 {
                        self.st.push(self.p.txt(" | "));
                    }
                    let __h = self.list_at(p.children, i);
                    self.st.push(self.b_pattern(__h));
                }
            },
            _ => {
                self.st.push(self.node_text(id));
            },
        }
        return self.cat(v);
    }

    fn b_pattern_path(self: &mut Self, id: NodeId) d::DocId {
        let n = self.nd(id);
        if n.kind == NodeKind::NODE_TYPE_PATH {
            return self.b_type(id);
        }
        return self.node_text(id);
    }

    const fn is_block_node(self: &Self, id: NodeId) bool {
        return id != NODE_NONE && self.nd(id).kind == NodeKind::NODE_BLOCK;
    }

    fn b_asm_operands(self: &mut Self, ops: NodeList) {
        let mut i: u32 = 0;
        while i + 1 < ops.len {
            if i != 0 {
                self.st.push(self.p.txt(", "));
            }
            self.st.push(self.b_expr(self.list_at(ops, i)));
            self.st.push(self.p.txt("("));
            self.st.push(self.b_expr(self.list_at(ops, i + 1)));
            self.st.push(self.p.txt(")"));
            i = i + 2;
        }
    }

    // Lower expression AST node `id` into a Wadler-Lindig `DocId`, preserving operator precedence,
    // condition struct-literal parentheses, binary-chain flattening, and attached comments.
    fn b_expr(self: &mut Self, id: NodeId) d::DocId {
        if id == NODE_NONE {
            return self.p.nil();
        }
        let n = self.nd(id);
        if n.kind == NodeKind::NODE_IDENTIFIER || n.kind == NodeKind::NODE_LITERAL {
            return self.node_text(id);
        }
        let v = self.st.len();
        switch n.kind {
            NODE_UNARY => {
                let u = n.as_unary();
                if u.op == tt::TokenType::Question {
                    self.st.push(self.b_expr_prec(u.operand, PREC_POSTFIX));
                    self.st.push(self.p.txt("?"));
                } else if u.op == tt::TokenType::Unsafe || u.op == tt::TokenType::Move {
                    self.st.push(self.p.txt(pick(u.op == tt::TokenType::Unsafe, "unsafe ", "move ")));
                    if self.is_block_node(u.operand) {
                        self.st.push(self.b_block(u.operand));
                    } else {
                        self.st.push(self.b_expr_prec(u.operand, PREC_UNARY));
                    }
                } else {
                    let op = switch u.op {
                        tt::TokenType::Ampersand => pick(u.qualifier == TypeQualifier::TYPE_QUAL_MUT, "&mut ", "&"),
                        tt::TokenType::Minus => "-",
                        tt::TokenType::Bang => "!",
                        tt::TokenType::Tilde => "~",
                        tt::TokenType::Star => "*",
                        _ => "",
                    };
                    if op.len() != 0 {
                        self.st.push(self.p.txt(op));
                    }
                    self.st.push(self.b_expr_prec(u.operand, PREC_UNARY));
                }
            },
            NODE_BINARY => {
                let base = self.bin_spine.len();
                let mut l = id;
                while self.nd(l).kind == NodeKind::NODE_BINARY {
                    self.bin_spine.push(l);
                    let bo = self.nd(l).as_binary().op;
                    l = self.nd(l).as_data.binary.left;
                    if bo == tt::TokenType::Implies {
                        break;
                    }
                }
                self.st.push(self.b_expr(l));
                while self.bin_spine.len() > base {
                    let b = self.bin_spine.pop().unwrap();
                    let bi = self.nd(b).as_binary();
                    let pr = par::Parser::precedence(bi.op);
                    let imp = bi.op == tt::TokenType::Implies;
                    if self.expr_prec(l) < pr || imp && self.expr_prec(l) == pr {
                        let e = self.cat(v);
                        self.st.push(self.p.txt("("));
                        self.st.push(e);
                        self.st.push(self.p.txt(")"));
                    }
                    self.st.push(self.p.txt(" "));
                    self.st.push(self.op_text(bi.op));
                    self.st.push(self.p.txt(" "));
                    self.st.push(self.b_expr_prec(bi.right, pick(imp, pr, pr + 1)));
                    l = b;
                }
            },
            NODE_ASSIGNMENT => {
                let bi = n.as_binary();
                self.st.push(self.b_expr_prec(bi.left, PREC_RANGE));
                self.st.push(self.p.txt(" "));
                self.st.push(self.op_text(bi.op));
                self.st.push(self.p.txt(" "));
                self.st.push(self.b_expr_prec(bi.right, PREC_RANGE));
            },
            NODE_RANGE => {
                let r = n.as_pattern_range();
                if r.start != NODE_NONE {
                    self.st.push(self.b_range_bound(r.start));
                }
                if r.inclusive {
                    self.st.push(self.p.txt("..="));
                } else {
                    self.st.push(self.p.txt(".."));
                }
                if r.end != NODE_NONE {
                    self.st.push(self.b_range_bound(r.end));
                }
            },
            NODE_CALL => {
                self.st.push(self.b_expr_prec(n.as_data.call.callee, PREC_POSTFIX));
                let az = self.st.len();
                self.b_each(n.as_data.call.args, 0);
                self.st.push(
                    self.b_comma_list_tr(
                        "(",
                        az,
                        n.as_data.call.args,
                        self.nd(n.as_data.call.callee).span.end,
                        n.span.end,
                        ")",
                        true,
                    ),
                );
            },
            NODE_INDEX => {
                self.st.push(self.b_expr_prec(n.as_data.index.object, PREC_POSTFIX));
                self.st.push(self.p.txt("["));
                self.st.push(self.b_expr(n.as_data.index.index));
                self.st.push(self.p.txt("]"));
            },
            NODE_MEMBER => {
                self.st.push(self.b_expr_prec(n.as_data.member.object, PREC_POSTFIX));
                if n.as_member().path {
                    self.st.push(self.p.txt("::"));
                } else {
                    self.st.push(self.p.txt("."));
                }
                if self.nd(n.as_data.member.member).kind == NodeKind::NODE_FIELD_NAME {
                    self.st.push(self.p.txt("("));
                    self.st.push(self.node_text(self.nd(n.as_data.member.member).as_data.single.value));
                    self.st.push(self.p.txt(".name)"));
                } else {
                    self.st.push(self.node_text(n.as_data.member.member));
                }
                if n.as_data.member.targs.len != 0 {
                    self.b_turbofish(n.as_data.member.targs);
                }
            },
            NODE_CAST => {
                self.st.push(self.b_expr_prec(n.as_data.cast.expression, PREC_POSTFIX));
                self.st.push(
                    self.p.txt(
                        if n.as_cast().checked {
                            " as? "
                        } else {
                            " as "
                        },
                    ),
                );
                self.st.push(self.b_type(n.as_data.cast.ty));
            },
            NODE_GENERIC_SPECIALIZATION => {
                self.st.push(self.b_expr_prec(n.as_data.specialization.expression, PREC_POSTFIX));
                self.b_turbofish(n.as_data.specialization.types);
            },
            NODE_CLOSURE => {
                let c = self.ext_closure(id);
                let ps = self.st.len();
                self.b_each(c.params, 3);
                if c.returns.len != 0 {
                    let l = self.b_comma_list("(", ps, ")", true);
                    self.st.push(self.p.txt("fn"));
                    self.st.push(l);
                    self.st.push(self.p.txt(" "));
                    self.st.push(self.b_returns(c.returns));
                    self.st.push(self.p.txt(" "));
                    if c.expr_body {
                        self.st.push(self.b_expr(c.body));
                    } else {
                        self.st.push(self.b_block(c.body));
                    }
                    return self.cat(v);
                }
                let np = self.st.len() - ps;
                if np == 0 {
                    self.st.push(self.p.txt("||"));
                } else {
                    let pipes = self.st.len();
                    self.st.push(self.p.txt("|"));
                    for i in 0..np {
                        if i > 0 {
                            self.st.push(self.p.txt(", "));
                        }
                        self.st.push(self.st[ps + i]);
                    }
                    self.st.push(self.p.txt("|"));
                    let l = self.cat(pipes);
                    self.st.truncate(ps);
                    self.st.push(l);
                }
                self.st.push(self.p.txt(" "));
                if c.expr_body {
                    self.st.push(self.b_expr(c.body));
                } else {
                    self.st.push(self.b_block(c.body));
                }
            },
            NODE_MATCH => {
                self.st.push(self.b_match(id));
            },
            NODE_MATCHES => {
                let m = n.as_data.match_arm;
                self.st.push(self.p.txt("matches("));
                self.st.push(self.b_expr(m.body));
                self.st.push(self.p.txt(", "));
                self.st.push(self.b_pattern(m.pattern));
                if m.guard != NODE_NONE {
                    self.st.push(self.p.txt(" if "));
                    self.st.push(self.b_expr(m.guard));
                }
                self.st.push(self.p.txt(")"));
            },
            NODE_FORALL | NODE_EXISTS => {
                let f = self.ext_for(id);
                self.st.push(self.p.txt(pick(n.kind == NodeKind::NODE_FORALL, "forall ", "exists ")));
                self.st.push(self.node_text(f.binding));
                self.st.push(self.p.txt(" in "));
                self.st.push(self.b_cond(f.iterable));
                self.st.push(self.p.txt(" "));
                self.st.push(self.b_quant_block(f.body));
            },
            NODE_OLD => {
                self.st.push(self.p.txt("old("));
                self.st.push(self.b_expr(n.as_data.single.value));
                self.st.push(self.p.txt(")"));
            },
            NODE_SIZEOF => {
                self.st.push(self.p.txt("sizeof("));
                self.st.push(self.b_type(n.as_data.single.value));
                self.st.push(self.p.txt(")"));
            },
            NODE_ALIGNOF => {
                self.st.push(self.p.txt("alignof("));
                self.st.push(self.b_type(n.as_data.single.value));
                self.st.push(self.p.txt(")"));
            },
            NODE_VA_EXPR => {
                let va = n.as_data.va_op;
                if va.op == VA_START {
                    self.st.push(self.p.txt("va_start("));
                } else if va.op == VA_ARG {
                    self.st.push(self.p.txt("va_arg("));
                } else {
                    self.st.push(self.p.txt("va_end("));
                }
                self.st.push(self.b_expr(va.ap));
                if va.extra != NODE_NONE {
                    self.st.push(self.p.txt(", "));
                    if va.op == VA_ARG {
                        self.st.push(self.b_type(va.extra));
                    } else {
                        self.st.push(self.b_expr(va.extra));
                    }
                }
                self.st.push(self.p.txt(")"));
            },
            NODE_ARRAY_LITERAL => {
                let az = self.st.len();
                let elems = n.as_data.array_literal.elements;
                if n.as_array_literal().repeat && elems.len == 2 {
                    self.st.push(self.p.txt("["));
                    self.st.push(self.b_expr(self.list_at(elems, 0)));
                    self.st.push(self.p.txt("; "));
                    self.st.push(self.b_expr(self.list_at(elems, 1)));
                    self.st.push(self.p.txt("]"));
                    return self.cat(v);
                }
                for i in 0..elems.len {
                    let e = self.list_at(elems, i);
                    if self.nd(e).kind == NodeKind::NODE_FIELD_INITIALIZER {
                        let fi = self.nd(e).as_data.field_initializer;
                        let dv = self.st.len();
                        self.st.push(self.p.txt("["));
                        self.st.push(self.b_expr(fi.name));
                        self.st.push(self.p.txt("] = "));
                        self.st.push(self.b_expr(fi.value));
                        let dd = self.cat(dv);
                        self.st.push(dd);
                    } else {
                        self.st.push(self.b_expr(e));
                    }
                }
                self.st.push(self.b_comma_list_tr("[", az, elems, n.span.start + 1, n.span.end, "]", true));
            },
            NODE_TUPLE => {
                let az = self.st.len();
                let tel = n.as_data.array_literal.elements;
                self.b_each(tel, 0);
                self.st.push(self.b_comma_list_tr("(", az, tel, n.span.start + 1, n.span.end, ")", false));
            },
            NODE_STRUCT_INITIALIZER => {
                let paren = self.cond_lits.contains(&id);
                if paren {
                    self.st.push(self.p.txt("("));
                }
                self.st.push(self.b_expr_type_path(n.as_data.struct_initializer.ty));
                self.st.push(self.p.txt(" "));
                self.st.push(
                    self.b_struct_init_fields(
                        n.as_data.struct_initializer.fields,
                        n.as_data.struct_initializer.base,
                        self.nd(n.as_data.struct_initializer.ty).span.end,
                        n.span.end,
                    ),
                );
                if paren {
                    self.st.push(self.p.txt(")"));
                }
            },
            NODE_FIELD_INITIALIZER => {
                let fnm = n.as_data.field_initializer.name;
                if self.nd(fnm).kind == NodeKind::NODE_FIELD_NAME {
                    self.st.push(self.node_text(self.nd(fnm).as_data.single.value));
                    self.st.push(self.p.txt(".name"));
                } else {
                    self.st.push(self.node_text(fnm));
                }
                self.st.push(self.p.txt(": "));
                self.st.push(self.b_expr(n.as_data.field_initializer.value));
            },
            NODE_FIELD_FOR => {
                self.st.push(self.b_field_for(id, 1));
            },
            NODE_FIELD_IF => {
                self.st.push(self.b_field_if(id, 1));
            },
            NODE_IF => {
                self.st.push(self.b_if(id));
            },
            NODE_BLOCK => {
                self.st.push(self.b_block(id));
            },
            _ => {
                self.st.push(self.node_text(id));
            },
        }
        return self.cat(v);
    }

    fn b_expr_type_path(self: &mut Self, id: NodeId) d::DocId {
        let n = self.nd(id);
        if n.kind != NodeKind::NODE_TYPE_PATH {
            return self.b_type(id);
        }
        let v = self.st.len();
        self.b_type_path(self.nd(id).as_data.type_path, self.ast.type_bindings(id), true);
        return self.cat(v);
    }

    fn b_type_path(self: &mut Self, tp: TypePathData, binds: NodeList, turbofish: bool) {
        let mut split = tp.parts.len;
        if turbofish && tp.args.len != 0 && tp.parts.len > 1 {
            let a0 = self.nd(self.list_at(tp.args, 0)).span.start;
            split = 1;
            while split < tp.parts.len && self.nd(self.list_at(tp.parts, split)).span.start < a0 {
                split += 1;
            }
        }
        for i in 0..split {
            if i > 0 {
                self.st.push(self.p.txt("::"));
            }
            self.st.push(self.node_text(self.list_at(tp.parts, i)));
        }
        if tp.args.len != 0 || binds.len != 0 {
            self.b_type_args(tp, binds, turbofish);
        }
        for i in split..tp.parts.len {
            self.st.push(self.p.txt("::"));
            self.st.push(self.node_text(self.list_at(tp.parts, i)));
        }
    }

    fn b_type_args(self: &mut Self, tp: TypePathData, binds: NodeList, turbofish: bool) {
        if turbofish {
            self.st.push(self.p.txt("::"));
        }
        let az = self.st.len();
        for i in 0..tp.args.len {
            self.b_generic_arg(self.list_at(tp.args, i));
        }
        for i in 0..binds.len {
            let bn = self.nd(self.list_at(binds, i)).as_data.type_alias;
            let v = self.st.len();
            self.st.push(self.node_text(bn.name));
            self.st.push(self.p.txt(" = "));
            self.st.push(self.b_type(bn.ty));
            self.st.push(self.cat(v));
        }
        self.st.push(self.b_comma_list("<", az, ">", false));
    }

    const fn bare_const_path(self: &Self, id: NodeId) bool {
        let mut cur = id;
        let mut spec = false;
        loop {
            let n = self.nd(cur);
            if n.kind == NodeKind::NODE_MEMBER && n.as_member().path {
                cur = n.as_data.member.object;
            } else if n.kind == NodeKind::NODE_GENERIC_SPECIALIZATION && !spec {
                spec = true;
                cur = n.as_data.specialization.expression;
            } else {
                break;
            }
        }
        if !spec || self.nd(cur).kind != NodeKind::NODE_IDENTIFIER {
            return false;
        }
        let mut k = self.nd(id).span.start as usize;
        while k > 0 && self.src.byte_at(k - 1) <= b' ' {
            k -= 1;
        }
        return k == 0 || self.src.byte_at(k - 1) != b'{';
    }

    fn b_const_arg(self: &mut Self, id: NodeId) d::DocId {
        if self.bare_const_path(id) {
            return self.b_expr(id);
        }
        let v = self.st.len();
        self.st.push(self.p.txt("{"));
        self.st.push(self.b_expr(id));
        self.st.push(self.p.txt("}"));
        return self.cat(v);
    }

    fn b_struct_init_fields(self: &mut Self, fields: NodeList, base: NodeId, open_end: u32, close_pos: u32) d::DocId {
        let fz = self.st.len();
        if fields.len == 0 && base == NODE_NONE {
            if !self.gap_has_trivia(open_end, close_pos) {
                return self.p.txt("{}");
            }
            return self.b_trivia_list("{", fz, fields, open_end, close_pos, "}", false);
        }
        self.b_each(fields, 0);
        if base == NODE_NONE && self.list_has_trivia(fields, open_end, close_pos) {
            return self.b_trivia_list("{", fz, fields, open_end, close_pos, "}", true);
        }
        let mut has_for = false;
        for i in 0..fields.len {
            let fk = self.nd(self.list_at(fields, i)).kind;
            if fk == NodeKind::NODE_FIELD_FOR || fk == NodeKind::NODE_FIELD_IF {
                has_for = true;
                break;
            }
        }
        let n = self.st.len() - fz;
        let inner = self.st.len();
        self.st.push(
            if has_for {
                self.p.hardline()
            } else {
                self.p.line()
            },
        );
        for i in 0..n {
            if i > 0 {
                let pk = self.nd(self.list_at(fields, (i - 1) as u32)).kind;
                if pk != NodeKind::NODE_FIELD_FOR && pk != NodeKind::NODE_FIELD_IF {
                    self.st.push(self.p.txt(","));
                }
                self.st.push(
                    if has_for {
                        self.p.hardline()
                    } else {
                        self.p.line()
                    },
                );
            }
            self.st.push(self.st[fz + i]);
        }
        if base != NODE_NONE {
            if n > 0 {
                let pk = self.nd(self.list_at(fields, (n - 1) as u32)).kind;
                if pk != NodeKind::NODE_FIELD_FOR && pk != NodeKind::NODE_FIELD_IF {
                    self.st.push(self.p.txt(","));
                }
                self.st.push(
                    if has_for {
                        self.p.hardline()
                    } else {
                        self.p.line()
                    },
                );
            }
            self.st.push(self.p.txt(".."));
            self.st.push(self.b_expr(base));
        } else {
            let lastk = self.nd(self.list_at(fields, (n - 1) as u32)).kind;
            if lastk != NodeKind::NODE_FIELD_FOR && lastk != NodeKind::NODE_FIELD_IF {
                self.st.push(self.p.ifbreak(","));
            }
        }
        let ic = self.cat(inner);
        self.st.truncate(fz);
        self.st.push(self.p.txt("{"));
        self.st.push(self.p.indent(ic));
        self.st.push(
            if has_for {
                self.p.hardline()
            } else {
                self.p.line()
            },
        );
        self.st.push(self.p.txt("}"));
        let body = self.cat(fz);
        return self.p.group(body);
    }

    fn op_text(self: &mut Self, op: tt::TokenType) d::DocId {
        let t = switch op {
            Plus => "+",
            Minus => "-",
            Star => "*",
            Slash => "/",
            Percent => "%",
            EqualEqual => "==",
            BangEqual => "!=",
            LessThan => "<",
            LessThanEqual => "<=",
            GreaterThan => ">",
            GreaterThanEqual => ">=",
            AmpersandAmpersand => "&&",
            PipePipe => "||",
            PipeGreater => "|>",
            Implies => "==>",
            Ampersand => "&",
            Pipe => "|",
            Caret => "^",
            LeftShift => "<<",
            RightShift => ">>",
            Equal => "=",
            PlusEqual => "+=",
            MinusEqual => "-=",
            StarEqual => "*=",
            SlashEqual => "/=",
            PercentEqual => "%=",
            AmpersandEqual => "&=",
            PipeEqual => "|=",
            CaretEqual => "^=",
            LeftShiftEqual => "<<=",
            RightShiftEqual => ">>=",
            _ => "",
        };
        if t.len() == 0 {
            panic("fmt: operator token without a spelling");
        }
        return self.p.txt(t);
    }

    fn b_bounds(self: &mut Self, l: NodeList) {
        for i in 0..l.len {
            if i > 0 {
                self.st.push(self.p.txt(" + "));
            }
            self.st.push(self.b_type(self.list_at(l, i)));
        }
    }

    const fn stmt_starts_with(self: &Self, id: NodeId, kw: str) bool {
        let s = self.nd(id).span;
        return self.src.slice(s.start as usize, s.end as usize).starts_with(kw);
    }

    // Lower statement AST node `id` (`let`, `if`, loops, `switch`, `return`, `defer`, `launch`, and
    // ghost contract blocks) into a formatted `DocId`.
    fn b_stmt(self: &mut Self, id: NodeId) d::DocId {
        let n = self.nd(id);
        let v = self.st.len();
        if n.kind == NodeKind::NODE_LET || n.kind == NodeKind::NODE_EXPRESSION_STATEMENT {
            let (cs, ce) = self.ast.contracts_of(id);
            if ce > cs {
                self.st.push(self.p.txt("ghost "));
            }
        }
        switch n.kind {
            NODE_LET => {
                let l = n.as_let();
                if l.is_mutable {
                    self.st.push(self.p.txt("let mut "));
                } else {
                    self.st.push(self.p.txt("let "));
                }
                self.st.push(self.node_text(l.name));
                if l.ty != NODE_NONE {
                    self.st.push(self.p.txt(": "));
                    self.st.push(self.b_type(l.ty));
                }
                if l.value != NODE_NONE {
                    self.st.push(self.p.txt(" = "));
                    self.st.push(self.b_expr(l.value));
                }
                self.st.push(self.p.txt(";"));
            },
            NODE_RETURN => {
                let vals = n.as_data.return_stmt.values;
                if vals.len == 0 || self.nd(self.list_at(vals, 0)).span.start < n.span.start {
                    self.st.push(self.p.txt("return;"));
                } else {
                    let v = self.list_at(vals, 0);
                    let vn = self.nd(v);
                    self.st.push(self.p.txt("return "));
                    if vn.kind == NodeKind::NODE_TUPLE && self.nd(self.list_at(vn.as_data.array_literal.elements, 0)).span.start == vn.span.start {
                        let es = vn.as_data.array_literal.elements;
                        for i in 0..es.len {
                            if i > 0 {
                                self.st.push(self.p.txt(", "));
                            }
                            self.st.push(self.b_expr(self.list_at(es, i)));
                        }
                    } else {
                        self.st.push(self.b_expr(v));
                    }
                    self.st.push(self.p.txt(";"));
                }
            },
            NODE_BREAK | NODE_CONTINUE => {
                if n.kind == NodeKind::NODE_BREAK {
                    self.st.push(self.p.txt("break"));
                } else {
                    self.st.push(self.p.txt("continue"));
                }
                let f = n.as_data.flow;
                if f.label.end > f.label.start {
                    self.st.push(self.p.txt(" "));
                    self.st.push(self.span_doc(f.label));
                }
                if f.value != NODE_NONE {
                    self.st.push(self.p.txt(" "));
                    self.st.push(self.b_expr(f.value));
                }
                self.st.push(self.p.txt(";"));
            },
            NODE_ASM => {
                let d = self.ext(id).asm_stmt;
                self.st.push(self.p.txt("asm("));
                self.st.push(self.b_expr(d.template));
                if d.outputs.len != 0 || d.inputs.len != 0 || d.clobbers.len != 0 {
                    self.st.push(self.p.txt(" : "));
                    self.b_asm_operands(d.outputs);
                }
                if d.inputs.len != 0 || d.clobbers.len != 0 {
                    self.st.push(self.p.txt(" : "));
                    self.b_asm_operands(d.inputs);
                }
                if d.clobbers.len != 0 {
                    self.st.push(self.p.txt(" : "));
                    for k in 0..d.clobbers.len {
                        if k != 0 {
                            self.st.push(self.p.txt(", "));
                        }
                        self.st.push(self.b_expr(self.list_at(d.clobbers, k)));
                    }
                }
                self.st.push(self.p.txt(");"));
            },
            NODE_DEFER => {
                let dm = n.as_data.single.mode;
                if dm == DEFER_OK {
                    self.st.push(self.p.txt("defer(ok) "));
                } else if dm == DEFER_ERR {
                    self.st.push(self.p.txt("defer(err) "));
                } else {
                    self.st.push(self.p.txt("defer "));
                }
                self.st.push(self.b_expr(n.as_data.single.value));
                if self.nd(n.as_data.single.value).kind != NodeKind::NODE_BLOCK {
                    self.st.push(self.p.txt(";"));
                }
            },
            NODE_LAUNCH => {
                let inner = n.as_data.single.value;
                self.st.push(self.p.txt("launch "));
                self.st.push(self.b_expr(self.list_at(self.nd(inner).as_data.call.args, 0)));
                self.st.push(self.p.txt(";"));
            },
            NODE_SELECT => {
                self.st.push(self.b_select(id));
            },
            NODE_IF => {
                self.st.push(self.b_if(id));
            },
            NODE_WHILE => {
                let w = n.as_while();
                if w.label.end > w.label.start {
                    self.st.push(self.span_doc(w.label));
                    self.st.push(self.p.txt(": "));
                }
                if w.is_do {
                    self.st.push(self.p.txt("do "));
                    self.st.push(self.b_block(w.body));
                    self.st.push(self.p.txt(" while "));
                    self.st.push(self.b_expr(w.condition));
                    self.st.push(self.p.txt(";"));
                } else if w.condition == NODE_NONE && self.nd(w.body).span.start == n.span.start {
                    let ms = self.list_at(self.nd(w.body).as_data.block.statements, 0);
                    self.st.push(self.b_let_head("while let ", self.nd(ms).as_data.single.value));
                } else if w.condition == NODE_NONE {
                    self.st.push(self.p.txt("loop"));
                    if !self.b_contracts(id, true) {
                        self.st.push(self.p.txt(" "));
                    }
                    self.st.push(self.b_block(w.body));
                } else {
                    self.st.push(self.p.txt("while "));
                    self.st.push(self.b_cond(w.condition));
                    if !self.b_contracts(id, true) {
                        self.st.push(self.p.txt(" "));
                    }
                    self.st.push(self.b_block(w.body));
                }
            },
            NODE_FOR | NODE_INLINE_FOR => {
                let f = self.ext_for(id);
                if f.label.end > f.label.start {
                    self.st.push(self.span_doc(f.label));
                    self.st.push(self.p.txt(": "));
                }
                if n.kind == NodeKind::NODE_INLINE_FOR {
                    self.st.push(self.p.txt("inline "));
                }
                self.st.push(self.p.txt("for "));
                self.st.push(self.node_text(f.binding));
                self.st.push(self.p.txt(" in "));
                self.st.push(self.b_cond(f.iterable));
                if !self.b_contracts(id, true) {
                    self.st.push(self.p.txt(" "));
                }
                self.st.push(self.b_block(f.body));
            },
            NODE_PARALLEL_FOR => {
                let f = self.ext_for(id);
                self.st.push(self.p.txt("parallel for "));
                self.st.push(self.node_text(f.binding));
                self.st.push(self.p.txt(" in "));
                self.st.push(self.b_cond(f.iterable));
                self.st.push(self.p.txt(" "));
                self.st.push(self.b_block(self.ext(f.body).closure.body));
            },
            NODE_EXPRESSION_STATEMENT => {
                self.st.push(self.b_expr(n.as_data.single.value));
                if n.as_single().semi {
                    self.st.push(self.p.txt(";"));
                }
            },
            NODE_BLOCK => {
                let (cs, ce) = self.ast.contracts_of(id);
                if ce > cs {
                    let c = *self.ast.contracts.at(cs as usize);
                    if c.kind == CT_CALC {
                        self.st.push(self.b_calc(id, c.expr));
                    } else {
                        self.st.push(self.p.txt("assert "));
                        self.st.push(self.b_cond(c.expr));
                        self.st.push(self.p.txt(" by "));
                        self.st.push(self.b_block(id));
                        self.st.push(self.p.txt(";"));
                    }
                } else {
                    self.st.push(self.b_block(id));
                }
            },
            NODE_CONST | NODE_STATIC_ASSERT => {
                self.st.push(self.b_item(id));
            },
            _ => {
                self.st.push(self.node_text(id));
                self.st.push(self.p.txt(";"));
            },
        }
        return self.cat(v);
    }

    fn b_if(self: &mut Self, id: NodeId) d::DocId {
        let n = self.nd(id);
        let f = n.as_data.if_stmt;
        let v = self.st.len();
        self.st.push(self.p.txt("if "));
        self.st.push(self.b_cond(f.condition));
        self.st.push(self.p.txt(" "));
        self.st.push(self.b_block(f.then_branch));
        if f.else_branch != NODE_NONE {
            self.st.push(self.p.txt(" else "));
            self.st.push(self.b_else(f.else_branch));
        }
        return self.cat(v);
    }

    fn b_else(self: &mut Self, id: NodeId) d::DocId {
        let k = self.nd(id).kind;
        if k == NodeKind::NODE_IF {
            return self.b_if(id);
        }
        if k == NodeKind::NODE_MATCH {
            return self.b_if_let(id);
        }
        if k == NodeKind::NODE_EXPRESSION_STATEMENT {
            return self.b_if_let(self.nd(id).as_data.single.value);
        }
        return self.b_block(id);
    }

    // Reconstruct `if let` / `while let` from the parser's two-arm match desugaring.
    fn b_let_head(self: &mut Self, kw: str<'static>, mid: NodeId) d::DocId {
        let m = self.nd(mid).as_data.match_expr;
        let hit = self.nd(self.list_at(m.arms, 0)).as_data.match_arm;
        let v = self.st.len();
        self.st.push(self.p.txt(kw));
        self.st.push(self.b_pattern(hit.pattern));
        self.st.push(self.p.txt(" = "));
        self.st.push(self.b_cond(m.value));
        self.st.push(self.p.txt(" "));
        self.st.push(self.b_block(hit.body));
        return self.cat(v);
    }

    fn b_if_let(self: &mut Self, id: NodeId) d::DocId {
        let v = self.st.len();
        self.st.push(self.b_let_head("if let ", id));
        let miss = self.nd(self.list_at(self.nd(id).as_data.match_expr.arms, 1)).as_data.match_arm.body;
        let es = self.nd(miss).span;
        if es.end > es.start {
            self.st.push(self.p.txt(" else "));
            self.st.push(self.b_else(miss));
        }
        return self.cat(v);
    }

    fn b_match(self: &mut Self, id: NodeId) d::DocId {
        if self.stmt_starts_with(id, "if") {
            return self.b_if_let(id);
        }
        let n = self.nd(id);
        let m = n.as_data.match_expr;
        let v = self.st.len();
        if self.src.byte_at(n.span.start as usize) == b'm' {
            self.st.push(self.p.txt("match "));
        } else {
            self.st.push(self.p.txt("switch "));
        }
        self.st.push(self.b_cond(m.value));
        self.st.push(self.p.txt(" {"));
        self.b_vertical(m.arms, n.span, 0);
        self.st.push(self.p.txt("}"));
        return self.cat(v);
    }

    fn b_select(self: &mut Self, id: NodeId) d::DocId {
        let n = self.nd(id);
        let arms = n.as_data.block.statements;
        let v = self.st.len();
        self.st.push(self.p.txt("select {"));
        self.b_vertical(arms, n.span, 1);
        self.st.push(self.p.txt("}"));
        return self.cat(v);
    }

    fn b_select_arm(self: &mut Self, id: NodeId) d::DocId {
        let n = self.nd(id);
        let a = n.as_select_arm();
        let v = self.st.len();
        if a.binding != NODE_NONE {
            self.st.push(self.b_expr(self.nd(a.binding).as_data.let_stmt.name));
            self.st.push(self.p.txt(" = "));
        }
        switch a.kind {
            SELECT_RECV => {
                self.st.push(self.b_expr(a.op));
                self.st.push(self.p.txt(".recv()"));
            },
            SELECT_SEND => {
                self.st.push(self.b_expr(a.op));
                self.st.push(self.p.txt(".send("));
                self.st.push(self.b_expr(a.value));
                self.st.push(self.p.txt(")"));
            },
            SELECT_TIMEOUT => {
                self.st.push(self.p.txt("timeout("));
                self.st.push(self.b_expr(a.op));
                self.st.push(self.p.txt(")"));
            },
            SELECT_DEFAULT => {
                self.st.push(self.p.txt("default"));
            },
        }
        self.st.push(self.p.txt(" => "));
        self.st.push(self.b_block(a.body));
        return self.cat(v);
    }

    fn b_match_arm(self: &mut Self, id: NodeId) d::DocId {
        let n = self.nd(id);
        let a = n.as_data.match_arm;
        let v = self.st.len();
        self.st.push(self.b_pattern(a.pattern));
        if a.guard != NODE_NONE {
            self.st.push(self.p.txt(" if "));
            self.st.push(self.b_expr(a.guard));
        }
        self.st.push(self.p.txt(" => "));
        if self.is_block_node(a.body) {
            self.st.push(self.b_block(a.body));
        } else {
            self.st.push(self.b_expr(a.body));
        }
        self.st.push(self.p.txt(","));
        return self.cat(v);
    }

    fn b_quant_block(self: &mut Self, id: NodeId) d::DocId {
        let n = self.nd(id);
        let stmts = n.as_data.block.statements;
        if stmts.len == 1 {
            let sid = self.list_at(stmts, 0);
            let sn = self.nd(sid);
            if sn.kind == NodeKind::NODE_EXPRESSION_STATEMENT && !sn.as_single().semi && !self.gap_has_trivia(
                n.span.start + 1,
                sn.span.start,
            ) && !self.gap_has_trivia(sn.span.end, n.span.end - 1) {
                let v = self.st.len();
                self.st.push(self.p.txt("{"));
                let body = self.st.len();
                self.st.push(self.p.line());
                self.st.push(self.b_expr(sn.as_data.single.value));
                let ic = self.cat(body);
                self.st.push(self.p.indent(ic));
                self.st.push(self.p.line());
                self.st.push(self.p.txt("}"));
                let g = self.cat(v);
                return self.p.group(g);
            }
        }
        return self.b_block(id);
    }

    fn b_calc(self: &mut Self, id: NodeId, e0: NodeId) d::DocId {
        let n = self.nd(id);
        let stmts = n.as_data.block.statements;
        let v = self.st.len();
        self.st.push(self.p.txt("calc {"));
        let body = self.st.len();
        self.st.push(self.p.hardline());
        self.st.push(self.b_expr_prec(e0, 10));
        for i in 0..stmts.len {
            let sid = self.list_at(stmts, i);
            let (scs, sce) = self.ast.contracts_of(sid);
            if sce <= scs {
                continue;
            }
            let sc = *self.ast.contracts.at(scs as usize);
            let op = calc_step_op(sc.kind);
            let hint = calc_step_hint(sc.kind);
            let op_s: str<'static> = switch op {
                0 => "== ",
                1 => "<= ",
                2 => "< ",
                3 => ">= ",
                _ => "> ",
            };
            self.st.push(self.p.hardline());
            self.st.push(self.p.txt(op_s));
            self.st.push(self.b_expr_prec(sc.expr, 10));
            if hint == CALC_HINT_UNFOLD && sc.binder != NODE_NONE {
                self.st.push(self.p.txt(" by unfold("));
                self.st.push(self.b_expr_prec(sc.binder, 10));
                self.st.push(self.p.txt(")"));
            } else if hint == CALC_HINT_REWRITE {
                self.st.push(self.p.txt(" by rewrite("));
                let rws = self.nd(sid).as_data.block.statements;
                for j in 0..rws.len {
                    if j > 0 {
                        self.st.push(self.p.txt(", "));
                    }
                    let rs = self.list_at(rws, j);
                    self.st.push(self.b_expr(self.nd(rs).as_data.single.value));
                }
                self.st.push(self.p.txt(")"));
            } else if hint == CALC_HINT_BLOCK {
                self.st.push(self.p.txt(" by "));
                self.st.push(self.b_block(sid));
            }
            self.st.push(self.p.txt(";"));
        }
        let ic = self.cat(body);
        self.st.push(self.p.indent(ic));
        self.st.push(self.p.hardline());
        self.st.push(self.p.txt("}"));
        return self.cat(v);
    }

    fn b_block(self: &mut Self, id: NodeId) d::DocId {
        let n = self.nd(id);
        let stmts = n.as_data.block.statements;
        let v = self.st.len();
        self.st.push(self.p.txt("{"));
        let body = self.st.len();
        let mut prev_end = n.span.start + 1;
        let mut first = true;
        for i in 0..stmts.len {
            let sid = self.list_at(stmts, i);
            let ssp = self.nd(sid).span;
            if ssp.start < n.span.start {
                continue;
            }
            if first {
                self.st.push(self.p.hardline());
                self.emit_lead_list(prev_end, ssp.start);
                first = false;
            } else {
                self.emit_gap_vertical(prev_end, ssp.start);
            }
            self.st.push(self.b_stmt(sid));
            prev_end = ssp.end;
        }
        if !first {
            self.emit_tail_list(prev_end, n.span.end - 1);
            let ic = self.cat(body);
            self.st.push(self.p.indent(ic));
            self.st.push(self.p.hardline());
        } else {
            let tmark = self.trivia.len();
            let _ = self.scan_gap(prev_end, n.span.end - 1);
            let tend = self.trivia.len();
            if tend > tmark {
                let inner = self.st.len();
                for k in tmark..tend {
                    let sg = *self.trivia.at(k);
                    if sg.blank_before && k > tmark {
                        self.st.push(self.p.blankline());
                    } else {
                        self.st.push(self.p.hardline());
                    }
                    self.push_seg(&sg);
                }
                let ic = self.cat(inner);
                self.st.push(self.p.indent(ic));
                self.st.push(self.p.hardline());
            }
            self.trivia.truncate(tmark);
        }
        self.st.push(self.p.txt("}"));
        return self.cat(v);
    }

    fn comments_in(self: &Self, s: tok::Span) usize {
        let mut text = String::from_str(self.src.slice(s.start as usize, s.end as usize));
        let mut lx = lex::Lexer::new(&mut text, "");
        lx.keep_trivia = true;
        lx.scan_tokens();
        let toks = lx.take_tokens();
        let mut n: usize = 0;
        for i in 0..toks.len() {
            let k = toks.at(i).kind();
            if k == tt::TokenType::LineComment || k == tt::TokenType::BlockComment || k == tt::TokenType::DocLineComment || k == tt::TokenType::DocBlockComment {
                n += 1;
            }
        }
        return n;
    }

    const fn fmt_skipped(self: &Self, id: NodeId) bool {
        return self.skipped.binary_search(&id).is_ok();
    }

    // Lower top-level declaration AST node `id` (function, struct/union, enum, interface, extend,
    // type alias, const, static, import, or extern block) into a `DocId`, bypassing `@fmt.skip` owners.
    fn b_item(self: &mut Self, id: NodeId) d::DocId {
        if self.fmt_skipped(id) {
            self.emitted_trivia = self.emitted_trivia + self.comments_in(self.nd(id).span);
            return self.node_text(id);
        }
        let n = self.nd(id);
        let v = self.st.len();
        switch n.kind {
            NODE_FUNCTION => {
                let f = self.ext(id).function;
                if f.vis != VIS_PRIVATE {
                    self.st.push(self.p.txt(vis_text(f.vis)));
                }
                if f.is_unsafe() {
                    self.st.push(self.p.txt("unsafe "));
                }
                if f.is_const() {
                    self.st.push(self.p.txt("const "));
                }
                if f.is_spec() {
                    self.st.push(self.p.txt("spec "));
                }
                self.st.push(self.p.txt(pick(f.is_lemma(), "lemma ", "fn ")));
                if self.nd(f.name).kind == NodeKind::NODE_FIELD_NAME {
                    self.st.push(self.node_text(self.nd(f.name).as_data.single.value));
                    self.st.push(self.p.txt(".name"));
                } else {
                    self.st.push(self.node_text(f.name));
                }
                self.b_generics_lt(self.ast.lifetimes_of(id), f.generics);
                let ps = self.st.len();
                self.b_each(f.params, 3);
                if f.is_variadic() {
                    self.st.push(self.p.txt("..."));
                }
                let popen = if f.generics.len != 0 {
                    self.nd(self.list_at(f.generics, f.generics.len - 1)).span.end
                } else {
                    self.nd(f.name).span.end
                };
                let pclose = if f.params.len != 0 {
                    self.find_close(self.nd(self.list_at(f.params, f.params.len - 1)).span.end, n.span.end, b')')
                } else {
                    popen
                };
                if f.params.len != 0 && self.list_has_trivia(f.params, popen, pclose) {
                    self.st.truncate(ps);
                    let pu = self.st.len();
                    for pi in 0..f.params.len {
                        self.st.push(self.b_param(self.list_at(f.params, pi)));
                    }
                    self.st.push(self.b_comma_list_tr("(", pu, f.params, popen, pclose, ")", true));
                } else {
                    self.st.push(self.b_comma_list("(", ps, ")", true));
                }
                if f.named_returns.len > 0 {
                    self.st.push(self.p.txt(" "));
                    self.st.push(self.b_returns(f.named_returns));
                } else if f.returns.len > 0 {
                    self.st.push(self.p.txt(" "));
                    self.st.push(self.b_returns(f.returns));
                }
                if f.where_clause.len > 0 {
                    self.st.push(self.p.txt(" where "));
                    for i in 0..f.where_clause.len {
                        if i > 0 {
                            self.st.push(self.p.txt(", "));
                        }
                        let w = self.nd(self.list_at(f.where_clause, i)).as_data.where_predicate;
                        self.st.push(self.b_type(w.ty));
                        self.st.push(self.p.txt(": "));
                        self.b_bounds(w.bounds);
                    }
                }
                if f.body != NODE_NONE && !f.is_intrinsic() {
                    if !self.b_contracts(id, true) {
                        self.st.push(self.p.txt(" "));
                    }
                    self.st.push(self.b_block(f.body));
                } else {
                    let _ = self.b_contracts(id, false);
                    self.st.push(self.p.txt(";"));
                }
            },
            NODE_STRUCT | NODE_ENUM => {
                let a = self.ext_agg(id);
                let (ics, ice) = self.ast.contracts_of(id);
                if a.vis != VIS_PRIVATE {
                    self.st.push(self.p.txt(vis_text(a.vis)));
                }
                if n.kind == NodeKind::NODE_ENUM {
                    self.st.push(self.p.txt("enum "));
                } else if a.is_union {
                    self.st.push(self.p.txt("union "));
                } else {
                    self.st.push(self.p.txt("struct "));
                }
                self.st.push(self.node_text(a.name));
                self.b_generics_lt(self.ast.lifetimes_of(id), a.generics);
                if a.is_tuple {
                    let fz = self.st.len();
                    for i in 0..a.members.len {
                        self.st.push(self.b_type(self.list_at(a.members, i)));
                    }
                    self.st.push(self.b_comma_list("(", fz, ")", false));
                    self.st.push(self.p.txt(";"));
                } else if a.members.len == 0 && self.ast.ghosts_of(id).len == 0 && ics == ice {
                    if n.span.end > n.span.start && self.src.byte_at((n.span.end - 1) as usize) == b';' {
                        self.st.push(self.p.txt(";"));
                    } else {
                        self.st.push(self.p.txt(" {}"));
                    }
                } else {
                    if !self.b_contracts(id, true) {
                        self.st.push(self.p.txt(" "));
                    }
                    self.st.push(self.p.txt("{"));
                    let gs = self.ast.ghosts_of(id);
                    let what = if n.kind == NodeKind::NODE_ENUM {
                        2
                    } else {
                        3
                    };
                    if gs.len == 0 {
                        self.b_vertical(a.members, n.span, what);
                    } else {
                        let mut ids = Vector::<NodeId>::with_capacity((a.members.len + gs.len) as usize);
                        let (mut i, mut j) = (0u32, 0u32);
                        while i < a.members.len || j < gs.len {
                            let take_g = j < gs.len && (i >= a.members.len || self.nd(self.list_at(gs, j)).span.start < self.nd(
                                self.list_at(a.members, i),
                            ).span.start);
                            if take_g {
                                ids.push(self.list_at(gs, j));
                                j += 1;
                            } else {
                                ids.push(self.list_at(a.members, i));
                                i += 1;
                            }
                        }
                        self.b_vertical_ids(&ids, n.span, what);
                    }
                    self.st.push(self.p.txt("}"));
                }
            },
            NODE_INTERFACE => {
                let itf = self.ext(id).interface_def;
                if itf.vis != VIS_PRIVATE {
                    self.st.push(self.p.txt(vis_text(itf.vis)));
                }
                if itf.is_sealed != 0 {
                    self.st.push(self.p.txt("sealed "));
                }
                self.st.push(self.p.txt("interface "));
                self.st.push(self.node_text(itf.name));
                self.b_generics_lt(self.ast.lifetimes_of(id), itf.generics);
                if itf.bounds.len > 0 {
                    self.st.push(self.p.txt(": "));
                    self.b_bounds(itf.bounds);
                }
                self.st.push(self.p.txt(" "));
                self.st.push(self.b_item_body(itf.items, n.span));
            },
            NODE_EXTEND => {
                let e = self.ext_extend(id);
                if e.is_unsafe {
                    self.st.push(self.p.txt("unsafe "));
                }
                self.st.push(self.p.txt("extend"));
                self.b_generics_lt(self.ast.lifetimes_of(id), e.generics);
                self.st.push(self.p.txt(" "));
                self.st.push(self.b_type(e.target_type));
                if e.interface_type != NODE_NONE {
                    self.st.push(self.p.txt(" as "));
                    self.st.push(self.b_type(e.interface_type));
                }
                self.st.push(self.p.txt(" "));
                self.st.push(self.b_item_body(e.items, n.span));
            },
            NODE_TYPE_ALIAS => {
                let t = n.as_data.type_alias;
                if t.vis != VIS_PRIVATE {
                    self.st.push(self.p.txt(vis_text(t.vis)));
                }
                self.st.push(self.p.txt("type "));
                self.st.push(self.node_text(t.name));
                self.b_generics_lt(self.ast.lifetimes_of(id), t.generics);
                if t.ty != NODE_NONE {
                    self.st.push(self.p.txt(" = "));
                    self.st.push(self.b_type(t.ty));
                }
                self.st.push(self.p.txt(";"));
            },
            NODE_CONST => {
                let c = n.as_const_def();
                if c.vis != VIS_PRIVATE {
                    self.st.push(self.p.txt(vis_text(c.vis)));
                }
                if c.is_static_mut {
                    self.st.push(self.p.txt("static mut "));
                } else {
                    self.st.push(self.p.txt("const "));
                }
                self.st.push(self.node_text(c.name));
                if c.ty != NODE_NONE {
                    self.st.push(self.p.txt(": "));
                    self.st.push(self.b_type(c.ty));
                }
                if c.value != NODE_NONE {
                    self.st.push(self.p.txt(" = "));
                    self.st.push(self.b_expr(c.value));
                }
                let _ = self.b_contracts(id, false);
                self.st.push(self.p.txt(";"));
            },
            NODE_STATIC_ASSERT => {
                self.st.push(self.p.txt("static_assert("));
                self.st.push(self.b_expr(n.as_data.binary.left));
                if n.as_data.binary.right != NODE_NONE {
                    self.st.push(self.p.txt(", "));
                    self.st.push(self.b_expr(n.as_data.binary.right));
                }
                self.st.push(self.p.txt(");"));
            },
            NODE_EXTERN_BLOCK => {
                let e = n.as_data.extern_block;
                self.st.push(self.p.txt("extern "));
                if e.abi != NODE_NONE {
                    self.st.push(self.node_text(e.abi));
                    self.st.push(self.p.txt(" "));
                }
                if e.header != NODE_NONE {
                    self.st.push(self.node_text(e.header));
                    self.st.push(self.p.txt(" "));
                }
                self.st.push(self.b_item_body(e.items, n.span));
            },
            NODE_IMPORT => {
                let im = n.as_import();
                self.st.push(self.p.txt("import "));
                for i in 0..im.path.len {
                    if i > 0 {
                        self.st.push(self.p.txt("::"));
                    }
                    let __h = self.list_at(im.path, i);
                    self.st.push(self.node_text(__h));
                }
                if im.glob {
                    self.st.push(self.p.txt(" as *"));
                } else if im.alias != NODE_NONE {
                    self.st.push(self.p.txt(" as "));
                    self.st.push(self.node_text(im.alias));
                }
                self.st.push(self.p.txt(";"));
            },
            NODE_FIELD_FOR => {
                self.st.push(self.b_field_for(id, 2));
            },
            NODE_FIELD_IF => {
                self.st.push(self.b_field_if(id, 2));
            },
            _ => {
                self.st.push(self.node_text(id));
            },
        }
        return self.cat(v);
    }

    fn b_field_block(self: &mut Self, blk: NodeId, mode: u8) d::DocId {
        let v = self.st.len();
        let outer = self.nd(blk).span;
        let stmts = self.nd(blk).as_data.block.statements;
        if stmts.len == 0 {
            self.st.push(self.p.txt("{}"));
            return self.cat(v);
        }
        self.st.push(self.p.txt("{"));
        let inner = self.st.len();
        let mut prev_end = 0u32;
        for i in 0..stmts.len {
            let sid = self.list_at(stmts, i);
            let sp = self.nd(sid).span;
            if i == 0 {
                self.st.push(self.p.hardline());
                let floor = self.item_gap_floor(outer.start, sp.start);
                self.emit_lead_list(floor, sp.start);
            } else {
                self.emit_gap_vertical(prev_end, sp.start);
            }
            let sk = self.nd(sid).kind;
            if mode == 1 {
                self.st.push(self.b_expr(sid));
                if sk == NodeKind::NODE_FIELD_INITIALIZER {
                    self.st.push(self.p.txt(","));
                }
            } else if mode == 2 {
                self.st.push(self.b_item(sid));
            } else {
                self.st.push(self.b_field(sid));
                if sk == NodeKind::NODE_FIELD {
                    self.st.push(self.p.txt(","));
                }
            }
            prev_end = sp.end;
        }
        if outer.end > 0 {
            self.emit_tail_list(prev_end, outer.end - 1);
        }
        let ic = self.cat(inner);
        self.st.push(self.p.indent(ic));
        self.st.push(self.p.hardline());
        self.st.push(self.p.txt("}"));
        return self.cat(v);
    }

    fn b_field_for(self: &mut Self, id: NodeId, mode: u8) d::DocId {
        let fd = self.ext_for(id);
        let v = self.st.len();
        self.st.push(self.p.txt("inline for "));
        self.st.push(self.node_text(fd.binding));
        self.st.push(self.p.txt(" in "));
        self.st.push(self.b_expr(fd.iterable));
        self.st.push(self.p.txt(" "));
        self.st.push(self.b_field_block(fd.body, mode));
        return self.cat(v);
    }

    fn b_field_if(self: &mut Self, id: NodeId, mode: u8) d::DocId {
        let ifs = self.nd(id).as_data.if_stmt;
        let v = self.st.len();
        self.st.push(self.p.txt("if "));
        self.st.push(self.b_expr(ifs.condition));
        self.st.push(self.p.txt(" "));
        self.st.push(self.b_field_block(ifs.then_branch, mode));
        if ifs.else_branch != NODE_NONE {
            self.st.push(self.p.txt(" else "));
            if self.nd(ifs.else_branch).kind == NodeKind::NODE_FIELD_IF {
                self.st.push(self.b_field_if(ifs.else_branch, mode));
            } else {
                self.st.push(self.b_field_block(ifs.else_branch, mode));
            }
        }
        return self.cat(v);
    }

    fn b_field(self: &mut Self, id: NodeId) d::DocId {
        let nk = self.nd(id).kind;
        if nk == NodeKind::NODE_FIELD_FOR {
            return self.b_field_for(id, 0);
        }
        if nk == NodeKind::NODE_FIELD_IF {
            return self.b_field_if(id, 0);
        }
        let f = self.nd(id).as_data.field;
        let v = self.st.len();
        if f.vis != VIS_PRIVATE {
            self.st.push(self.p.txt(vis_text(f.vis)));
        }
        if self.ast.is_ghost_field(id) {
            self.st.push(self.p.txt("ghost "));
        }
        if self.nd(f.name).kind == NodeKind::NODE_FIELD_NAME {
            self.st.push(self.node_text(self.nd(f.name).as_data.single.value));
            self.st.push(self.p.txt(".name"));
        } else {
            self.st.push(self.node_text(f.name));
        }
        self.st.push(self.p.txt(": "));
        self.st.push(self.b_type(f.ty));
        return self.cat(v);
    }

    fn b_variant(self: &mut Self, id: NodeId) d::DocId {
        let va = self.nd(id).as_variant();
        let v = self.st.len();
        self.st.push(self.node_text(va.name));
        if va.payload.len > 0 {
            if va.struct_payload {
                self.st.push(self.p.txt(" { "));
                for i in 0..va.payload.len {
                    if i > 0 {
                        self.st.push(self.p.txt(", "));
                    }
                    let __h = self.list_at(va.payload, i);
                    self.st.push(self.b_field(__h));
                }
                self.st.push(self.p.txt(" }"));
            } else {
                let pz = self.st.len();
                self.b_each(va.payload, 1);
                self.st.push(self.b_comma_list("(", pz, ")", false));
            }
        }
        if va.value != NODE_NONE {
            self.st.push(self.p.txt(" = "));
            self.st.push(self.b_expr(va.value));
        }
        return self.cat(v);
    }

    fn b_item_body(self: &mut Self, items: NodeList, outer: tok::Span) d::DocId {
        let v = self.st.len();
        if items.len == 0 {
            self.st.push(self.p.txt("{}"));
            return self.cat(v);
        }
        self.st.push(self.p.txt("{"));
        self.b_vertical(items, outer, 4);
        self.st.push(self.p.txt("}"));
        return self.cat(v);
    }

    fn b_vertical(self: &mut Self, l: NodeList, outer: tok::Span, what: i32) {
        if l.len == 0 {
            return;
        }
        let a = self.ast;
        self.b_vertical_ids(a.list(l), outer, what);
    }

    fn b_vertical_ids(self: &mut Self, ids: []NodeId, outer: tok::Span, what: i32) {
        if ids.len() == 0 {
            return;
        }
        let body = self.st.len();
        let mut prev_end = 0u32;
        for i in 0..ids.len() {
            let id = ids[i];
            let sp = self.nd(id).span;
            if i == 0 {
                self.st.push(self.p.hardline());
                let floor = self.item_gap_floor(outer.start, sp.start);
                self.emit_lead_list(floor, sp.start);
            } else {
                self.emit_gap_vertical(prev_end, sp.start);
            }
            let doc = if what == 0 {
                self.b_match_arm(id)
            } else if what == 1 {
                self.b_select_arm(id)
            } else if what == 2 {
                self.b_variant(id)
            } else if what == 3 {
                self.b_field(id)
            } else {
                self.b_item(id)
            };
            self.st.push(doc);
            if what == 2 || what == 3 && self.nd(id).kind == NodeKind::NODE_FIELD {
                self.st.push(self.p.txt(","));
            }
            prev_end = sp.end;
        }
        self.emit_tail_list(prev_end, outer.end - 1);
        let ic = self.cat(body);
        self.st.push(self.p.indent(ic));
        self.st.push(self.p.hardline());
    }

    // Scan forward skipping comment interiors so a `{` inside a leading comment cannot truncate trivia.
    const fn item_gap_floor(self: &Self, from: u32, to: u32) u32 {
        let c = self.find_close(from, to, b'{');
        if c == from && (from >= to || self.src.byte_at(from as usize) != b'{') {
            return from;
        }
        return c + 1;
    }
}
