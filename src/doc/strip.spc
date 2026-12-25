// Lexer-based comment inventory and comment stripper for Super-C source files.
// Scans via `lexer::lexer::Lexer` with `keep_trivia = true` so comment-like sequences inside
// string, char, and matchertext literals are never misclassified or corrupted.
import doc::extract as dex;
import driver::util as dutil;
import lexer::lexer as lex;
import lexer::token as tok;
import lexer::token_type as ltt;
import module::loader as loader;
import stdio;

/// Plain `//` line comment.
pub(package) const COMMENT_LINE: u8 = 0;
/// Plain `/* ... */` block comment.
pub(package) const COMMENT_BLOCK: u8 = 1;
/// Doc `///` line comment.
pub(package) const COMMENT_DOC_LINE: u8 = 2;
/// Doc `/** ... */` block comment.
pub(package) const COMMENT_DOC_BLOCK: u8 = 3;

/// Leading comment block at the top of the file.
pub(package) const PLACE_MODULE_HEADER: u8 = 0;
/// Comment directly above a declaration or trailing on a declaration line.
pub(package) const PLACE_DECL: u8 = 1;
/// Comment inside a body or standalone inline note.
pub(package) const PLACE_INLINE: u8 = 2;

/// One comment token discovered in a source file.
pub(package) struct CommentRecord {
    pub(package) file: String,
    pub(package) line: u32,
    pub(package) col: u32,
    pub(package) start: u32,
    pub(package) end: u32,
    pub(package) kind: u8,
    pub(package) placement: u8,
    pub(package) maybe_excuse: bool,
    pub(package) text: String,
}

const fn is_comment_tok(k: ltt::TokenType) bool {
    return k == ltt::TokenType::LineComment || k == ltt::TokenType::BlockComment || k == ltt::TokenType::DocLineComment || k == ltt::TokenType::DocBlockComment;
}

const fn comment_kind_of(k: ltt::TokenType) u8 {
    return switch k {
        LineComment => COMMENT_LINE,
        BlockComment => COMMENT_BLOCK,
        DocLineComment => COMMENT_DOC_LINE,
        DocBlockComment => COMMENT_DOC_BLOCK,
        _ => COMMENT_LINE,
    };
}

const fn kind_name(kind: u8) str<'static> {
    return if kind == COMMENT_LINE {
        "line"
    } else if kind == COMMENT_BLOCK {
        "block"
    } else if kind == COMMENT_DOC_LINE {
        "doc_line"
    } else {
        "doc_block"
    };
}

const fn placement_name(p: u8) str<'static> {
    return if p == PLACE_MODULE_HEADER {
        "module_header"
    } else if p == PLACE_DECL {
        "decl"
    } else {
        "inline"
    };
}

const fn ascii_lower(b: u8) u8 {
    if b >= b'A' && b <= b'Z' {
        return b + 32;
    }
    return b;
}

const fn contains_ascii_ci(hay: str, needle: str) bool {
    if needle.len() == 0 {
        return true;
    }
    if hay.len() < needle.len() {
        return false;
    }
    let lim = hay.len() - needle.len() + 1;
    for i in 0..lim {
        let mut ok = true;
        for j in 0..needle.len() {
            if ascii_lower(hay[i + j]) != needle[j] {
                ok = false;
                break;
            }
        }
        if ok {
            return true;
        }
    }
    return false;
}

// Heuristic excuse/workaround markers used for Wave 2 comment triage.
const fn is_maybe_excuse(text: str) bool {
    let markers: [str<'static>; 13] = [
        "hack",
        "workaround",
        "todo",
        "fixme",
        "xxx",
        "kludge",
        "temporary",
        "for now",
        "bandaid",
        "band-aid",
        "ugly",
        "gross",
        "quick fix",
    ];
    for i in 0..13usize {
        if contains_ascii_ci(text, markers[i]) {
            return true;
        }
    }
    return false;
}

const fn is_decl_start_tok(k: ltt::TokenType, text: str) bool {
    return switch k {
        Pub | Fn | Struct | Union | Enum | Interface | Type | Const | Static | Extern | Extend | Unsafe => true,
        Identifier => text == "sealed" || text == "spec" || text == "lemma" || text == "ghost",
        _ => false,
    };
}

const fn is_item_container_tok(k: ltt::TokenType) bool {
    return k == ltt::TokenType::Struct || k == ltt::TokenType::Union || k == ltt::TokenType::Enum || k == ltt::TokenType::Interface || k == ltt::TokenType::Extend || k == ltt::TokenType::Extern;
}

fn lex_with_trivia(src: str, file: str) Vector<tok::Token> {
    let mut buf = String::from_str(src);
    let mut lx = lex::Lexer::new(&mut buf, file);
    lx.keep_trivia = true;
    lx.scan_tokens();
    return lx.take_tokens();
}

// Compute the end byte offset of the leading module header block.
fn module_header_end(src: str, toks: &Vector<tok::Token>) u32 {
    let hdr = dex::extract_module_header(src);
    if hdr.kind != dex::DOC_NONE {
        return hdr.end;
    }
    // Also recognize a leading block comment at top of file before any code token.
    if toks.len() > 0 {
        let t = *toks.at(0);
        let k = t.kind();
        if k == ltt::TokenType::BlockComment || k == ltt::TokenType::DocBlockComment {
            let mut only_ws = true;
            for i in 0..t.start() as usize {
                let b = src[i];
                if b != b' ' && b != b'\t' && b != b'\r' && b != b'\n' {
                    only_ws = false;
                    break;
                }
            }
            if only_ws {
                return t.end();
            }
        }
    }
    return 0;
}

// Count newlines in `src[from..to]` and return (lines_added, last_line_start).
const fn advance_pos(src: str, from: usize, to: usize, cur_line: u32, cur_ls: usize) (u32, usize) {
    let mut line = cur_line;
    let mut ls = cur_ls;
    let end = if to > src.len() {
        src.len()
    } else {
        to
    };
    let mut i = from;
    while i < end {
        if src[i] == b'\n' {
            line += 1;
            ls = i + 1;
        }
        i += 1;
    }
    return line, ls;
}

// True when `[a, b)` contains a blank line (at least two line feeds).
const fn has_blank_line_between(src: str, a: usize, b: usize) bool {
    let end = if b > src.len() {
        src.len()
    } else {
        b
    };
    let mut nl: u32 = 0;
    let mut i = a;
    while i < end {
        if src[i] == b'\n' {
            nl += 1;
            if nl >= 2 {
                return true;
            }
        }
        i += 1;
    }
    return false;
}

// True when `[a, b)` contains no newline byte.
const fn same_line_between(src: str, a: usize, b: usize) bool {
    let end = if b > src.len() {
        src.len()
    } else {
        b
    };
    let mut i = a;
    while i < end {
        if src[i] == b'\n' {
            return false;
        }
        i += 1;
    }
    return true;
}

// Skip contiguous `@attr(...)` tokens starting at `idx`, returning the index after the attributes.
const fn skip_attrs(toks: &Vector<tok::Token>, idx: usize) usize {
    let mut j = idx;
    while j < toks.len() && toks.at(j).kind() == ltt::TokenType::At {
        j += 1;
        if j < toks.len() && toks.at(j).kind() == ltt::TokenType::Identifier {
            j += 1;
        }
        if j < toks.len() && toks.at(j).kind() == ltt::TokenType::LeftParen {
            let mut depth: i32 = 0;
            while j < toks.len() {
                let k = toks.at(j).kind();
                j += 1;
                if k == ltt::TokenType::LeftParen {
                    depth += 1;
                } else if k == ltt::TokenType::RightParen {
                    depth -= 1;
                    if depth <= 0 {
                        break;
                    }
                }
            }
        }
    }
    return j;
}

// Classify whether comment token `idx` sits directly above a declaration (or member) or trails one.
const fn classify_placement(
    src: str,
    toks: &Vector<tok::Token>,
    idx: usize,
    hdr_end: u32,
    in_decl_scope: bool,
    prev_code_end: usize,
    prev_line_starts_decl: bool,
) u8 {
    let t = *toks.at(idx);
    if hdr_end > 0 && t.end() <= hdr_end {
        return PLACE_MODULE_HEADER;
    }
    // Trailing comment on the same line as preceding code.
    if prev_code_end > 0 && same_line_between(src, prev_code_end, t.start() as usize) {
        if in_decl_scope && prev_line_starts_decl {
            return PLACE_DECL;
        }
        return PLACE_INLINE;
    }
    if !in_decl_scope {
        return PLACE_INLINE;
    }
    // Own-line comment in a declaration scope: scan forward across contiguous comments and `@attr`s.
    let mut cur_end = t.end() as usize;
    let mut j = idx + 1;
    while j < toks.len() {
        let nt = *toks.at(j);
        let nk = nt.kind();
        if nk == ltt::TokenType::Eof {
            return PLACE_INLINE;
        }
        if has_blank_line_between(src, cur_end, nt.start() as usize) {
            return PLACE_INLINE;
        }
        if is_comment_tok(nk) {
            cur_end = nt.end() as usize;
            j += 1;
            continue;
        }
        if nk == ltt::TokenType::At {
            let after = skip_attrs(toks, j);
            if after > j {
                cur_end = toks.at(after - 1).end() as usize;
                j = after;
                continue;
            }
        }
        let ntext = src.slice(nt.start() as usize, nt.end() as usize);
        if is_decl_start_tok(nk, ntext) {
            return PLACE_DECL;
        }
        // Struct field or enum variant inside an aggregate declaration scope.
        if nk == ltt::TokenType::Identifier {
            if j + 1 < toks.len() {
                let k2 = toks.at(j + 1).kind();
                if k2 == ltt::TokenType::Colon || k2 == ltt::TokenType::Comma || k2 == ltt::TokenType::LeftParen || k2 == ltt::TokenType::LeftBrace || k2 == ltt::TokenType::Equal {
                    return PLACE_DECL;
                }
            }
        }
        return PLACE_INLINE;
    }
    return PLACE_INLINE;
}

/// Inventory every comment token in `src` (associated with `file`), recording exact source spans,
/// comment kind, placement, and heuristic excuse flags.
pub(package) fn inventory_source(file: str, src: str) Vector<CommentRecord> {
    let mut out = Vector::<CommentRecord>::new();
    let toks = lex_with_trivia(src, file);
    let hdr_end = module_header_end(src, &toks);

    // Track brace nesting: 0 = top-level (decl scope), 1 = item container body, 2 = function/expr body.
    let mut brace_stack = Vector::<u8>::new();
    let mut pending_container = false;
    let mut pending_fn_body = false;

    let mut cur_off: usize = 0;
    let mut cur_line: u32 = 1;
    let mut cur_ls: usize = 0;

    let mut prev_code_end: usize = 0;
    let mut prev_code_line: u32 = 0;
    let mut prev_line_starts_decl = false;

    for i in 0..toks.len() {
        let t = *toks.at(i);
        let k = t.kind();
        if k == ltt::TokenType::Eof {
            break;
        }
        let ts = t.start() as usize;
        let te = t.end() as usize;
        let (nl, nls) = advance_pos(src, cur_off, ts, cur_line, cur_ls);
        cur_line = nl;
        cur_ls = nls;
        cur_off = ts;

        let in_decl_scope = if brace_stack.len() == 0 {
            true
        } else {
            *brace_stack.at(brace_stack.len() - 1) == 1
        };

        if is_comment_tok(k) {
            let text = src.slice(ts, te);
            let col = (ts - cur_ls) as u32 + 1;
            let place = classify_placement(src, &toks, i, hdr_end, in_decl_scope, prev_code_end, prev_line_starts_decl);
            out.push(
                CommentRecord {
                    file: String::from_str(file),
                    line: cur_line,
                    col: col,
                    start: t.start(),
                    end: t.end(),
                    kind: comment_kind_of(k),
                    placement: place,
                    maybe_excuse: is_maybe_excuse(text),
                    text: String::from_str(text),
                },
            );
            continue;
        }

        let txt = src.slice(ts, te);
        if cur_line != prev_code_line {
            prev_code_line = cur_line;
            if in_decl_scope {
                prev_line_starts_decl = is_decl_start_tok(k, txt) || k == ltt::TokenType::At || k == ltt::TokenType::Identifier && brace_stack.len() > 0;
            } else {
                prev_line_starts_decl = false;
            }
        }
        prev_code_end = te;

        if k == ltt::TokenType::Fn {
            pending_fn_body = true;
            pending_container = false;
        } else if is_item_container_tok(k) && !pending_fn_body {
            pending_container = true;
        } else if k == ltt::TokenType::Semicolon {
            pending_container = false;
            pending_fn_body = false;
        } else if k == ltt::TokenType::LeftBrace {
            let scope_tag: u8 = if in_decl_scope && pending_container && !pending_fn_body {
                1
            } else {
                2
            };
            brace_stack.push(scope_tag);
            pending_container = false;
            pending_fn_body = false;
        } else if k == ltt::TokenType::RightBrace {
            if brace_stack.len() > 0 {
                let _ = brace_stack.pop();
            }
        }
    }
    return out;
}

const fn hex_digit(v: u8) u8 {
    return if v < 10 {
        b'0' + v
    } else {
        b'a' + (v - 10)
    };
}

fn push_json_escaped(out: &mut String, s: str) {
    out.push_byte(b'"');
    for i in 0..s.len() {
        let b = s[i];
        if b == b'"' {
            out.push_str("\\\"");
        } else if b == b'\\' {
            out.push_str("\\\\");
        } else if b == 8 {
            out.push_str("\\b");
        } else if b == 12 {
            out.push_str("\\f");
        } else if b == b'\n' {
            out.push_str("\\n");
        } else if b == b'\r' {
            out.push_str("\\r");
        } else if b == b'\t' {
            out.push_str("\\t");
        } else if b < 0x20 {
            out.push_str("\\u00");
            out.push_byte(hex_digit(b >> 4));
            out.push_byte(hex_digit(b & 0x0f));
        } else {
            out.push_byte(b);
        }
    }
    out.push_byte(b'"');
}

/// Format comment records as deterministic newline-delimited JSON (JSONL).
pub(package) fn format_inventory_jsonl(records: &Vector<CommentRecord>) String {
    let mut out = String::new();
    for i in 0..records.len() {
        let r = records.at(i);
        out.push_str("{\"file\":");
        push_json_escaped(&mut out, &r.file);
        out.format_into(",\"line\":{},\"col\":{},\"start\":{},\"end\":{},\"kind\":", r.line, r.col, r.start, r.end);
        push_json_escaped(&mut out, kind_name(r.kind));
        out.push_str(",\"placement\":");
        push_json_escaped(&mut out, placement_name(r.placement));
        out.push_str(",\"maybe_excuse\":");
        out.push_str(
            if r.maybe_excuse {
                "true"
            } else {
                "false"
            },
        );
        out.push_str(",\"text\":");
        push_json_escaped(&mut out, &r.text);
        out.push_str("}\n");
    }
    return out;
}

const fn is_non_fusing_delim(b: u8) bool {
    return b == b'(' || b == b')' || b == b'[' || b == b']' || b == b'{' || b == b'}' || b == b';' || b == b',' || b == b'.';
}

// Count blank lines strictly between `prev_end`'s line and `next_start`'s line, ignoring lines
// that belong to any stripped comment token in `toks[strip_from..strip_to)`.
const fn has_genuine_blank_line(
    src: str,
    toks: &Vector<tok::Token>,
    strip_from: usize,
    strip_to: usize,
    prev_end: usize,
    next_start: usize,
) bool {
    // Advance past the end of `prev_end`'s line.
    let mut p = prev_end;
    while p < next_start && src[p] != b'\n' {
        p += 1;
    }
    if p < next_start {
        p += 1;
    }
    // Find the start of `next_start`'s line.
    let mut next_ls = next_start;
    while next_ls > p && src[next_ls - 1] != b'\n' {
        next_ls -= 1;
    }
    let mut si = strip_from;
    while p < next_ls {
        let ls = p;
        let mut le = p;
        while le < next_ls && src[le] != b'\n' {
            le += 1;
        }
        let next_p = if le < next_ls {
            le + 1
        } else {
            le
        };
        // Check whether any stripped comment overlaps [ls, le].
        while si < strip_to && toks.at(si).end() as usize <= ls {
            si += 1;
        }
        let overlaps_comment = si < strip_to && toks.at(si).start() as usize <= le;
        if !overlaps_comment {
            let mut all_ws = true;
            for k in ls..le {
                let b = src[k];
                if b != b' ' && b != b'\t' && b != b'\r' {
                    all_ws = false;
                    break;
                }
            }
            if all_ws {
                return true;
            }
        }
        p = next_p;
    }
    return false;
}

// Leading horizontal indentation on `next_start`'s line before any stripped comment or token.
const fn next_line_indent(src: str, next_start: usize, first_strip_on_line: usize) str {
    let mut ls = next_start;
    while ls > 0 && src[ls - 1] != b'\n' {
        ls -= 1;
    }
    let lim = if first_strip_on_line >= ls && first_strip_on_line < next_start {
        first_strip_on_line
    } else {
        next_start
    };
    let mut i = ls;
    while i < lim && (src[i] == b' ' || src[i] == b'\t') {
        i += 1;
    }
    return src.slice(ls, i);
}

// Emit the gap [prev_end, next_start) when it contains stripped comments in toks[strip_from..strip_to).
fn emit_stripped_gap(
    out: &mut String,
    src: str,
    toks: &Vector<tok::Token>,
    strip_from: usize,
    strip_to: usize,
    prev_end: usize,
    next_start: usize,
    has_prev: bool,
    has_next: bool,
) {
    let has_nl = !same_line_between(src, prev_end, next_start);
    if !has_nl {
        if !has_prev || !has_next {
            return;
        }
        // Inline comment(s) between two kept tokens on the same line.
        let first_s = toks.at(strip_from).start() as usize;
        let last_e = toks.at(strip_to - 1).end() as usize;
        let had_ws = first_s > prev_end || last_e < next_start;
        let prev_b = src[prev_end - 1];
        let next_b = src[next_start];
        if had_ws || !is_non_fusing_delim(prev_b) && !is_non_fusing_delim(next_b) {
            out.push_byte(b' ');
        }
        return;
    }

    // Gap spans at least one line break.
    if has_prev {
        out.push_byte(b'\n');
    }
    if has_prev && has_next && has_genuine_blank_line(src, toks, strip_from, strip_to, prev_end, next_start) {
        out.push_byte(b'\n');
    }
    if has_next {
        let mut next_ls = next_start;
        while next_ls > prev_end && src[next_ls - 1] != b'\n' {
            next_ls -= 1;
        }
        let mut first_on_line = next_start;
        for si in strip_from..strip_to {
            let ss = toks.at(si).start() as usize;
            if ss >= next_ls && ss < first_on_line {
                first_on_line = ss;
                break;
            }
        }
        out.push_str(next_line_indent(src, next_start, first_on_line));
    }
}

/// Remove targeted comments from `src` while preserving all code tokens, strings, char literals,
/// matchertext literals, and formatting structure.
pub(package) fn strip_source(src: str, keep_triple: bool, keep_module_header: bool) String {
    let toks = lex_with_trivia(src, "<strip>");
    let hdr_end = module_header_end(src, &toks);
    let mut out = String::with_capacity(src.len());

    let mut prev_end: usize = 0;
    let mut has_prev = false;
    let mut strip_from: usize = 0;
    let mut strip_count: usize = 0;

    for i in 0..toks.len() {
        let t = *toks.at(i);
        let k = t.kind();
        if k == ltt::TokenType::Eof {
            break;
        }
        let mut should_strip = false;
        if is_comment_tok(k) {
            let in_hdr = keep_module_header && hdr_end > 0 && t.end() <= hdr_end;
            let is_doc = k == ltt::TokenType::DocLineComment || k == ltt::TokenType::DocBlockComment;
            should_strip = !in_hdr && !(keep_triple && is_doc);
        }
        if should_strip {
            if strip_count == 0 {
                strip_from = i;
            }
            strip_count += 1;
            continue;
        }

        let ts = t.start() as usize;
        let te = t.end() as usize;
        if strip_count == 0 {
            out.push_str(src.slice(prev_end, ts));
        } else {
            emit_stripped_gap(&mut out, src, &toks, strip_from, strip_from + strip_count, prev_end, ts, has_prev, true);
            strip_count = 0;
        }
        out.push_str(src.slice(ts, te));
        prev_end = te;
        has_prev = true;
    }

    // Trailing gap after the last kept token to EOF.
    if strip_count == 0 {
        out.push_str(src.slice(prev_end, src.len()));
    } else {
        emit_stripped_gap(
            &mut out,
            src,
            &toks,
            strip_from,
            strip_from + strip_count,
            prev_end,
            src.len(),
            has_prev,
            false,
        );
    }
    return out;
}

fn write_stdout(s: str) {
    if s.len() != 0 {
        let _ = unsafe stdio::fwrite(s.ptr(), 1, s.len(), stdio::stdout());
    }
}

/// CLI entrypoint for comment inventory (`mode_strip = false`) and comment stripping (`mode_strip = true`).
/// Returns 0 on success and 1 on any I/O failure.
pub(package) fn run_comment_tool(
    files: &Vector<String>,
    mode_strip: bool,
    write_in_place: bool,
    keep_triple: bool,
    keep_module_header: bool,
    excuses_only: bool,
) i32 {
    let mut exit_code: i32 = 0;
    if !mode_strip {
        let mut all = Vector::<CommentRecord>::new();
        for i in 0..files.len() {
            let path = files.at(i).as_str();
            let content = loader::read_file(path);
            if content.is_none() {
                eprintln("comment-tool: cannot read '{}'", path);
                exit_code = 1;
                continue;
            }
            let src = content.unwrap();
            let mut recs = inventory_source(path, &src);
            for j in 0..recs.len() {
                let r = recs.index_mut(j);
                if excuses_only && !r.maybe_excuse {
                    continue;
                }
                all.push(
                    CommentRecord {
                        file: replace(&mut r.file, String::new()),
                        line: r.line,
                        col: r.col,
                        start: r.start,
                        end: r.end,
                        kind: r.kind,
                        placement: r.placement,
                        maybe_excuse: r.maybe_excuse,
                        text: replace(&mut r.text, String::new()),
                    },
                );
            }
        }
        let jsonl = format_inventory_jsonl(&all);
        write_stdout(&jsonl);
        return exit_code;
    }

    for i in 0..files.len() {
        let path = files.at(i).as_str();
        let content = loader::read_file(path);
        if content.is_none() {
            eprintln("comment-tool: cannot read '{}'", path);
            exit_code = 1;
            continue;
        }
        let src = content.unwrap();
        let stripped = strip_source(&src, keep_triple, keep_module_header);
        if write_in_place {
            if stripped.as_str() != src.as_str() {
                if !dutil::write_file_atomic(path, &stripped) {
                    eprintln("comment-tool: cannot write '{}'", path);
                    exit_code = 1;
                }
            }
        } else {
            write_stdout(&stripped);
        }
    }
    return exit_code;
}
