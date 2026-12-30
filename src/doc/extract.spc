// Canonical doc-comment extractor and parser shared by `super-c doc`, `super-c lsp`,
// `super-c lint --docs`, and doc-tests. Recovers module headers, declaration doc blocks across
// single- and multi-line `@attr` stacks, terse lead-in sections, intra-doc links, and code fences.
pub(package) const DOC_NONE: u8 = 0;
pub(package) const DOC_TRIPLE: u8 = 1;
pub(package) const DOC_DOUBLE: u8 = 2;
pub(package) const DOC_MIXED: u8 = 3;

pub(package) const FENCE_RUN: u8 = 0;
pub(package) const FENCE_NO_RUN: u8 = 1;
pub(package) const FENCE_COMPILE_FAIL: u8 = 2;
pub(package) const FENCE_IGNORE: u8 = 3;
pub(package) const FENCE_OTHER: u8 = 4;

/// Intra-doc link reference parsed from a doc comment with source byte `offset` and `len` for link checking.
pub(package) struct DocLink {
    pub(package) target: String,
    pub(package) display: String,
    pub(package) offset: u32,
    pub(package) len: u32,
}

/// Fenced code block from a doc comment or Markdown file.
/// `code` includes `# ` hidden setup lines (prefix stripped) for compilation; `display_code` omits them.
pub(package) struct DocFence {
    pub(package) lang: String,
    pub(package) kind: u8,
    pub(package) code: String,
    pub(package) display_code: String,
    pub(package) line: u32,
    pub(package) offset: u32,
}

/// Named prose section (such as `Safety`, `Errors`, or `Examples`) split out of a doc comment body.
pub(package) struct DocSection {
    pub(package) label: String,
    pub(package) body: String,
}

/// Parsed doc comment attached to a declaration or module, holding raw text, first-paragraph `summary`,
/// structured `sections`, intra-doc `links`, and fenced code blocks (`fences`).
pub(package) struct DocComment {
    pub(package) raw: String,
    pub(package) summary: String,
    pub(package) kind: u8,
    pub(package) start: u32,
    pub(package) end: u32,
    pub(package) has_trailing: bool,
    pub(package) sections: Vector<DocSection>,
    pub(package) links: Vector<DocLink>,
    pub(package) fences: Vector<DocFence>,
}

const fn empty_doc() DocComment {
    return DocComment {
        raw: String::new(),
        summary: String::new(),
        kind: DOC_NONE,
        start: 0,
        end: 0,
        has_trailing: false,
        sections: Vector::<DocSection>::new(),
        links: Vector::<DocLink>::new(),
        fences: Vector::<DocFence>::new(),
    };
}

const fn is_eol(b: u8) bool {
    return b == b'\n' || b == b'\r';
}

const fn line_start_of(src: str, pos: usize) usize {
    let mut i = if pos > src.len() {
        src.len()
    } else {
        pos
    };
    while i > 0 && !is_eol(src[i - 1]) {
        i -= 1;
    }
    return i;
}

const fn prev_line_end(src: str, ls: usize) usize {
    let mut p = ls;
    if p > 0 && src[p - 1] == b'\n' {
        p -= 1;
    }
    if p > 0 && src[p - 1] == b'\r' {
        p -= 1;
    }
    return p;
}

const fn next_line_start(src: str, le: usize) usize {
    let mut p = le;
    if p < src.len() && src[p] == b'\r' {
        p += 1;
    }
    if p < src.len() && src[p] == b'\n' {
        p += 1;
    }
    return p;
}

const fn line_paren_delta(line: str) i32 {
    let mut d: i32 = 0;
    let mut i: usize = 0;
    let mut in_str: u8 = 0;
    while i < line.len() {
        let b = line[i];
        if in_str != 0 {
            if b == b'\\' && i + 1 < line.len() {
                i += 2;
                continue;
            }
            if b == in_str {
                in_str = 0;
            }
            i += 1;
            continue;
        }
        if b == b'/' && i + 1 < line.len() && line[i + 1] == b'/' {
            break;
        }
        if b == b'"' || b == b'\'' {
            in_str = b;
            i += 1;
            continue;
        }
        if b == b'(' {
            d += 1;
        } else if b == b')' {
            d -= 1;
        }
        i += 1;
    }
    return d;
}

const fn is_decl_prefix(pre: str) bool {
    if pre.len() == 0 {
        return true;
    }
    let mut i: usize = 0;
    while i < pre.len() {
        while i < pre.len() && (pre[i] == b' ' || pre[i] == b'\t') {
            i += 1;
        }
        if i >= pre.len() {
            break;
        }
        if pre[i] == b'@' {
            i += 1;
            let mut depth: i32 = 0;
            while i < pre.len() {
                let b = pre[i];
                if b == b'(' {
                    depth += 1;
                } else if b == b')' {
                    depth -= 1;
                } else if (b == b' ' || b == b'\t') && depth <= 0 {
                    break;
                }
                i += 1;
            }
            continue;
        }
        let s = i;
        while i < pre.len() && pre[i] != b' ' && pre[i] != b'\t' {
            i += 1;
        }
        let w = pre.slice(s, i);
        let ok = w == "pub" || w == "pub(module)" || w == "pub(package)" || w == "pub(read)" || w == "fn" || w == "const" || w == "unsafe" || w == "extern" || w == "struct" || w == "union" || w == "enum" || w == "interface" || w == "sealed" || w == "type" || w == "static" || w == "mut" || w == "extend" || w == "spec" || w == "lemma" || w == "ghost";
        if !ok {
            return false;
        }
    }
    return true;
}

pub(package) const fn classify_fence_lang(lang: str) u8 {
    let t = lang.trim();
    if t.len() == 0 {
        return FENCE_OTHER;
    }
    let mut is_sc = false;
    let mut kind = FENCE_RUN;
    let mut i: usize = 0;
    while i < t.len() {
        let s = i;
        while i < t.len() && t[i] != b',' && t[i] != b' ' && t[i] != b'\t' {
            i += 1;
        }
        let part = t.slice(s, i).trim();
        if part == "superc" || part == "spc" {
            is_sc = true;
        } else if part == "no_run" {
            kind = FENCE_NO_RUN;
        } else if part == "compile_fail" {
            kind = FENCE_COMPILE_FAIL;
        } else if part == "ignore" {
            kind = FENCE_IGNORE;
        }
        while i < t.len() && (t[i] == b',' || t[i] == b' ' || t[i] == b'\t') {
            i += 1;
        }
    }
    if !is_sc {
        return FENCE_OTHER;
    }
    return kind;
}

fn leadin_label(line: str) (bool, str, str) {
    let labels = ["Panics:", "Safety:", "Ownership:", "Errors:", "Complexity:", "Examples:", "Note:"];
    for k in 0..7usize {
        let lab = labels[k];
        if line.starts_with(lab) {
            let rest = line.slice(lab.len(), line.len()).trim();
            return true, lab.slice(0, lab.len() - 1), rest;
        }
    }
    return false, "", "";
}

const fn is_ident_or_path_char(b: u8) bool {
    return b >= b'a' && b <= b'z' || b >= b'A' && b <= b'Z' || b >= b'0' && b <= b'9' || b == b'_' || b == b':' || b == b'.' || b == b'@';
}

const fn valid_link_target(t: str) bool {
    if t.len() == 0 {
        return false;
    }
    for i in 0..t.len() {
        if !is_ident_or_path_char(t[i]) {
            return false;
        }
    }
    return true;
}

fn scan_links_in_line(line: str, line_offset: u32, links: &mut Vector<DocLink>) {
    let mut i: usize = 0;
    let mut code_ticks: usize = 0;
    while i < line.len() {
        let b = line[i];
        if b == b'`' {
            let s = i;
            while i < line.len() && line[i] == b'`' {
                i += 1;
            }
            let n = i - s;
            if code_ticks == 0 {
                code_ticks = n;
            } else if n == code_ticks {
                code_ticks = 0;
            }
            continue;
        }
        if code_ticks != 0 {
            i += 1;
            continue;
        }
        if b == b'[' {
            if i + 2 < line.len() && line[i + 1] == b'`' {
                let mut j = i + 2;
                while j < line.len() && line[j] != b'`' {
                    j += 1;
                }
                if j + 1 < line.len() && line[j] == b'`' && line[j + 1] == b']' {
                    let target = line.slice(i + 2, j).trim();
                    if valid_link_target(target) {
                        links.push(
                            DocLink {
                                target: String::from_str(target),
                                display: String::from_str(target),
                                offset: line_offset + i as u32,
                                len: (j + 2 - i) as u32,
                            },
                        );
                    }
                    i = j + 2;
                    continue;
                }
            }
            let mut close_br = i + 1;
            while close_br < line.len() && line[close_br] != b']' {
                close_br += 1;
            }
            if close_br + 3 < line.len() && line[close_br] == b']' && line[close_br + 1] == b'(' && line[close_br + 2] == b'`' {
                let mut close_bt = close_br + 3;
                while close_bt < line.len() && line[close_bt] != b'`' {
                    close_bt += 1;
                }
                if close_bt + 1 < line.len() && line[close_bt] == b'`' && line[close_bt + 1] == b')' {
                    let disp = line.slice(i + 1, close_br).trim();
                    let target = line.slice(close_br + 3, close_bt).trim();
                    if disp.len() != 0 && valid_link_target(target) {
                        links.push(
                            DocLink {
                                target: String::from_str(target),
                                display: String::from_str(disp),
                                offset: line_offset + i as u32,
                                len: (close_bt + 2 - i) as u32,
                            },
                        );
                    }
                    i = close_bt + 2;
                    continue;
                }
            }
        }
        i += 1;
    }
}

/// Return the opening backtick-fence width (>= 3) for `trimmed`, or `0` if not a CommonMark
/// §4.5 code fence opener (for example when the info string itself contains a backtick).
pub(package) const fn fence_open_ticks(trimmed: str) usize {
    let mut n: usize = 0;
    while n < trimmed.len() && trimmed[n] == b'`' {
        n += 1;
    }
    if n < 3 {
        return 0;
    }
    for k in n..trimmed.len() {
        if trimmed[k] == b'`' {
            return 0;
        }
    }
    return n;
}

/// Return `true` if `trimmed` closes a backtick fence opened with `open_ticks` backticks.
pub(package) const fn is_fence_close(trimmed: str, open_ticks: usize) bool {
    let mut n: usize = 0;
    while n < trimmed.len() && trimmed[n] == b'`' {
        n += 1;
    }
    if n < open_ticks {
        return false;
    }
    return trimmed.slice(n, trimmed.len()).trim().len() == 0;
}

/// Parse normalized doc-comment Markdown `text` starting at source byte `base_offset`, returning
/// `(summary, sections, links, fences)` while tracking fenced code blocks and doctest attributes.
pub(package) fn parse_doc_markdown(text: str, base_offset: u32) (
    String,
    Vector<DocSection>,
    Vector<DocLink>,
    Vector<DocFence>
) {
    let mut summary = String::new();
    let mut sections = Vector::<DocSection>::new();
    let mut links = Vector::<DocLink>::new();
    let mut fences = Vector::<DocFence>::new();

    let mut summary_done = false;
    let mut in_fence = false;
    let mut fence_ticks: usize = 0;
    let mut fence_lang = String::new();
    let mut fence_kind: u8 = FENCE_OTHER;
    let mut fence_code = String::new();
    let mut fence_disp = String::new();
    let mut fence_line: u32 = 1;
    let mut fence_off: u32 = base_offset;

    let mut cur_sec_active = false;
    let mut cur_sec_label = String::new();
    let mut cur_sec_body = String::new();

    let mut i: usize = 0;
    let mut line_no: u32 = 1;
    while i < text.len() {
        let ls = i;
        while i < text.len() && !is_eol(text[i]) {
            i += 1;
        }
        let line = text.slice(ls, i);
        let trimmed = line.trim();
        let next_i = next_line_start(text, i);

        if in_fence {
            if is_fence_close(trimmed, fence_ticks) {
                fences.push(
                    DocFence {
                        lang: fence_lang,
                        kind: fence_kind,
                        code: fence_code,
                        display_code: fence_disp,
                        line: fence_line,
                        offset: fence_off,
                    },
                );
                fence_lang = String::new();
                fence_code = String::new();
                fence_disp = String::new();
                in_fence = false;
                fence_ticks = 0;
            } else {
                let is_hidden = fence_kind != FENCE_OTHER && (line == "#" || line.starts_with("# "));
                if is_hidden {
                    let hidden_body = if line.len() > 2 {
                        line.slice(2, line.len())
                    } else {
                        ""
                    };
                    fence_code.push_str(hidden_body);
                    fence_code.push_byte(b'\n');
                } else {
                    fence_code.push_str(line);
                    fence_code.push_byte(b'\n');
                    fence_disp.push_str(line);
                    fence_disp.push_byte(b'\n');
                }
            }
            i = next_i;
            line_no += 1;
            continue;
        }

        let open_ticks = fence_open_ticks(trimmed);
        if open_ticks >= 3 {
            if cur_sec_active {
                sections.push(DocSection { label: cur_sec_label, body: cur_sec_body });
                cur_sec_label = String::new();
                cur_sec_body = String::new();
                cur_sec_active = false;
            }
            summary_done = true;
            in_fence = true;
            fence_ticks = open_ticks;
            let raw_lang = trimmed.slice(open_ticks, trimmed.len()).trim();
            fence_lang = String::from_str(raw_lang);
            fence_kind = classify_fence_lang(raw_lang);
            fence_code = String::new();
            fence_disp = String::new();
            fence_line = line_no;
            fence_off = base_offset + ls as u32;
            i = next_i;
            line_no += 1;
            continue;
        }

        scan_links_in_line(line, base_offset + ls as u32, &mut links);

        let (is_lead, lab, rest) = leadin_label(trimmed);
        if is_lead {
            if cur_sec_active {
                sections.push(DocSection { label: cur_sec_label, body: cur_sec_body });
            }
            summary_done = true;
            cur_sec_active = true;
            cur_sec_label = String::from_str(lab);
            cur_sec_body = String::from_str(rest);
            i = next_i;
            line_no += 1;
            continue;
        }

        if trimmed.len() == 0 {
            if summary.len() != 0 {
                summary_done = true;
            }
            if cur_sec_active {
                sections.push(DocSection { label: cur_sec_label, body: cur_sec_body });
                cur_sec_label = String::new();
                cur_sec_body = String::new();
                cur_sec_active = false;
            }
            i = next_i;
            line_no += 1;
            continue;
        }

        if cur_sec_active {
            if cur_sec_body.len() != 0 {
                cur_sec_body.push_byte(b' ');
            }
            cur_sec_body.push_str(trimmed);
        } else if !summary_done {
            if summary.len() != 0 {
                summary.push_byte(b' ');
            }
            summary.push_str(trimmed);
        }

        i = next_i;
        line_no += 1;
    }

    if cur_sec_active {
        sections.push(DocSection { label: cur_sec_label, body: cur_sec_body });
    }
    return summary, sections, links, fences;
}

pub(package) fn extract_markdown_fences(md: str) Vector<DocFence> {
    let (_, _, _, fences) = parse_doc_markdown(md, 0);
    return fences;
}

/// Extract contiguous leading `//` or `///` lines starting at byte 0 before the first blank line or item.
pub(package) fn extract_module_header(src: str) DocComment {
    let mut doc = empty_doc();
    let mut i: usize = 0;
    let mut saw_triple = false;
    let mut saw_double = false;
    let mut end_off: usize = 0;

    while i < src.len() {
        let ls = i;
        while i < src.len() && !is_eol(src[i]) {
            i += 1;
        }
        let line = src.slice(ls, i).trim();
        let next_i = next_line_start(src, i);
        if line.starts_with("///") {
            saw_triple = true;
            let mut body = line.slice(3, line.len());
            if body.starts_with(" ") {
                body = body.slice(1, body.len());
            }
            if doc.raw.len() != 0 {
                doc.raw.push_byte(b'\n');
            }
            doc.raw.push_str(body);
            end_off = i;
        } else if line.starts_with("//") {
            saw_double = true;
            let mut body = line.slice(2, line.len());
            if body.starts_with(" ") {
                body = body.slice(1, body.len());
            }
            if doc.raw.len() != 0 {
                doc.raw.push_byte(b'\n');
            }
            doc.raw.push_str(body);
            end_off = i;
        } else {
            break;
        }
        i = next_i;
    }

    if !saw_triple && !saw_double {
        return doc;
    }
    doc.kind = if saw_triple && saw_double {
        DOC_MIXED
    } else if saw_triple {
        DOC_TRIPLE
    } else {
        DOC_DOUBLE
    };
    doc.start = 0;
    doc.end = end_off as u32;
    let (summary, sections, links, fences) = parse_doc_markdown(&doc.raw, 0);
    doc.summary = summary;
    doc.sections = sections;
    doc.links = links;
    doc.fences = fences;
    return doc;
}

/// Extract the contiguous doc block above `[decl_start, decl_end)` (skipping `@attr` blocks)
/// plus any trailing comment on the declaration line.
/// When `only_triple` is true, plain `//` lines are omitted from `raw` while `kind` still records
/// `DOC_DOUBLE` or `DOC_MIXED` for `lint --docs`.
pub(package) fn extract_decl_doc(src: str, decl_start: u32, decl_end: u32, only_triple: bool) DocComment {
    let mut doc = empty_doc();
    if decl_start as usize > src.len() {
        return doc;
    }
    let decl_ls = line_start_of(src, decl_start as usize);
    let pre = src.slice(decl_ls, decl_start as usize).trim();
    if !is_decl_prefix(pre) {
        return doc;
    }

    let mut top = decl_ls;
    let mut doc_end = decl_ls;
    let mut cur = decl_ls;
    while cur > 0 {
        let ple = prev_line_end(src, cur);
        let pls = line_start_of(src, ple);
        let line = src.slice(pls, ple).trim();
        if line.starts_with("//") {
            top = pls;
            cur = pls;
        } else if line.starts_with("@") {
            if top == decl_ls {
                doc_end = pls;
            }
            cur = pls;
        } else if line.ends_with(")") || line.ends_with("),") {
            let mut bal = -line_paren_delta(line);
            let mut a_cur = pls;
            let mut ok = false;
            while bal > 0 && a_cur > 0 {
                let ape = prev_line_end(src, a_cur);
                let aps = line_start_of(src, ape);
                let aline = src.slice(aps, ape).trim();
                bal -= line_paren_delta(aline);
                a_cur = aps;
                if bal == 0 {
                    ok = aline.starts_with("@");
                    break;
                }
            }
            if !ok {
                break;
            }
            if top == decl_ls {
                doc_end = a_cur;
            }
            cur = a_cur;
        } else {
            break;
        }
    }

    let mut saw_triple = false;
    let mut saw_double = false;
    let mut i = top;
    while i < doc_end {
        let mut le = i;
        while le < src.len() && !is_eol(src[le]) {
            le += 1;
        }
        let line = src.slice(i, le).trim();
        let mut include = false;
        let mut body = "";
        if line.starts_with("///") {
            saw_triple = true;
            body = line.slice(3, line.len());
            include = true;
        } else if line.starts_with("//") {
            saw_double = true;
            body = line.slice(2, line.len());
            include = !only_triple;
        } else {
            i = next_line_start(src, le);
            continue;
        }
        if include {
            if body.starts_with(" ") {
                body = body.slice(1, body.len());
            }
            if doc.raw.len() != 0 {
                doc.raw.push_byte(b'\n');
            }
            doc.raw.push_str(body);
        }
        i = next_line_start(src, le);
    }

    let mut j = if decl_end as usize > src.len() {
        src.len()
    } else {
        decl_end as usize
    };
    while j < src.len() && !is_eol(src[j]) {
        j += 1;
    }
    if decl_end as usize < j {
        let tail = src.slice(decl_end as usize, j);
        let ci = tail.find("//");
        if ci >= 0 {
            let mut body = tail.slice(ci as usize + 2, tail.len());
            let is_triple = body.starts_with("/");
            if is_triple {
                saw_triple = true;
                body = body.slice(1, body.len());
            } else {
                saw_double = true;
            }
            let t = body.trim();
            if t.len() != 0 && (!only_triple || is_triple) {
                doc.has_trailing = true;
                if doc.raw.len() != 0 {
                    doc.raw.push_byte(b'\n');
                }
                doc.raw.push_str(t);
            }
        }
    }

    if saw_triple && saw_double {
        doc.kind = DOC_MIXED;
    } else if saw_triple {
        doc.kind = DOC_TRIPLE;
    } else if saw_double {
        doc.kind = DOC_DOUBLE;
    }
    doc.start = top as u32;
    doc.end = doc_end as u32;

    if doc.raw.len() != 0 {
        let (summary, sections, links, fences) = parse_doc_markdown(&doc.raw, top as u32);
        doc.summary = summary;
        doc.sections = sections;
        doc.links = links;
        doc.fences = fences;
    }
    return doc;
}
