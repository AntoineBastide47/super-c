// Static documentation renderer for `DocSite`: emits deterministic HTML/CSS/JS/JSON with strict
// HTML escaping, client-side fuzzy symbol search, resolved intra-doc links, and contract badges,
// plus optional plain Markdown and `llms.txt` exports.
import ast::ast as ast;
import doc::extract as ext;
import doc::model as model;
import doc::pages as pages;
import doc::playground as play;
import module::loader as loader;
import std::platform::fs as pfs;

const SUPERC_SITE_URL: str<'static> = "https://antoinebastide47.github.io/super-c/";
const SUPERC_REPO_URL: str<'static> = "https://github.com/AntoineBastide47/super-c";
const FAVICON_SVG_DATA: str<'static> = "data:image/svg+xml,%3Csvg%20xmlns%3D'http%3A%2F%2Fwww.w3.org%2F2000%2Fsvg'%20viewBox%3D'0%200%2028%2028'%3E%3Crect%20width%3D'28'%20height%3D'28'%20rx%3D'6'%20fill%3D'%230c0c0e'%2F%3E%3Crect%20x%3D'1.5'%20y%3D'1.5'%20width%3D'25'%20height%3D'25'%20rx%3D'4.5'%20fill%3D'none'%20stroke%3D'%23eab367'%20stroke-opacity%3D'0.45'%20stroke-width%3D'1.25'%2F%3E%3Cpath%20d%3D'M7.5%208.5L13%2014L7.5%2019.5'%20fill%3D'none'%20stroke%3D'%23f3efe6'%20stroke-width%3D'2.1'%20stroke-linecap%3D'square'%2F%3E%3Cpath%20d%3D'M15.25%2019.5H20.75'%20fill%3D'none'%20stroke%3D'%23f3efe6'%20stroke-width%3D'2.1'%20stroke-linecap%3D'square'%2F%3E%3Crect%20x%3D'17.2'%20y%3D'8.2'%20width%3D'3.6'%20height%3D'3.6'%20transform%3D'rotate(45%2019%2010)'%20fill%3D'%23eab367'%2F%3E%3C%2Fsvg%3E";

fn push_html_esc(out: &mut String, s: str) {
    for i in 0..s.len() {
        let b = s[i];
        if b == b'&' {
            out.push_str("&amp;");
        } else if b == b'<' {
            out.push_str("&lt;");
        } else if b == b'>' {
            out.push_str("&gt;");
        } else if b == b'"' {
            out.push_str("&quot;");
        } else if b == b'\'' {
            out.push_str("&#39;");
        } else {
            out.push_byte(b);
        }
    }
}

fn push_json_esc(out: &mut String, s: str) {
    out.push_byte(b'"');
    for i in 0..s.len() {
        let b = s[i];
        if b == b'"' {
            out.push_str("\\\"");
        } else if b == b'\\' {
            out.push_str("\\\\");
        } else if b == b'\n' {
            out.push_str("\\n");
        } else if b == b'\r' {
            out.push_str("\\r");
        } else if b == b'\t' {
            out.push_str("\\t");
        } else if b < 0x20 {
            out.push_str("\\u00");
            let hi = b >> 4 & 0xF;
            let lo = b & 0xF;
            let hex = "0123456789abcdef";
            out.push_byte(hex[hi as usize]);
            out.push_byte(hex[lo as usize]);
        } else {
            out.push_byte(b);
        }
    }
    out.push_byte(b'"');
}

fn push_json_html_esc(out: &mut String, s: str) {
    out.push_byte(b'"');
    for i in 0..s.len() {
        let b = s[i];
        if b == b'"' {
            out.push_str("\\\"");
        } else if b == b'\\' {
            out.push_str("\\\\");
        } else if b == b'<' {
            out.push_str("\\u003c");
        } else if b == b'>' {
            out.push_str("\\u003e");
        } else if b == b'&' {
            out.push_str("\\u0026");
        } else if b == b'\n' {
            out.push_str("\\n");
        } else if b == b'\r' {
            out.push_str("\\r");
        } else if b == b'\t' {
            out.push_str("\\t");
        } else if b < 0x20 {
            out.push_str("\\u00");
            let hi = b >> 4 & 0xF;
            let lo = b & 0xF;
            let hex = "0123456789abcdef";
            out.push_byte(hex[hi as usize]);
            out.push_byte(hex[lo as usize]);
        } else {
            out.push_byte(b);
        }
    }
    out.push_byte(b'"');
}

fn write_out(path: str, body: str) bool {
    let r = pfs::publish(path, ast::str_bytes(body));
    if r.is_err() {
        eprintln("doc: failed to write '{}'", path);
        return false;
    }
    return true;
}

fn join_path(dir: str, rel: str) String {
    let mut out = String::from_str(dir);
    if out.len() != 0 && out.as_str()[out.len() - 1] != b'/' {
        out.push_byte(b'/');
    }
    out.push_str(rel);
    return out;
}

fn short_source_loc(file: str, line: u32) String {
    let mut out = String::new();
    let mut start: usize = 0;
    let mut slashes: u32 = 0;
    let mut i = file.len();
    while i > 0 {
        i -= 1;
        if file[i] == b'/' {
            slashes += 1;
            if slashes == 2 {
                start = i + 1;
                break;
            }
        }
    }
    out.push_str(file.slice(start, file.len()));
    if line != 0 {
        out.push_byte(b':');
        out.push_u64(line);
    }
    return out;
}

const fn is_eol(b: u8) bool {
    return b == b'\n' || b == b'\r';
}

const fn next_line(s: str, pos: usize) usize {
    let mut p = pos;
    if p < s.len() && s[p] == b'\r' {
        p += 1;
    }
    if p < s.len() && s[p] == b'\n' {
        p += 1;
    }
    return p;
}

fn is_leadin(line: str) (bool, str, str, str) {
    let labels = ["Panics:", "Safety:", "Ownership:", "Errors:", "Complexity:", "Examples:", "Note:"];
    let classes = ["panics", "safety", "ownership", "errors", "complexity", "examples", "note"];
    for k in 0..7usize {
        let lab = labels[k];
        if line.starts_with(lab) {
            return true, lab.slice(0, lab.len() - 1), classes[k], line.slice(lab.len(), line.len()).trim();
        }
    }
    return false, "", "", "";
}

const fn is_ordered_item(line: str) (bool, usize) {
    let mut i: usize = 0;
    while i < line.len() && line[i] >= b'0' && line[i] <= b'9' {
        i += 1;
    }
    if i > 0 && i + 1 < line.len() && line[i] == b'.' && line[i + 1] == b' ' {
        return true, i + 2;
    }
    return false, 0;
}

fn push_inline_md(out: &mut String, text: str, site: &model::DocSite, cur_mod: str) {
    let mut i: usize = 0;
    while i < text.len() {
        let b = text[i];
        if b == b'[' && i + 2 < text.len() && text[i + 1] == b'`' {
            let mut j = i + 2;
            while j < text.len() && text[j] != b'`' {
                j += 1;
            }
            if j + 1 < text.len() && text[j] == b'`' && text[j + 1] == b']' {
                let target = text.slice(i + 2, j).trim();
                let href = model::resolve_link(site, cur_mod, target);
                if href.len() != 0 {
                    out.push_str("<a class=\"doc-link\" href=\"");
                    push_html_esc(out, &href);
                    out.push_str("\"><code>");
                    push_html_esc(out, target);
                    out.push_str("</code></a>");
                } else {
                    out.push_str("<code>");
                    push_html_esc(out, target);
                    out.push_str("</code>");
                }
                i = j + 2;
                continue;
            }
        }
        if b == b'[' {
            let mut close_br = i + 1;
            while close_br < text.len() && text[close_br] != b']' {
                close_br += 1;
            }
            if close_br + 2 < text.len() && text[close_br] == b']' && text[close_br + 1] == b'(' {
                let disp = text.slice(i + 1, close_br);
                if text[close_br + 2] == b'`' {
                    let mut close_bt = close_br + 3;
                    while close_bt < text.len() && text[close_bt] != b'`' {
                        close_bt += 1;
                    }
                    if close_bt + 1 < text.len() && text[close_bt] == b'`' && text[close_bt + 1] == b')' {
                        let target = text.slice(close_br + 3, close_bt).trim();
                        let href = model::resolve_link(site, cur_mod, target);
                        if href.len() != 0 {
                            out.push_str("<a class=\"doc-link\" href=\"");
                            push_html_esc(out, &href);
                            out.push_str("\">");
                            push_html_esc(out, disp);
                            out.push_str("</a>");
                        } else {
                            out.push_str("<code>");
                            push_html_esc(out, disp);
                            out.push_str("</code>");
                        }
                        i = close_bt + 2;
                        continue;
                    }
                } else {
                    let mut close_p = close_br + 2;
                    while close_p < text.len() && text[close_p] != b')' {
                        close_p += 1;
                    }
                    if close_p < text.len() && text[close_p] == b')' {
                        let url = text.slice(close_br + 2, close_p).trim();
                        if url.starts_with("http://") || url.starts_with("https://") || url.starts_with("#") {
                            out.push_str("<a href=\"");
                            push_html_esc(out, url);
                            out.push_str("\">");
                            push_html_esc(out, disp);
                            out.push_str("</a>");
                            i = close_p + 1;
                            continue;
                        }
                    }
                }
            }
        }
        if b == b'`' {
            let mut j = i + 1;
            while j < text.len() && text[j] != b'`' {
                j += 1;
            }
            if j < text.len() && text[j] == b'`' {
                out.push_str("<code>");
                push_html_esc(out, text.slice(i + 1, j));
                out.push_str("</code>");
                i = j + 1;
                continue;
            }
        }
        if b == b'*' && i + 1 < text.len() && text[i + 1] == b'*' {
            let mut j = i + 2;
            let mut found = false;
            while j + 1 < text.len() {
                if text[j] == b'*' && text[j + 1] == b'*' {
                    found = true;
                    break;
                }
                j += 1;
            }
            if found && j > i + 2 {
                out.push_str("<strong>");
                push_inline_md(out, text.slice(i + 2, j), site, cur_mod);
                out.push_str("</strong>");
                i = j + 2;
                continue;
            }
        }
        if b == b'*' && i + 1 < text.len() && text[i + 1] != b' ' && text[i + 1] != b'*' {
            let mut j = i + 1;
            while j < text.len() && text[j] != b'*' {
                j += 1;
            }
            if j < text.len() && j > i + 1 && text[j - 1] != b' ' {
                out.push_str("<em>");
                push_inline_md(out, text.slice(i + 1, j), site, cur_mod);
                out.push_str("</em>");
                i = j + 1;
                continue;
            }
        }
        push_html_esc(out, text.slice(i, i + 1));
        i += 1;
    }
}

const fn fence_attr_name(kind: u8) str<'static> {
    if kind == ext::FENCE_NO_RUN {
        return "no_run";
    }
    if kind == ext::FENCE_COMPILE_FAIL {
        return "compile_fail";
    }
    if kind == ext::FENCE_IGNORE {
        return "ignore";
    }
    return "";
}

fn emit_code_block_html(out: &mut String, lang: str, kind: u8, tools: str, full_code: str, display_code: str) {
    out.push_str("<pre class=\"code-block\"");
    if lang.len() != 0 {
        out.push_str(" data-lang=\"");
        push_html_esc(out, lang);
        out.push_byte(b'"');
    }
    let fattr = fence_attr_name(kind);
    if fattr.len() != 0 {
        out.push_str(" data-fence=\"");
        out.push_str(fattr);
        out.push_byte(b'"');
    }
    if tools.len() != 0 {
        out.push_str(" data-tools=\"");
        push_html_esc(out, tools);
        out.push_byte(b'"');
    }
    if kind != ext::FENCE_OTHER && full_code.len() != 0 && full_code != display_code {
        out.push_str(" data-code-b64=\"");
        play::push_base64_bytes(out, ast::str_bytes(full_code));
        out.push_byte(b'"');
    }
    out.push_str("><code>");
    push_html_esc(out, display_code);
    out.push_str("</code></pre>\n");
}

// Render doc-comment Markdown `doc.raw` into HTML paragraphs, lists, callouts, syntax-highlighted
// code fences, and resolved intra-doc links relative to `cur_mod`.
fn render_doc_markdown_html(out: &mut String, doc: &ext::DocComment, site: &model::DocSite, cur_mod: str) {
    let raw = doc.raw.as_str();
    if raw.len() == 0 {
        return;
    }
    out.push_str("<div class=\"doc-body\">");
    let mut i: usize = 0;
    let mut in_p = false;
    let mut in_ul = false;
    let mut in_ol = false;
    let mut in_callout = false;
    let mut in_fence = false;
    let mut fence_ticks: usize = 0;
    let mut fence_idx: usize = 0;

    while i < raw.len() {
        let ls = i;
        while i < raw.len() && !is_eol(raw[i]) {
            i += 1;
        }
        let line = raw.slice(ls, i);
        let trimmed = line.trim();
        let ni = next_line(raw, i);

        if in_fence {
            if ext::is_fence_close(trimmed, fence_ticks) {
                in_fence = false;
                fence_ticks = 0;
            }
            i = ni;
            continue;
        }

        let open_ticks = ext::fence_open_ticks(trimmed);
        if open_ticks >= 3 {
            if in_p {
                out.push_str("</p>\n");
                in_p = false;
            }
            if in_ul {
                out.push_str("</ul>\n");
                in_ul = false;
            }
            if in_ol {
                out.push_str("</ol>\n");
                in_ol = false;
            }
            if in_callout {
                out.push_str("</div>\n");
                in_callout = false;
            }
            in_fence = true;
            fence_ticks = open_ticks;
            if fence_idx < doc.fences.len() {
                let fc = doc.fences.at(fence_idx);
                let ftools = fence_tools(&fc.lang);
                emit_code_block_html(out, fence_lang(&fc.lang), fc.kind, &ftools, &fc.code, &fc.display_code);
                fence_idx += 1;
            }
            i = ni;
            continue;
        }

        if trimmed.len() == 0 {
            if in_p {
                out.push_str("</p>\n");
                in_p = false;
            }
            if in_ul {
                out.push_str("</ul>\n");
                in_ul = false;
            }
            if in_ol {
                out.push_str("</ol>\n");
                in_ol = false;
            }
            if in_callout {
                out.push_str("</div>\n");
                in_callout = false;
            }
            i = ni;
            continue;
        }

        if trimmed[0] == b'#' {
            let mut hashes: usize = 0;
            while hashes < trimmed.len() && hashes < 6 && trimmed[hashes] == b'#' {
                hashes += 1;
            }
            if hashes > 0 && hashes < trimmed.len() && trimmed[hashes] == b' ' {
                if in_p {
                    out.push_str("</p>\n");
                    in_p = false;
                }
                if in_ul {
                    out.push_str("</ul>\n");
                    in_ul = false;
                }
                if in_ol {
                    out.push_str("</ol>\n");
                    in_ol = false;
                }
                if in_callout {
                    out.push_str("</div>\n");
                    in_callout = false;
                }
                let htag = if hashes == 1 {
                    "h4"
                } else if hashes == 2 {
                    "h5"
                } else {
                    "h6"
                };
                out.push_byte(b'<');
                out.push_str(htag);
                out.push_byte(b'>');
                push_inline_md(out, trimmed.slice(hashes + 1, trimmed.len()).trim(), site, cur_mod);
                out.push_str("</");
                out.push_str(htag);
                out.push_str(">\n");
                i = ni;
                continue;
            }
        }

        let (is_li, li_label, li_cls, li_rest) = is_leadin(trimmed);
        if is_li {
            if in_p {
                out.push_str("</p>\n");
                in_p = false;
            }
            if in_ul {
                out.push_str("</ul>\n");
                in_ul = false;
            }
            if in_ol {
                out.push_str("</ol>\n");
                in_ol = false;
            }
            if in_callout {
                out.push_str("</div>\n");
            }
            out.push_str("<div class=\"callout callout-");
            out.push_str(li_cls);
            out.push_str("\"><span class=\"callout-label\">");
            push_html_esc(out, li_label);
            out.push_str("</span> ");
            push_inline_md(out, li_rest, site, cur_mod);
            in_callout = true;
            i = ni;
            continue;
        }

        if (trimmed.starts_with("- ") || trimmed.starts_with("* ")) && !in_callout {
            if in_p {
                out.push_str("</p>\n");
                in_p = false;
            }
            if in_ol {
                out.push_str("</ol>\n");
                in_ol = false;
            }
            if !in_ul {
                out.push_str("<ul>\n");
                in_ul = true;
            }
            out.push_str("<li>");
            push_inline_md(out, trimmed.slice(2, trimmed.len()).trim(), site, cur_mod);
            out.push_str("</li>\n");
            i = ni;
            continue;
        }

        let (is_ord, ord_off) = is_ordered_item(trimmed);
        if is_ord && !in_callout {
            if in_p {
                out.push_str("</p>\n");
                in_p = false;
            }
            if in_ul {
                out.push_str("</ul>\n");
                in_ul = false;
            }
            if !in_ol {
                out.push_str("<ol>\n");
                in_ol = true;
            }
            out.push_str("<li>");
            push_inline_md(out, trimmed.slice(ord_off, trimmed.len()).trim(), site, cur_mod);
            out.push_str("</li>\n");
            i = ni;
            continue;
        }

        if in_callout {
            out.push_byte(b' ');
            push_inline_md(out, trimmed, site, cur_mod);
        } else {
            if in_ul {
                out.push_str("</ul>\n");
                in_ul = false;
            }
            if in_ol {
                out.push_str("</ol>\n");
                in_ol = false;
            }
            if !in_p {
                out.push_str("<p>");
                in_p = true;
            } else {
                out.push_byte(b' ');
            }
            push_inline_md(out, trimmed, site, cur_mod);
        }
        i = ni;
    }

    if in_p {
        out.push_str("</p>\n");
    }
    if in_ul {
        out.push_str("</ul>\n");
    }
    if in_ol {
        out.push_str("</ol>\n");
    }
    if in_callout {
        out.push_str("</div>\n");
    }
    out.push_str("</div>\n");
}

fn render_contracts_html(out: &mut String, reqs: &Vector<String>, enss: &Vector<String>, invs: &Vector<String>) {
    if reqs.len() == 0 && enss.len() == 0 && invs.len() == 0 {
        return;
    }
    out.push_str("<div class=\"contracts\">");
    for i in 0..reqs.len() {
        out.push_str("<div class=\"contract\"><span class=\"badge badge-req\">requires</span> <code>");
        push_html_esc(out, reqs.at(i).as_str());
        out.push_str("</code></div>\n");
    }
    for i in 0..enss.len() {
        out.push_str("<div class=\"contract\"><span class=\"badge badge-ens\">ensures</span> <code>");
        push_html_esc(out, enss.at(i).as_str());
        out.push_str("</code></div>\n");
    }
    for i in 0..invs.len() {
        out.push_str("<div class=\"contract\"><span class=\"badge badge-inv\">invariant</span> <code>");
        push_html_esc(out, invs.at(i).as_str());
        out.push_str("</code></div>\n");
    }
    out.push_str("</div>\n");
}

fn render_method_html(out: &mut String, dm: &model::DocMethod, site: &model::DocSite, cur_mod: str, is_iface: bool) {
    out.push_str("<div class=\"method-item\" id=\"");
    push_html_esc(out, &dm.anchor);
    out.push_str("\">\n<div class=\"method-head\"><a class=\"anchor-link\" href=\"#");
    push_html_esc(out, &dm.anchor);
    out.push_str("\">#</a> <pre class=\"sig\"><code>");
    push_html_esc(out, &dm.signature);
    out.push_str("</code></pre>");
    if is_iface && dm.has_default {
        out.push_str(" <span class=\"badge badge-default\">default</span>");
    }
    let loc = short_source_loc(&dm.file, dm.line);
    if loc.len() != 0 {
        out.push_str("<span class=\"src-loc\">");
        push_html_esc(out, &loc);
        out.push_str("</span>");
    }
    out.push_str("</div>\n");
    let no_inv = Vector::<String>::new();
    render_contracts_html(out, &dm.requires, &dm.ensures, &no_inv);
    render_doc_markdown_html(out, &dm.doc, site, cur_mod);
    out.push_str("</div>\n");
}

// Render a single `DocItem` (function, struct, enum, interface, alias, or const) as an HTML `<article>`
// with kind/qualifier badges, signature block, fields/variants/methods, contracts, and rendered doc body.
fn render_item_html(out: &mut String, it: &model::DocItem, site: &model::DocSite, cur_mod: str) {
    out.push_str("<article class=\"doc-item\" id=\"");
    push_html_esc(out, &it.anchor);
    out.push_str("\">\n<header class=\"item-header\">\n<div class=\"item-title\">");
    out.push_str("<a class=\"anchor-link\" href=\"#");
    push_html_esc(out, &it.anchor);
    out.push_str("\">#</a> ");
    out.push_str("<span class=\"badge badge-kind badge-");
    out.push_str(model::item_kind_name(it.kind));
    out.push_str("\">");
    out.push_str(model::item_kind_name(it.kind));
    out.push_str("</span> ");
    out.push_str("<h3 class=\"item-name\">");
    push_html_esc(out, &it.name);
    out.push_str("</h3>");
    if it.is_unsafe {
        out.push_str(" <span class=\"badge badge-unsafe\">unsafe</span>");
    }
    if it.is_const && it.kind == model::ITEM_FN {
        out.push_str(" <span class=\"badge badge-const\">const</span>");
    }
    if it.is_sealed {
        out.push_str(" <span class=\"badge badge-sealed\">sealed</span>");
    }
    out.push_str("</div>\n");
    let loc = short_source_loc(&it.file, it.line);
    if loc.len() != 0 {
        out.push_str("<span class=\"src-loc\">");
        push_html_esc(out, &loc);
        out.push_str("</span>\n");
    }
    out.push_str("</header>\n");

    out.push_str("<pre class=\"sig\"><code>");
    push_html_esc(out, &it.signature);
    out.push_str("</code></pre>\n");

    render_contracts_html(out, &it.requires, &it.ensures, &it.invariants);
    render_doc_markdown_html(out, &it.doc, site, cur_mod);

    if it.fields.len() != 0 || it.has_private_fields {
        out.push_str("<div class=\"sub-section\"><h4>Fields</h4><ul class=\"member-list\">\n");
        for fi in 0..it.fields.len() {
            let f = it.fields.at(fi);
            out.push_str("<li><code class=\"member-sig\">");
            if f.vis.len() != 0 {
                push_html_esc(out, &f.vis);
                out.push_byte(b' ');
            }
            push_html_esc(out, &f.name);
            out.push_str(": ");
            push_html_esc(out, &f.ty);
            if f.default_val.len() != 0 {
                out.push_str(" = ");
                push_html_esc(out, &f.default_val);
            }
            out.push_str("</code>");
            if f.doc.raw.len() != 0 {
                render_doc_markdown_html(out, &f.doc, site, cur_mod);
            }
            out.push_str("</li>\n");
        }
        if it.has_private_fields && it.fields.len() == 0 {
            out.push_str("<li class=\"muted\"><em>Private fields omitted</em></li>\n");
        } else if it.has_private_fields {
            out.push_str("<li class=\"muted\"><em>Some private fields omitted</em></li>\n");
        }
        out.push_str("</ul></div>\n");
    }

    if it.variants.len() != 0 {
        out.push_str("<div class=\"sub-section\"><h4>Variants</h4><ul class=\"member-list\">\n");
        for vi in 0..it.variants.len() {
            let v = it.variants.at(vi);
            out.push_str("<li><code class=\"member-sig\">");
            push_html_esc(out, &v.name);
            if v.payload.len() != 0 {
                if v.struct_payload {
                    out.push_str(" { ");
                    push_html_esc(out, &v.payload);
                    out.push_str(" }");
                } else {
                    out.push_byte(b'(');
                    push_html_esc(out, &v.payload);
                    out.push_byte(b')');
                }
            }
            if v.discr.len() != 0 {
                out.push_str(" = ");
                push_html_esc(out, &v.discr);
            }
            out.push_str("</code>");
            if v.doc.raw.len() != 0 {
                render_doc_markdown_html(out, &v.doc, site, cur_mod);
            }
            out.push_str("</li>\n");
        }
        out.push_str("</ul></div>\n");
    }

    if it.methods.len() != 0 {
        let heading = if it.kind == model::ITEM_INTERFACE {
            "Interface Methods"
        } else {
            "Methods"
        };
        out.push_str("<div class=\"sub-section\"><h4>");
        out.push_str(heading);
        out.push_str("</h4>\n");
        for mi in 0..it.methods.len() {
            render_method_html(out, it.methods.at(mi), site, cur_mod, it.kind == model::ITEM_INTERFACE);
        }
        out.push_str("</div>\n");
    }

    if it.conformances.len() != 0 {
        out.push_str("<div class=\"sub-section\"><h4>Interface Conformances</h4>\n");
        for ci in 0..it.conformances.len() {
            let cf = it.conformances.at(ci);
            out.push_str("<div class=\"conformance-item\"><pre class=\"sig\"><code>");
            if cf.is_unsafe {
                out.push_str("unsafe ");
            }
            out.push_str("extend");
            if cf.generics.len() != 0 {
                out.push_str("&lt;");
                push_html_esc(out, &cf.generics);
                out.push_str("&gt;");
            }
            out.push_byte(b' ');
            push_html_esc(out, &cf.target);
            out.push_str(" as ");
            let ihref = model::resolve_link(site, cur_mod, &cf.interface_name);
            if ihref.len() != 0 {
                out.push_str("<a class=\"doc-link\" href=\"");
                push_html_esc(out, &ihref);
                out.push_str("\">");
                push_html_esc(out, &cf.interface_name);
                out.push_str("</a>");
            } else {
                push_html_esc(out, &cf.interface_name);
            }
            out.push_str("</code></pre>");
            for mi in 0..cf.methods.len() {
                render_method_html(out, cf.methods.at(mi), site, cur_mod, false);
            }
            out.push_str("</div>\n");
        }
        out.push_str("</div>\n");
    }

    out.push_str("</article>\n");
}

fn push_asset_url(out: &mut String, root_rel: str, name: str, hash: u64) {
    out.push_str(root_rel);
    out.push_str(name);
    out.push_str("?v=");
    let hex = "0123456789abcdef";
    let v = hash as u32;
    for i in 0..8usize {
        let shift = (7 - i) * 4;
        let nib = v >> shift as u32 & 0xF;
        out.push_byte(hex[nib as usize]);
    }
}

fn push_search_script(out: &mut String, root_rel: str) {
    out.push_str("<script defer src=\"");
    push_asset_url(out, root_rel, "search.js", ast::fnv(search_js()));
    out.push_str("\"></script>\n");
}

fn clean_meta_desc(raw: str, fallback: str) String {
    let mut out = String::with_capacity(176);
    let mut i: usize = 0;
    let mut prev_space = true;
    while i < raw.len() && out.len() < 156 {
        let b = raw[i];
        if b == b'`' || b == b'*' || b == b'#' {
            i += 1;
            continue;
        }
        if b == b'[' {
            i += 1;
            continue;
        }
        if b == b']' && i + 1 < raw.len() && raw[i + 1] == b'(' {
            i += 2;
            while i < raw.len() && raw[i] != b')' {
                i += 1;
            }
            if i < raw.len() {
                i += 1;
            }
            continue;
        }
        if b == b' ' || b == b'\t' || b == b'\n' || b == b'\r' {
            if !prev_space {
                out.push_byte(b' ');
                prev_space = true;
            }
            i += 1;
            continue;
        }
        out.push_byte(b);
        prev_space = false;
        i += 1;
    }
    let mut end = out.len();
    while end != 0 && out.as_str()[end - 1] == b' ' {
        end -= 1;
    }
    if end == 0 {
        return String::from_str(fallback);
    }
    if i < raw.len() && end >= 140 {
        let mut cut = end;
        while cut > 100 && out.as_str()[cut - 1] != b' ' {
            cut -= 1;
        }
        if cut > 100 {
            end = cut - 1;
        }
        let mut res = String::from_str(out.as_str().slice(0, end));
        res.push_str("...");
        return res;
    }
    return String::from_str(out.as_str().slice(0, end));
}

fn push_canonical_url(out: &mut String, rel_url: str) {
    out.push_str(SUPERC_SITE_URL);
    if rel_url != "index.html" {
        out.push_str(rel_url);
    }
}

fn build_home_jsonld(site_name: str, is_superc: bool, desc: str) String {
    let mut out = String::with_capacity(768);
    out.push_str("{\"@context\":\"https://schema.org\",\"@graph\":[{\"@type\":\"WebSite\",\"name\":");
    push_json_html_esc(&mut out, site_name);
    out.push_str(",\"description\":");
    push_json_html_esc(&mut out, desc);
    if is_superc {
        out.push_str(",\"url\":");
        push_json_html_esc(&mut out, SUPERC_SITE_URL);
        out.push_str(
            ",\"potentialAction\":{\"@type\":\"SearchAction\",\"target\":\"https://antoinebastide47.github.io/super-c/search.html?q={search_term_string}\",\"query-input\":\"required name=search_term_string\"}",
        );
    }
    out.push_byte(b'}');
    if is_superc {
        out.push_str(
            ",{\"@type\":\"SoftwareApplication\",\"name\":\"Super-C\",\"applicationCategory\":\"DeveloperApplication\",\"operatingSystem\":\"macOS, Linux, Windows, WebAssembly\",\"softwareRequirements\":\"libc only (zero LLVM)\",\"license\":\"https://www.apache.org/licenses/LICENSE-2.0\",\"url\":",
        );
        push_json_html_esc(&mut out, SUPERC_SITE_URL);
        out.push_str(",\"downloadUrl\":\"https://github.com/AntoineBastide47/super-c/releases\",\"codeRepository\":");
        push_json_html_esc(&mut out, SUPERC_REPO_URL);
        out.push_str(",\"description\":");
        push_json_html_esc(&mut out, desc);
        out.push_str(",\"offers\":{\"@type\":\"Offer\",\"price\":\"0\",\"priceCurrency\":\"USD\"}}");
    }
    out.push_str("]}");
    return out;
}

fn build_article_jsonld(
    site_name: str,
    is_superc: bool,
    headline: str,
    desc: str,
    rel_url: str,
    crumb_sec: str,
    crumb_sec_rel: str,
    extra_node: str,
) String {
    let mut out = String::with_capacity(768 + extra_node.len());
    out.push_str("{\"@context\":\"https://schema.org\",\"@graph\":[{\"@type\":\"TechArticle\",\"headline\":");
    push_json_html_esc(&mut out, headline);
    out.push_str(",\"description\":");
    push_json_html_esc(&mut out, desc);
    if is_superc {
        let mut full = String::with_capacity(SUPERC_SITE_URL.len() + rel_url.len());
        push_canonical_url(&mut full, rel_url);
        out.push_str(",\"url\":");
        push_json_html_esc(&mut out, &full);
        out.push_str(",\"mainEntityOfPage\":");
        push_json_html_esc(&mut out, &full);
    }
    out.push_str(",\"publisher\":{\"@type\":\"Organization\",\"name\":");
    push_json_html_esc(&mut out, site_name);
    out.push_str("}}");
    if is_superc {
        out.push_str(
            ",{\"@type\":\"BreadcrumbList\",\"itemListElement\":[{\"@type\":\"ListItem\",\"position\":1,\"name\":\"Super-C\",\"item\":",
        );
        push_json_html_esc(&mut out, SUPERC_SITE_URL);
        out.push_byte(b'}');
        let mut pos: u64 = 2;
        if crumb_sec.len() != 0 {
            let mut sec_url = String::with_capacity(SUPERC_SITE_URL.len() + crumb_sec_rel.len());
            push_canonical_url(&mut sec_url, crumb_sec_rel);
            out.push_str(",{\"@type\":\"ListItem\",\"position\":2,\"name\":");
            push_json_html_esc(&mut out, crumb_sec);
            out.push_str(",\"item\":");
            push_json_html_esc(&mut out, &sec_url);
            out.push_byte(b'}');
            pos = 3;
        }
        let mut leaf_url = String::with_capacity(SUPERC_SITE_URL.len() + rel_url.len());
        push_canonical_url(&mut leaf_url, rel_url);
        out.push_str(",{\"@type\":\"ListItem\",\"position\":");
        out.push_u64(pos);
        out.push_str(",\"name\":");
        push_json_html_esc(&mut out, headline);
        out.push_str(",\"item\":");
        push_json_html_esc(&mut out, &leaf_url);
        out.push_str("}]}");
    }
    if extra_node.len() != 0 {
        out.push_byte(b',');
        out.push_str(extra_node);
    }
    out.push_str("]}");
    return out;
}

fn render_html_head(
    out: &mut String,
    site: &model::DocSite,
    title: str,
    desc: str,
    rel_url: str,
    og_type: str,
    noindex: bool,
    root_rel: str,
    jsonld: str,
) {
    let is_superc = site.name.as_str() == "Super-C";
    out.push_str("<!DOCTYPE html>\n<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\">\n");
    out.push_str("<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">\n");
    out.push_str("<title>");
    push_html_esc(out, title);
    out.push_str("</title>\n<meta name=\"description\" content=\"");
    push_html_esc(out, desc);
    out.push_str("\">\n<meta name=\"robots\" content=\"");
    if noindex {
        out.push_str("noindex, follow");
    } else {
        out.push_str("index, follow, max-snippet:-1, max-image-preview:large, max-video-preview:-1");
    }
    out.push_str("\">\n<meta name=\"theme-color\" content=\"#0c0c0e\" media=\"(prefers-color-scheme: dark)\">\n");
    out.push_str("<meta name=\"theme-color\" content=\"#f7f3eb\" media=\"(prefers-color-scheme: light)\">\n");
    out.push_str("<link rel=\"icon\" type=\"image/svg+xml\" href=\"");
    out.push_str(FAVICON_SVG_DATA);
    out.push_str("\">\n");
    if is_superc && !noindex {
        out.push_str("<link rel=\"canonical\" href=\"");
        push_canonical_url(out, rel_url);
        out.push_str("\">\n<meta property=\"og:url\" content=\"");
        push_canonical_url(out, rel_url);
        out.push_str("\">\n");
    }
    out.push_str("<meta property=\"og:type\" content=\"");
    push_html_esc(out, og_type);
    out.push_str("\">\n<meta property=\"og:site_name\" content=\"");
    push_html_esc(out, &site.name);
    out.push_str("\">\n<meta property=\"og:title\" content=\"");
    push_html_esc(out, title);
    out.push_str("\">\n<meta property=\"og:description\" content=\"");
    push_html_esc(out, desc);
    out.push_str("\">\n<meta name=\"twitter:card\" content=\"summary\">\n<meta name=\"twitter:title\" content=\"");
    push_html_esc(out, title);
    out.push_str("\">\n<meta name=\"twitter:description\" content=\"");
    push_html_esc(out, desc);
    out.push_str("\">\n");
    if jsonld.len() != 0 {
        out.push_str("<script type=\"application/ld+json\">");
        out.push_str(jsonld);
        out.push_str("</script>\n");
    }
    out.push_str("<link rel=\"stylesheet\" href=\"");
    push_asset_url(out, root_rel, "style.css", ast::fnv(style_css()));
    out.push_str(
        "\">\n<script>(function(){try{var t=localStorage.getItem('sc_theme');if(t==='dark'||t==='light'){document.documentElement.setAttribute('data-theme',t);}}catch(_){}})();</script>\n</head>\n<body data-root=\"",
    );
    out.push_str(root_rel);
    out.push_str("\">\n");
}

fn render_masthead(out: &mut String, site: &model::DocSite, root_rel: str, active_nav: str) {
    let is_superc = site.name.as_str() == "Super-C";
    out.push_str("<header class=\"mast\">\n<div class=\"mast-inner\">\n<a class=\"mast-brand\" href=\"");
    out.push_str(root_rel);
    out.push_str(
        "index.html\"><span class=\"mast-mark\" aria-hidden=\"true\"><svg viewBox=\"0 0 28 28\" width=\"26\" height=\"26\" fill=\"none\"><rect x=\"1.25\" y=\"1.25\" width=\"25.5\" height=\"25.5\" rx=\"5\" stroke=\"currentColor\" stroke-opacity=\"0.28\" stroke-width=\"1.25\"/><path d=\"M7.5 8.5L13 14L7.5 19.5\" stroke=\"currentColor\" stroke-width=\"2\" stroke-linecap=\"square\" stroke-linejoin=\"miter\"/><path d=\"M15.25 19.5H20.75\" stroke=\"currentColor\" stroke-width=\"2\" stroke-linecap=\"square\"/><rect x=\"17.2\" y=\"8.2\" width=\"3.6\" height=\"3.6\" transform=\"rotate(45 19 10)\" fill=\"var(--accent)\"/></svg></span><span class=\"mast-name\">",
    );
    push_html_esc(out, &site.name);
    out.push_str("</span></a>\n<nav class=\"mast-nav\" aria-label=\"Primary\">\n<a href=\"");
    out.push_str(root_rel);
    out.push_str("index.html\"");
    if active_nav == "home" {
        out.push_str(" class=\"active\" aria-current=\"page\"");
    }
    out.push_str(">Home</a>\n");
    if first_book_guide(site) >= 0 {
        let bi = first_book_guide(site) as usize;
        out.push_str("<a href=\"");
        out.push_str(root_rel);
        push_html_esc(out, &site.guides.at(bi).page);
        out.push_str("\"");
        if active_nav == "book" {
            out.push_str(" class=\"active\" aria-current=\"page\"");
        }
        out.push_str(">Book</a>\n");
    }
    if !is_superc && first_non_book_guide(site) >= 0 {
        let gi = first_non_book_guide(site) as usize;
        out.push_str("<a href=\"");
        out.push_str(root_rel);
        push_html_esc(out, &site.guides.at(gi).page);
        out.push_str("\"");
        if active_nav == "guides" {
            out.push_str(" class=\"active\" aria-current=\"page\"");
        }
        out.push_str(">Guides</a>\n");
    }
    if is_superc {
        out.push_str("<a href=\"");
        out.push_str(root_rel);
        out.push_str("compare.html\"");
        if active_nav == "compare" {
            out.push_str(" class=\"active\" aria-current=\"page\"");
        }
        out.push_str(">Compare</a>\n<a href=\"");
        out.push_str(root_rel);
        out.push_str("benchmarks.html\"");
        if active_nav == "benchmarks" {
            out.push_str(" class=\"active\" aria-current=\"page\"");
        }
        out.push_str(">Benchmarks</a>\n<a href=\"");
        out.push_str(root_rel);
        out.push_str("install.html\"");
        if active_nav == "install" {
            out.push_str(" class=\"active\" aria-current=\"page\"");
        }
        out.push_str(">Install</a>\n<a href=\"");
        out.push_str(root_rel);
        out.push_str("status.html\"");
        if active_nav == "status" {
            out.push_str(" class=\"active\" aria-current=\"page\"");
        }
        out.push_str(">Status</a>\n");
    }
    out.push_str("<a href=\"");
    out.push_str(root_rel);
    out.push_str("play.html\"");
    if active_nav == "play" {
        out.push_str(" class=\"active\" aria-current=\"page\"");
    }
    out.push_str(">Play</a>\n</nav>\n<div class=\"mast-actions\">\n");
    out.push_str(
        "<button id=\"cmd-open\" class=\"cmd-trigger\" type=\"button\" aria-label=\"Quick search\"><svg viewBox=\"0 0 16 16\" width=\"14\" height=\"14\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"1.6\" aria-hidden=\"true\"><circle cx=\"7\" cy=\"7\" r=\"4.5\"/><path d=\"M10.5 10.5L14 14\" stroke-linecap=\"round\"/></svg><span>Search</span><kbd>/</kbd></button>\n",
    );
    out.push_str(
        "<button id=\"theme-toggle\" class=\"theme-btn\" type=\"button\" title=\"Toggle theme\" aria-label=\"Toggle light or dark theme\"><svg class=\"ico-sun\" viewBox=\"0 0 16 16\" width=\"15\" height=\"15\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"1.5\" stroke-linecap=\"round\" aria-hidden=\"true\"><circle cx=\"8\" cy=\"8\" r=\"2.8\"/><path d=\"M8 1.5v1.6M8 12.9v1.6M1.5 8h1.6M12.9 8h1.6M3.4 3.4l1.1 1.1M11.5 11.5l1.1 1.1M12.6 3.4l-1.1 1.1M4.5 11.5l-1.1 1.1\"/></svg><svg class=\"ico-moon\" viewBox=\"0 0 16 16\" width=\"15\" height=\"15\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"1.5\" stroke-linecap=\"round\" aria-hidden=\"true\"><path d=\"M13.2 9.6A5.4 5.4 0 0 1 6.4 2.8a5.4 5.4 0 1 0 6.8 6.8Z\"/></svg></button>\n",
    );
    out.push_str("</div>\n</div>\n</header>\n");
}

fn render_footer(out: &mut String, site: &model::DocSite, root_rel: str) {
    let is_superc = site.name.as_str() == "Super-C";
    let book_idx = first_book_guide(site);
    out.push_str(
        "<footer class=\"site-footer\">\n<div class=\"footer-inner\">\n<div class=\"footer-brand\">\n<a class=\"footer-logo\" href=\"",
    );
    out.push_str(root_rel);
    out.push_str("index.html\">");
    push_html_esc(out, &site.name);
    out.push_str("</a>\n<p class=\"footer-copy\">");
    if is_superc {
        out.push_str("Self-hosted native systems language. Zero LLVM, libc only, Apache-2.0 licensed.");
    } else {
        out.push_str("Static documentation generated by Super-C.");
    }
    out.push_str(
        "</p>\n</div>\n<nav class=\"footer-links\" aria-label=\"Footer\">\n<div class=\"footer-col\">\n<span class=\"footer-col-title\">Documentation</span>\n",
    );
    if book_idx >= 0 {
        out.push_str("<a href=\"");
        out.push_str(root_rel);
        push_html_esc(out, &site.guides.at(book_idx as usize).page);
        out.push_str("\">The Book</a>\n");
    }
    out.push_str("<a href=\"");
    out.push_str(root_rel);
    out.push_str("index.html#modules\">API Modules</a>\n<a href=\"");
    out.push_str(root_rel);
    out.push_str("play.html\">Playground</a>\n<a href=\"");
    out.push_str(root_rel);
    out.push_str("search.html\">Search</a>\n</div>\n");
    if is_superc {
        out.push_str("<div class=\"footer-col\">\n<span class=\"footer-col-title\">Evaluate</span>\n<a href=\"");
        out.push_str(root_rel);
        out.push_str("compare.html\">Compare</a>\n<a href=\"");
        out.push_str(root_rel);
        out.push_str("benchmarks.html\">Benchmarks</a>\n<a href=\"");
        out.push_str(root_rel);
        out.push_str("install.html\">Install</a>\n<a href=\"");
        out.push_str(root_rel);
        out.push_str(
            "status.html\">Status &amp; Roadmap</a>\n</div>\n<div class=\"footer-col\">\n<span class=\"footer-col-title\">Project</span>\n<a href=\"https://github.com/AntoineBastide47/super-c\" target=\"_blank\" rel=\"noopener\">GitHub</a>\n<a href=\"https://github.com/AntoineBastide47/super-c/releases\" target=\"_blank\" rel=\"noopener\">Releases</a>\n<a href=\"https://github.com/AntoineBastide47/super-c/blob/main/LICENSE\" target=\"_blank\" rel=\"noopener\">Apache-2.0 License</a>\n<a href=\"",
        );
        out.push_str(root_rel);
        out.push_str("llms.txt\">llms.txt</a>\n</div>\n");
    } else {
        out.push_str("<div class=\"footer-col\">\n<span class=\"footer-col-title\">Exports</span>\n<a href=\"");
        out.push_str(root_rel);
        out.push_str("llms.txt\">llms.txt</a>\n</div>\n");
    }
    out.push_str("</nav>\n</div>\n</footer>\n");
}

fn push_chapter_num(out: &mut String, idx: usize) {
    let n = idx + 1;
    if n < 10 {
        out.push_byte(b'0');
    }
    out.push_u64(n as u64);
}

struct ModTreeNode {
    name: String,
    full_path: String,
    mod_idx: i64,
    children: Vector<usize>,
    sub_mods: usize,
    sub_defs: usize,
}

const fn str_lt(a: str, b: str) bool {
    let n = if a.len() < b.len() {
        a.len()
    } else {
        b.len()
    };
    for i in 0..n {
        if a[i] != b[i] {
            return a[i] < b[i];
        }
    }
    return a.len() < b.len();
}

const fn node_contains_mod(full_path: str, active_mod: str) bool {
    if full_path.len() == 0 || active_mod.len() == 0 {
        return false;
    }
    if active_mod == full_path {
        return true;
    }
    return active_mod.starts_with(full_path) && active_mod.len() > full_path.len() + 1 && active_mod[full_path.len()] == b':' && active_mod[full_path.len() + 1] == b':';
}

fn mod_tree_child(nodes: &mut Vector<ModTreeNode>, parent: usize, seg: str, full: str) usize {
    let n_children = nodes.at(parent).children.len();
    for ci in 0..n_children {
        let idx = *nodes.at(parent).children.at(ci);
        if nodes.at(idx).name.as_str() == seg {
            return idx;
        }
    }
    let idx = nodes.len();
    nodes.push(
        ModTreeNode {
            name: String::from_str(seg),
            full_path: String::from_str(full),
            mod_idx: -1,
            children: Vector::<usize>::new(),
            sub_mods: 0,
            sub_defs: 0,
        },
    );
    nodes.index_mut(parent).children.push(idx);
    return idx;
}

fn mod_tree_finalize(site: &model::DocSite, nodes: &mut Vector<ModTreeNode>, idx: usize, depth: usize) {
    if depth > 64 {
        return;
    }
    let n_children = nodes.at(idx).children.len();
    for ci in 0..n_children {
        let ch = *nodes.at(idx).children.at(ci);
        mod_tree_finalize(site, nodes, ch, depth + 1);
    }
    for i in 1..n_children {
        let key = *nodes.at(idx).children.at(i);
        let key_dir = nodes.at(key).children.len() != 0;
        let mut j = i;
        while j > 0 {
            let prev = *nodes.at(idx).children.at(j - 1);
            let prev_dir = nodes.at(prev).children.len() != 0;
            let before = if key_dir != prev_dir {
                key_dir
            } else {
                str_lt(&nodes.at(key).name, &nodes.at(prev).name)
            };
            if !before {
                break;
            }
            *nodes.index_mut(idx).children.index_mut(j) = prev;
            j -= 1;
        }
        *nodes.index_mut(idx).children.index_mut(j) = key;
    }
    let mi = nodes.at(idx).mod_idx;
    let mut mods: usize = if mi >= 0 {
        1
    } else {
        0
    };
    let mut defs: usize = if mi >= 0 {
        site.modules.at(mi as usize).items.len()
    } else {
        0
    };
    for ci in 0..n_children {
        let ch = *nodes.at(idx).children.at(ci);
        mods += nodes.at(ch).sub_mods;
        defs += nodes.at(ch).sub_defs;
    }
    nodes.index_mut(idx).sub_mods = mods;
    nodes.index_mut(idx).sub_defs = defs;
}

const fn is_std_mod(m: &model::DocModule) bool {
    let mp = m.path.as_str();
    return m.is_std || mp.starts_with("std::") || mp == "std";
}

fn build_mod_tree(site: &model::DocSite, want_std: i32) Vector<ModTreeNode> {
    let mut nodes = Vector::<ModTreeNode>::new();
    nodes.push(
        ModTreeNode {
            name: String::new(),
            full_path: String::new(),
            mod_idx: -1,
            children: Vector::<usize>::new(),
            sub_mods: 0,
            sub_defs: 0,
        },
    );
    for mi in 0..site.modules.len() {
        let m = site.modules.at(mi);
        let mp = m.path.as_str();
        let is_std = is_std_mod(m);
        if want_std == 1 && !is_std {
            continue;
        }
        if want_std == 2 && is_std {
            continue;
        }
        if mp.len() == 0 {
            let idx = mod_tree_child(&mut nodes, 0, "root", "");
            nodes.index_mut(idx).mod_idx = mi as i64;
            continue;
        }
        let mut cur: usize = 0;
        let mut seg_start: usize = 0;
        let mut i: usize = 0;
        while i <= mp.len() {
            let at_sep = i + 1 < mp.len() && mp[i] == b':' && mp[i + 1] == b':';
            let at_end = i == mp.len();
            if at_sep || at_end {
                if i > seg_start {
                    let seg = mp.slice(seg_start, i);
                    let full = mp.slice(0, i);
                    cur = mod_tree_child(&mut nodes, cur, seg, full);
                }
                if at_sep {
                    i += 2;
                    seg_start = i;
                } else {
                    break;
                }
            } else {
                i += 1;
            }
        }
        nodes.index_mut(cur).mod_idx = mi as i64;
    }
    mod_tree_finalize(site, &mut nodes, 0, 0);
    return nodes;
}

struct ModTrees {
    all: Vector<ModTreeNode>,
    std_tree: Vector<ModTreeNode>,
    proj_tree: Vector<ModTreeNode>,
    split: bool,
}

fn build_mod_trees(site: &model::DocSite) ModTrees {
    let all = build_mod_tree(site, 0);
    let mut has_std = false;
    let mut has_proj = false;
    for mi in 0..site.modules.len() {
        if is_std_mod(site.modules.at(mi)) {
            has_std = true;
        } else {
            has_proj = true;
        }
    }
    let split = has_std && has_proj;
    let std_tree = if split {
        build_mod_tree(site, 1)
    } else {
        Vector::<ModTreeNode>::new()
    };
    let proj_tree = if split {
        build_mod_tree(site, 2)
    } else {
        Vector::<ModTreeNode>::new()
    };
    return ModTrees { all: all, std_tree: std_tree, proj_tree: proj_tree, split: split };
}

const fn tree_has_folders(nodes: &Vector<ModTreeNode>, root_idx: usize) bool {
    let r = nodes.at(root_idx);
    for ci in 0..r.children.len() {
        if nodes.at(*r.children.at(ci)).children.len() != 0 {
            return true;
        }
    }
    return false;
}

fn render_sidebar_tree_nodes(
    out: &mut String,
    site: &model::DocSite,
    nodes: &Vector<ModTreeNode>,
    parent: usize,
    active_mod: str,
    root_rel: str,
    expand_small: bool,
    depth: usize,
) {
    if depth > 64 {
        return;
    }
    let chs = &nodes.at(parent).children;
    for ci in 0..chs.len() {
        let idx = *chs.at(ci);
        let nd = nodes.at(idx);
        let is_active = nd.mod_idx >= 0 && active_mod.len() != 0 && site.modules.at(nd.mod_idx as usize).path.as_str() == active_mod;
        if nd.children.len() == 0 {
            if nd.mod_idx < 0 {
                continue;
            }
            let m = site.modules.at(nd.mod_idx as usize);
            out.push_str("<li class=\"tree-leaf");
            if is_active {
                out.push_str(" active");
            }
            out.push_str("\"><a href=\"");
            out.push_str(root_rel);
            push_html_esc(out, &m.page);
            out.push_str("\" title=\"");
            if m.path.len() != 0 {
                push_html_esc(out, &m.path);
            } else {
                out.push_str("root");
            }
            out.push_str("\">");
            push_html_esc(out, &nd.name);
            out.push_str("</a></li>\n");
        } else {
            let open = expand_small || node_contains_mod(&nd.full_path, active_mod);
            out.push_str("<li class=\"tree-branch\"><details class=\"tree-dir\" data-default-open=\"");
            out.push_str(
                if open {
                    "1"
                } else {
                    "0"
                },
            );
            out.push_str("\"");
            if open {
                out.push_str(" open");
            }
            out.push_str("><summary class=\"tree-summary");
            if is_active {
                out.push_str(" active");
            }
            out.push_str("\"><span class=\"tree-chev\" aria-hidden=\"true\"></span>");
            if nd.mod_idx >= 0 {
                let m = site.modules.at(nd.mod_idx as usize);
                out.push_str("<a class=\"tree-link\" href=\"");
                out.push_str(root_rel);
                push_html_esc(out, &m.page);
                out.push_str("\" title=\"");
                push_html_esc(out, &m.path);
                out.push_str("\">");
                push_html_esc(out, &nd.name);
                out.push_str("</a>");
            } else {
                out.push_str("<span class=\"tree-folder\" title=\"");
                push_html_esc(out, &nd.full_path);
                out.push_str("\">");
                push_html_esc(out, &nd.name);
                out.push_str("</span>");
            }
            out.push_str("<span class=\"tree-count\">");
            out.push_u64(nd.sub_mods as u64);
            out.push_str("</span></summary>\n<ul class=\"tree-children\">\n");
            render_sidebar_tree_nodes(out, site, nodes, idx, active_mod, root_rel, expand_small, depth + 1);
            out.push_str("</ul>\n</details></li>\n");
        }
    }
}

fn render_code_tree_nodes(
    out: &mut String,
    site: &model::DocSite,
    nodes: &Vector<ModTreeNode>,
    parent: usize,
    open_top: bool,
    open_all: bool,
    depth: usize,
) {
    if depth > 64 {
        return;
    }
    let chs = &nodes.at(parent).children;
    for ci in 0..chs.len() {
        let idx = *chs.at(ci);
        let nd = nodes.at(idx);
        if nd.children.len() == 0 {
            if nd.mod_idx < 0 {
                continue;
            }
            let m = site.modules.at(nd.mod_idx as usize);
            let mname = if m.path.len() != 0 {
                m.path.as_str()
            } else {
                "root"
            };
            out.push_str("<a class=\"code-row\" data-mod=\"");
            push_html_esc(out, mname);
            out.push_str("\" href=\"");
            push_html_esc(out, &m.page);
            out.push_str("\" title=\"");
            push_html_esc(out, mname);
            out.push_str("\"><div class=\"code-row-head\"><code>");
            push_html_esc(out, &nd.name);
            out.push_str("</code><span class=\"code-row-count\">");
            out.push_u64(m.items.len() as u64);
            out.push_str(
                if m.items.len() == 1 {
                    " definition"
                } else {
                    " definitions"
                },
            );
            out.push_str("</span></div>");
            if m.doc.summary.len() != 0 {
                out.push_str("<div class=\"code-row-sum\">");
                push_inline_md(out, &m.doc.summary, site, "");
                out.push_str("</div>");
            }
            out.push_str("</a>\n");
        } else {
            let open = open_all || open_top && depth == 0;
            out.push_str("<details class=\"code-tree-dir\" data-mod=\"");
            push_html_esc(out, &nd.full_path);
            out.push_str("\" data-default-open=\"");
            out.push_str(
                if open {
                    "1"
                } else {
                    "0"
                },
            );
            out.push_str("\"");
            if open {
                out.push_str(" open");
            }
            out.push_str(
                "><summary class=\"code-tree-summary\"><div class=\"code-tree-head\"><span class=\"tree-chev\" aria-hidden=\"true\"></span>",
            );
            if nd.mod_idx >= 0 {
                let m = site.modules.at(nd.mod_idx as usize);
                out.push_str("<a class=\"code-tree-link\" href=\"");
                push_html_esc(out, &m.page);
                out.push_str("\" title=\"");
                push_html_esc(out, &m.path);
                out.push_str("\"><code>");
                push_html_esc(out, &nd.name);
                out.push_str("</code></a>");
            } else {
                out.push_str("<code class=\"code-tree-name\" title=\"");
                push_html_esc(out, &nd.full_path);
                out.push_str("\">");
                push_html_esc(out, &nd.name);
                out.push_str("</code>");
            }
            out.push_str("<span class=\"code-row-count\">");
            out.push_u64(nd.sub_mods as u64);
            out.push_str(
                if nd.sub_mods == 1 {
                    " module &middot; "
                } else {
                    " modules &middot; "
                },
            );
            out.push_u64(nd.sub_defs as u64);
            out.push_str(
                if nd.sub_defs == 1 {
                    " definition"
                } else {
                    " definitions"
                },
            );
            out.push_str("</span></div>");
            if nd.mod_idx >= 0 {
                let m = site.modules.at(nd.mod_idx as usize);
                if m.doc.summary.len() != 0 {
                    out.push_str("<div class=\"code-row-sum\">");
                    push_inline_md(out, &m.doc.summary, site, "");
                    out.push_str("</div>");
                }
            }
            out.push_str("</summary>\n<div class=\"code-tree-children\">\n");
            render_code_tree_nodes(out, site, nodes, idx, open_top, open_all, depth + 1);
            out.push_str("</div>\n</details>\n");
        }
    }
}

const fn is_book_guide(rel: str) bool {
    return rel.starts_with("book/");
}

const fn first_book_guide(site: &model::DocSite) i64 {
    for i in 0..site.guides.len() {
        if is_book_guide(&site.guides.at(i).rel_path) {
            return i as i64;
        }
    }
    return -1;
}

const fn first_non_book_guide(site: &model::DocSite) i64 {
    for i in 0..site.guides.len() {
        if !is_book_guide(&site.guides.at(i).rel_path) {
            return i as i64;
        }
    }
    return -1;
}

const fn book_chapter_key(rel: str) str {
    if !rel.starts_with("book/") {
        return "";
    }
    let rest = rel.slice(5, rel.len());
    for i in 0..rest.len() {
        if rest[i] == b'/' {
            return rest.slice(0, i);
        }
    }
    return "";
}

const fn is_ascii_digits(s: str) bool {
    if s.len() == 0 {
        return false;
    }
    for i in 0..s.len() {
        if s[i] < b'0' || s[i] > b'9' {
            return false;
        }
    }
    return true;
}

const fn is_chapter_acronym(w: str) bool {
    return w == "cli" || w == "simd" || w == "ffi" || w == "api" || w == "io" || w == "ir" || w == "lir" || w == "asm" || w == "c" || w == "c11";
}

const fn is_chapter_minor(w: str) bool {
    return w == "and" || w == "or" || w == "of" || w == "in" || w == "to" || w == "for" || w == "the";
}

fn format_chapter_label(key: str) String {
    let mut out = String::with_capacity(key.len() + 4);
    let mut i: usize = 0;
    let mut word_idx: usize = 0;
    let mut after_num = false;
    while i < key.len() {
        while i < key.len() && (key[i] == b'-' || key[i] == b'_') {
            i += 1;
        }
        let start = i;
        while i < key.len() && key[i] != b'-' && key[i] != b'_' {
            i += 1;
        }
        if start == i {
            break;
        }
        let tok = key.slice(start, i);
        if word_idx == 0 && is_ascii_digits(tok) {
            out.push_str(tok);
            out.push_str(". ");
            after_num = true;
            word_idx += 1;
            continue;
        }
        if out.len() != 0 && !after_num {
            out.push_byte(b' ');
        }
        after_num = false;
        let first_word = word_idx == 0 || word_idx == 1 && out.as_str().ends_with(". ");
        if is_chapter_acronym(tok) {
            for k in 0..tok.len() {
                let c = tok[k];
                if c >= b'a' && c <= b'z' {
                    out.push_byte(c - 32);
                } else {
                    out.push_byte(c);
                }
            }
        } else if !first_word && is_chapter_minor(tok) {
            out.push_str(tok);
        } else {
            let c0 = tok[0];
            if c0 >= b'a' && c0 <= b'z' {
                out.push_byte(c0 - 32);
            } else {
                out.push_byte(c0);
            }
            if tok.len() > 1 {
                out.push_str(tok.slice(1, tok.len()));
            }
        }
        word_idx += 1;
    }
    return out;
}

fn render_sidebar_book_tree(out: &mut String, site: &model::DocSite, active_guide: str, root_rel: str) {
    let mut has_chapters = false;
    for i in 0..site.guides.len() {
        if book_chapter_key(&site.guides.at(i).rel_path).len() != 0 {
            has_chapters = true;
            break;
        }
    }
    out.push_str("<nav class=\"book-tree\"><div class=\"sidebar-head\"><h4>Book</h4>");
    if has_chapters {
        out.push_str(
            "<div class=\"tree-actions\"><button type=\"button\" class=\"tree-act-btn\" data-tree-toggle=\"open\" data-tree-target=\".book-tree\" title=\"Expand all\" aria-label=\"Expand all chapters\">+</button><button type=\"button\" class=\"tree-act-btn\" data-tree-toggle=\"close\" data-tree-target=\".book-tree\" title=\"Collapse all\" aria-label=\"Collapse all chapters\">&minus;</button></div>",
        );
    }
    out.push_str("</div><ul class=\"tree-list\">\n");

    let mut i: usize = 0;
    while i < site.guides.len() {
        let g = site.guides.at(i);
        if !is_book_guide(&g.rel_path) {
            i += 1;
            continue;
        }
        let chap = book_chapter_key(&g.rel_path);
        if chap.len() == 0 {
            let active = active_guide.len() != 0 && g.slug.as_str() == active_guide;
            out.push_str("<li class=\"tree-leaf");
            if active {
                out.push_str(" active");
            }
            out.push_str("\"><a href=\"");
            out.push_str(root_rel);
            push_html_esc(out, &g.page);
            out.push_str("\">");
            push_html_esc(out, &g.title);
            out.push_str("</a></li>\n");
            i += 1;
            continue;
        }
        let start = i;
        let mut contains_active = false;
        while i < site.guides.len() && book_chapter_key(&site.guides.at(i).rel_path) == chap {
            if active_guide.len() != 0 && site.guides.at(i).slug.as_str() == active_guide {
                contains_active = true;
            }
            i += 1;
        }
        let count = i - start;
        let label = format_chapter_label(chap);
        out.push_str("<li class=\"tree-branch\"><details class=\"tree-dir\" data-default-open=\"");
        out.push_str(
            if contains_active {
                "1"
            } else {
                "0"
            },
        );
        out.push_str("\"");
        if contains_active {
            out.push_str(" open");
        }
        out.push_str(
            "><summary class=\"tree-summary\"><span class=\"tree-chev\" aria-hidden=\"true\"></span><span class=\"tree-folder\" title=\"",
        );
        push_html_esc(out, &label);
        out.push_str("\">");
        push_html_esc(out, &label);
        out.push_str("</span><span class=\"tree-count\">");
        out.push_u64(count as u64);
        out.push_str("</span></summary>\n<ul class=\"tree-children\">\n");
        for j in start..i {
            let sg = site.guides.at(j);
            let active = active_guide.len() != 0 && sg.slug.as_str() == active_guide;
            out.push_str("<li class=\"tree-leaf");
            if active {
                out.push_str(" active");
            }
            out.push_str("\"><a href=\"");
            out.push_str(root_rel);
            push_html_esc(out, &sg.page);
            out.push_str("\" title=\"");
            push_html_esc(out, &sg.title);
            out.push_str("\">");
            push_html_esc(out, &sg.title);
            out.push_str("</a></li>\n");
        }
        out.push_str("</ul>\n</details></li>\n");
    }
    out.push_str("</ul></nav>\n");
}

fn render_sidebar_mod_nav(
    out: &mut String,
    site: &model::DocSite,
    tree: &Vector<ModTreeNode>,
    heading: str,
    nav_cls: str,
    target_sel: str,
    active_mod: str,
    root_rel: str,
) {
    out.push_str("<nav class=\"");
    out.push_str(nav_cls);
    out.push_str("\"><div class=\"sidebar-head\"><h4>");
    push_html_esc(out, heading);
    out.push_str("</h4>");
    if tree_has_folders(tree, 0) {
        out.push_str(
            "<div class=\"tree-actions\"><button type=\"button\" class=\"tree-act-btn\" data-tree-toggle=\"open\" data-tree-target=\"",
        );
        out.push_str(target_sel);
        out.push_str("\" title=\"Expand all\" aria-label=\"Expand all ");
        push_html_esc(out, heading);
        out.push_str(
            "\">+</button><button type=\"button\" class=\"tree-act-btn\" data-tree-toggle=\"close\" data-tree-target=\"",
        );
        out.push_str(target_sel);
        out.push_str("\" title=\"Collapse all\" aria-label=\"Collapse all ");
        push_html_esc(out, heading);
        out.push_str("\">&minus;</button></div>");
    }
    out.push_str("</div><ul class=\"tree-list\">\n");
    render_sidebar_tree_nodes(out, site, tree, 0, active_mod, root_rel, tree.at(0).sub_mods <= 12, 0);
    out.push_str("</ul></nav>\n");
}

fn render_sidebar(
    out: &mut String,
    site: &model::DocSite,
    trees: &ModTrees,
    active_mod: str,
    active_guide: str,
    root_rel: str,
    m_opt: i64,
) {
    out.push_str("<aside class=\"sidebar\">\n");
    out.push_str(
        "<div class=\"search-box\"><input id=\"doc-search\" type=\"search\" placeholder=\"Filter or press /\" autocomplete=\"off\" aria-label=\"Search documentation\"></div>\n",
    );
    out.push_str("<div id=\"search-results\" class=\"search-results\" hidden></div>\n");

    if m_opt >= 0 {
        let m = site.modules.at(m_opt as usize);
        if m.items.len() != 0 {
            out.push_str("<nav class=\"toc-section\"><h4>On This Page</h4><ul>\n");
            for ii in 0..m.items.len() {
                let it = m.items.at(ii);
                out.push_str("<li><a href=\"#");
                push_html_esc(out, &it.anchor);
                out.push_str("\"><span class=\"toc-kind\">");
                out.push_str(model::item_kind_name(it.kind));
                out.push_str("</span> ");
                push_html_esc(out, &it.name);
                out.push_str("</a></li>\n");
            }
            out.push_str("</ul></nav>\n");
        }
    }

    if first_book_guide(site) >= 0 {
        render_sidebar_book_tree(out, site, active_guide, root_rel);
    }

    if first_non_book_guide(site) >= 0 {
        out.push_str("<nav class=\"guide-tree\"><h4>Guides</h4><ul>\n");
        let mut ord: usize = 0;
        for gi in 0..site.guides.len() {
            let g = site.guides.at(gi);
            if is_book_guide(&g.rel_path) {
                continue;
            }
            let active = active_guide.len() != 0 && g.slug.as_str() == active_guide;
            out.push_str("<li");
            if active {
                out.push_str(" class=\"active\"");
            }
            out.push_str("><a href=\"");
            out.push_str(root_rel);
            push_html_esc(out, &g.page);
            out.push_str("\"><span class=\"chap-num\">");
            push_chapter_num(out, ord);
            out.push_str("</span>");
            push_html_esc(out, &g.title);
            out.push_str("</a></li>\n");
            ord += 1;
        }
        out.push_str("</ul></nav>\n");
    }

    if trees.split {
        render_sidebar_mod_nav(
            out,
            site,
            &trees.std_tree,
            "Standard Library",
            "mod-tree mod-tree-std",
            ".mod-tree-std",
            active_mod,
            root_rel,
        );
        render_sidebar_mod_nav(
            out,
            site,
            &trees.proj_tree,
            "Project Modules",
            "mod-tree mod-tree-proj",
            ".mod-tree-proj",
            active_mod,
            root_rel,
        );
    } else {
        render_sidebar_mod_nav(out, site, &trees.all, "Modules", "mod-tree", ".mod-tree", active_mod, root_rel);
    }
    out.push_str("</aside>\n");
}

fn render_index_html(site: &model::DocSite, trees: &ModTrees) String {
    let mut out = String::with_capacity(16384);
    let book_start = first_book_guide(site);
    let guide_start = first_non_book_guide(site);
    let mut book_pages: usize = 0;
    let mut book_chapters: usize = 0;
    let mut non_book_guides: usize = 0;
    let mut prev_chap = "";
    for gi in 0..site.guides.len() {
        let g = site.guides.at(gi);
        if is_book_guide(&g.rel_path) {
            book_pages += 1;
            let chap = book_chapter_key(&g.rel_path);
            if chap.len() != 0 && chap != prev_chap {
                book_chapters += 1;
                prev_chap = chap;
            }
        } else {
            non_book_guides += 1;
        }
    }
    let is_superc = site.name.as_str() == "Super-C";
    let mut home_title = site.name.clone();
    if is_superc {
        home_title = String::from_str("Super-C: Native Systems Language with Static Proofs");
    }
    let home_desc = if is_superc {
        "Super-C is a self-hosted, zero-LLVM systems language with RAII ownership, compile-time contract proofs, M:N concurrency, portable SIMD, and direct ARM64/x86-64/Wasm codegen."
    } else {
        "Static documentation, guides, API reference, and interactive WebAssembly playground."
    };
    let home_jsonld = build_home_jsonld(&site.name, is_superc, home_desc);

    render_html_head(&mut out, site, &home_title, home_desc, "index.html", "website", false, "", &home_jsonld);
    render_masthead(&mut out, site, "", "home");
    out.push_str(
        "<div class=\"layout layout-home\">\n<div id=\"index-drawer-backdrop\" class=\"drawer-backdrop\" hidden></div>\n<div id=\"index-drawer\" class=\"home-drawer\">\n<div class=\"drawer-head\"><span>Index</span><button id=\"index-drawer-close\" class=\"drawer-close\" type=\"button\" aria-label=\"Close index\">&times;</button></div>\n",
    );
    render_sidebar(&mut out, site, trees, "", "", "", -1);
    out.push_str(
        "</div>\n<main class=\"content landing\" id=\"top\">\n<section class=\"home-stage\">\n<div class=\"stage-aura\" aria-hidden=\"true\"></div>\n<div class=\"stage-grid\" aria-hidden=\"true\"></div>\n<div class=\"stage-inner\">\n<h1>",
    );
    if is_superc {
        out.push_str("C&rsquo;s metal.<br><em>Provably safe.</em>");
    } else {
        push_html_esc(&mut out, &site.name);
    }
    out.push_str("</h1>\n");

    if is_superc {
        out.push_str(
            M"(<div class="hero-install"><a id="sc-hero-install" class="btn btn-primary" href="install.html">Install Super-C</a></div>
<div id="home-pipeline" class="home-pipeline">
  <div class="pipe-glow" aria-hidden="true"></div>
  <div class="pipe-rail" role="tablist" aria-label="Super-C compiler pipeline">
    <div class="pipe-spine" aria-hidden="true"><div id="sc-pipe-fill" class="pipe-spine-fill" style="width:0%"></div></div>
    <button type="button" class="pipe-node active" role="tab" aria-selected="true" data-stage="0">
      <span class="pipe-num">01</span>
      <span class="pipe-dot" aria-hidden="true"></span>
      <span class="pipe-name">Parse &amp; Typecheck</span>
      <span class="pipe-sub">AST &middot; HIR &middot; Freeze</span>
    </button>
    <button type="button" class="pipe-node" role="tab" aria-selected="false" data-stage="1">
      <span class="pipe-num">02</span>
      <span class="pipe-dot" aria-hidden="true"></span>
      <span class="pipe-name">Borrow &amp; Proofs</span>
      <span class="pipe-sub">Core IR &middot; Loans &middot; Solver</span>
    </button>
    <button type="button" class="pipe-node" role="tab" aria-selected="false" data-stage="2">
      <span class="pipe-num">03</span>
      <span class="pipe-dot" aria-hidden="true"></span>
      <span class="pipe-name">Lower to LIR</span>
      <span class="pipe-sub">InstGraph &middot; BCE &middot; H2S</span>
    </button>
    <button type="button" class="pipe-node" role="tab" aria-selected="false" data-stage="3">
      <span class="pipe-num">04</span>
      <span class="pipe-dot" aria-hidden="true"></span>
      <span class="pipe-name">LIR Optimize</span>
      <span class="pipe-sub">Select &middot; Fold &middot; CT Check</span>
    </button>
    <button type="button" class="pipe-node" role="tab" aria-selected="false" data-stage="4">
      <span class="pipe-num">05</span>
      <span class="pipe-dot" aria-hidden="true"></span>
      <span class="pipe-name">Native &amp; Link</span>
      <span class="pipe-sub">ARM64 &middot; x86-64 &middot; Wasm &middot; C11</span>
    </button>
  </div>
  <div class="pipe-detail">
    <div class="pipe-spec">
      <div class="pipe-spec-top">
        <span id="sc-pipe-step" class="pipe-step">STAGE 01 / 05</span>
        <span id="sc-pipe-badge" class="pipe-badge">Parallel AST &amp; HIR</span>
      </div>
      <h2 id="sc-pipe-title" class="pipe-title">Parse, Resolve &amp; Type Freeze</h2>
      <p id="sc-pipe-desc" class="pipe-desc">Reads user modules in parallel while loading the cached std prelude image, desugars language sugar into HIR per module, runs component-scheduled type inference, and freezes the package type table.</p>
      <dl id="sc-pipe-facts" class="pipe-facts">
        <div class="pipe-fact-row"><dt>Input</dt><dd>Source modules + cached std prelude image</dd></div>
        <div class="pipe-fact-row"><dt>Passes</dt><dd>@platform filter, resolve + HIR desugar, typecheck, freeze</dd></div>
        <div class="pipe-fact-row"><dt>Invariant</dt><dd>Semantic tables are immutable after typecheck</dd></div>
      </dl>
      <a id="sc-pipe-link" class="pipe-deep-link" href="guides/book-16-for-the-compiler-nerds-01-pipeline-and-ir.html">Read Ch. 16.1: Compiler Pipeline &amp; IR &rarr;</a>
    </div>
    <div class="pipe-artifact">
      <div class="pipe-art-head">
        <div class="pipe-art-title">
          <span id="sc-pipe-art-name" class="pipe-art-name">clamp_percent.spc</span>
          <span id="sc-pipe-art-tag" class="pipe-art-tag">Super-C Source</span>
        </div>
        <div id="sc-pipe-arch" class="pipe-arch-tabs" hidden>
          <button type="button" class="pipe-arch-btn active" data-arch="arm64">ARM64</button>
          <button type="button" class="pipe-arch-btn" data-arch="x64">x86-64</button>
        </div>
      </div>
      <div id="sc-pipe-view" class="pipe-view">
        <div class="pipe-src-grid"><div class="pipe-src-gutter" aria-hidden="true">1
2
3
4
5
6
7
8
9
10
11
12</div><div class="pipe-src-code">pub fn clamp_percent(x: i32, lo: i32, hi: i32) i32
    requires lo &lt;= hi
    ensures |r| r &gt;= lo &amp;&amp; r &lt;= hi
{
    if x &lt; lo { return lo; }
    if x &gt; hi { return hi; }
    return x;
}

pub fn main() i32 {
    return clamp_percent(140, 0, 100) - 100;
}</div></div>
      </div>
    </div>
  </div>
  <div class="pipe-foot">
    <div id="sc-pipe-trace" class="pipe-trace" aria-label="Lowering progression"><button type="button" class="pipe-trace-step active" data-stage="0">12 lines .spc</button><span class="pipe-trace-arrow" aria-hidden="true">&rarr;</span><button type="button" class="pipe-trace-step" data-stage="1">0 checks</button><span class="pipe-trace-arrow" aria-hidden="true">&rarr;</span><button type="button" class="pipe-trace-step" data-stage="2">15 LIR ops</button><span class="pipe-trace-arrow" aria-hidden="true">&rarr;</span><button type="button" class="pipe-trace-step" data-stage="3">5 Opt-LIR ops</button><span class="pipe-trace-arrow" aria-hidden="true">&rarr;</span><button type="button" class="pipe-trace-step" data-stage="4">5 ARM64 insns</button></div>
    <div class="pipe-foot-actions">
      <button type="button" id="sc-pipe-prev" class="pipe-nav-btn" aria-label="Previous stage" disabled>&larr; Prev</button>
      <button type="button" id="sc-pipe-next" class="pipe-nav-btn" aria-label="Next stage">Next &rarr;</button>
      <a id="sc-pipe-play" class="pipe-play-link" href="play.html">Open in Playground &rarr;</a>
    </div>
  </div>
</div>
)",
        );
    }

    out.push_str("</div>\n</section>\n");

    if is_superc {
        out.push_str(
            M"(<section class="home-pillars" aria-label="Compiler architecture">
  <div class="pillar">
    <div class="pillar-metric"><strong>0</strong><em>deps</em></div>
    <div class="pillar-title">Self-Hosted</div>
    <p>Links only libc. No LLVM, no CMake, no external runtime or parser generator.</p>
  </div>
  <div class="pillar">
    <div class="pillar-metric"><strong>4</strong><em>targets</em></div>
    <div class="pillar-title">Native Codegen</div>
    <p>Direct ARM64, x86-64, WebAssembly, and readable strict C11 from one IR.</p>
  </div>
  <div class="pillar">
    <div class="pillar-metric"><strong>2&times;</strong><em>fixpoint</em></div>
    <div class="pillar-title">Deterministic</div>
    <p>Byte-identical two-generation bootstrap verified across clean builds.</p>
  </div>
  <div class="pillar">
    <div class="pillar-metric"><strong>1</strong><em>binary</em></div>
    <div class="pillar-title">Complete Toolchain</div>
    <p>Compiler, formatter, linter, test runner, profiler, LSP, and doc site.</p>
  </div>
</section>
)",
        );
    } else {
        out.push_str("<div class=\"home-bands\"><div class=\"hero-colophon hero-colophon-center\">");
        if book_pages != 0 {
            out.push_str("<a href=\"");
            push_html_esc(&mut out, &site.guides.at(book_start as usize).page);
            out.push_str("\">");
            out.push_u64(book_pages as u64);
            out.push_str(
                if book_pages == 1 {
                    " book section"
                } else {
                    " book sections"
                },
            );
            out.push_str("</a><span class=\"colophon-sep\" aria-hidden=\"true\">&middot;</span>");
        } else if non_book_guides != 0 {
            out.push_str("<a href=\"");
            push_html_esc(&mut out, &site.guides.at(guide_start as usize).page);
            out.push_str("\">");
            out.push_u64(non_book_guides as u64);
            out.push_str(
                if non_book_guides == 1 {
                    " guide"
                } else {
                    " guides"
                },
            );
            out.push_str("</a><span class=\"colophon-sep\" aria-hidden=\"true\">&middot;</span>");
        }
        out.push_str("<a href=\"#modules\">");
        out.push_u64(site.modules.len() as u64);
        out.push_str(
            if site.modules.len() == 1 {
                " module"
            } else {
                " modules"
            },
        );
        if trees.split {
            out.push_str(" (");
            out.push_u64(trees.std_tree.at(0).sub_mods as u64);
            out.push_str(" std, ");
            out.push_u64(trees.proj_tree.at(0).sub_mods as u64);
            out.push_str(" project)");
        }
        out.push_str("</a><span class=\"colophon-sep\" aria-hidden=\"true\">&middot;</span><a href=\"search.html\">");
        out.push_u64(site.symbols.len() as u64);
        out.push_str(" indexed symbols</a></div></div>\n");
    }

    out.push_str("<div class=\"home-bands\">\n");
    if book_start >= 0 {
        out.push_str(
            "<section class=\"book-list\">\n<div class=\"band-rail\">\n<h2>The Book</h2>\n<p class=\"band-note\">",
        );
        if book_chapters != 0 {
            out.push_u64(book_chapters as u64);
            out.push_str(
                if book_chapters == 1 {
                    " chapter, "
                } else {
                    " chapters, "
                },
            );
        }
        out.push_u64(book_pages as u64);
        out.push_str(
            if book_pages == 1 {
                " section."
            } else {
                " sections."
            },
        );
        out.push_str("</p>\n<a class=\"band-link\" href=\"");
        push_html_esc(&mut out, &site.guides.at(book_start as usize).page);
        out.push_str(
            "\">Table of contents &rarr;</a>\n</div>\n<div class=\"band-body\">\n<div class=\"chapter-ledger\">\n",
        );
        let mut bi: usize = 0;
        let mut card_idx: usize = 0;
        while bi < site.guides.len() {
            let g = site.guides.at(bi);
            if !is_book_guide(&g.rel_path) {
                bi += 1;
                continue;
            }
            let chap = book_chapter_key(&g.rel_path);
            if chap.len() == 0 {
                bi += 1;
                continue;
            }
            let start = bi;
            while bi < site.guides.len() && book_chapter_key(&site.guides.at(bi).rel_path) == chap {
                bi += 1;
            }
            let count = bi - start;
            let first = site.guides.at(start);
            let label = format_chapter_label(chap);
            out.push_str("<a class=\"chapter-row\" href=\"");
            push_html_esc(&mut out, &first.page);
            out.push_str("\"><span class=\"chapter-row-idx\">");
            push_chapter_num(&mut out, card_idx);
            out.push_str("</span><span class=\"chapter-row-main\"><span class=\"chapter-row-title\">");
            push_html_esc(&mut out, &label);
            out.push_str("</span>");
            if first.summary.len() != 0 {
                out.push_str("<span class=\"chapter-row-sum\">");
                push_html_esc(&mut out, &first.summary);
                out.push_str("</span>");
            }
            out.push_str("</span><span class=\"chapter-row-meta\"><span class=\"chapter-row-num\">");
            out.push_u64(count as u64);
            out.push_str(
                if count == 1 {
                    " section"
                } else {
                    " sections"
                },
            );
            out.push_str("</span><span class=\"chapter-row-go\" aria-hidden=\"true\">&rarr;</span></span></a>\n");
            card_idx += 1;
        }
        if card_idx == 0 {
            let first = site.guides.at(book_start as usize);
            out.push_str("<a class=\"chapter-row\" href=\"");
            push_html_esc(&mut out, &first.page);
            out.push_str(
                "\"><span class=\"chapter-row-idx\">01</span><span class=\"chapter-row-main\"><span class=\"chapter-row-title\">",
            );
            push_html_esc(&mut out, &first.title);
            out.push_str(
                "</span></span><span class=\"chapter-row-meta\"><span class=\"chapter-row-go\" aria-hidden=\"true\">&rarr;</span></span></a>\n",
            );
        }
        out.push_str("</div>\n</div>\n</section>\n");
    }

    if guide_start >= 0 {
        out.push_str(
            "<section class=\"guide-list\">\n<div class=\"band-rail\">\n<h2>Guides</h2>\n<p class=\"band-note\">",
        );
        out.push_u64(non_book_guides as u64);
        out.push_str(
            if non_book_guides == 1 {
                " reference document."
            } else {
                " reference documents."
            },
        );
        out.push_str("</p>\n</div>\n<div class=\"band-body\">\n<div class=\"chapter-ledger\">\n");
        let mut ord: usize = 0;
        for gi in 0..site.guides.len() {
            let g = site.guides.at(gi);
            if is_book_guide(&g.rel_path) {
                continue;
            }
            out.push_str("<a class=\"chapter-row\" href=\"");
            push_html_esc(&mut out, &g.page);
            out.push_str("\"><span class=\"chapter-row-idx\">");
            push_chapter_num(&mut out, ord);
            out.push_str("</span><span class=\"chapter-row-main\"><span class=\"chapter-row-title\">");
            push_html_esc(&mut out, &g.title);
            out.push_str("</span>");
            if g.summary.len() != 0 {
                out.push_str("<span class=\"chapter-row-sum\">");
                push_html_esc(&mut out, &g.summary);
                out.push_str("</span>");
            }
            out.push_str(
                "</span><span class=\"chapter-row-meta\"><span class=\"chapter-row-go\" aria-hidden=\"true\">&rarr;</span></span></a>\n",
            );
            ord += 1;
        }
        out.push_str("</div>\n</div>\n</section>\n");
    }

    out.push_str(
        "<section id=\"modules\" class=\"mod-list\">\n<div class=\"band-rail\">\n<h2>Modules</h2>\n<p class=\"band-note\">",
    );
    out.push_u64(site.modules.len() as u64);
    out.push_str(
        if site.modules.len() == 1 {
            " documented namespace."
        } else {
            " documented namespaces."
        },
    );
    if trees.split {
        out.push_str(" (");
        out.push_u64(trees.std_tree.at(0).sub_mods as u64);
        out.push_str(" std, ");
        out.push_u64(trees.proj_tree.at(0).sub_mods as u64);
        out.push_str(" project)");
    }
    out.push_str("</p>\n");
    if tree_has_folders(&trees.all, 0) {
        out.push_str(
            "<div class=\"band-actions\"><button type=\"button\" class=\"tree-act-btn\" data-tree-toggle=\"open\" data-tree-target=\".mod-list\" title=\"Expand all\">Expand all</button><button type=\"button\" class=\"tree-act-btn\" data-tree-toggle=\"close\" data-tree-target=\".mod-list\" title=\"Collapse all\">Collapse all</button></div>\n",
        );
    }
    out.push_str("</div>\n<div class=\"band-body\">\n");
    if site.modules.len() == 0 {
        out.push_str("<p class=\"muted\">No documented modules found.</p>\n");
    } else {
        out.push_str("<div class=\"code-tree\">\n");
        render_code_tree_nodes(&mut out, site, &trees.all, 0, false, site.modules.len() <= 12, 0);
        out.push_str("</div>\n");
    }
    out.push_str("</div>\n</section>\n</div>\n</main>\n</div>\n");
    render_footer(&mut out, site, "");
    push_search_script(&mut out, "");
    out.push_str("</body>\n</html>\n");
    return out;
}

fn render_compare_page_html(site: &model::DocSite) String {
    let mut out = String::with_capacity(20480);
    let title = "Super-C vs C, C++, Rust, Zig, Go, and Odin - Super-C";
    let desc = "Compare Super-C against C, C++, Rust, Zig, Go, and Odin across memory safety, built-in compile-time proofs, M:N concurrency, custom allocators, portable SIMD, zero-LLVM codegen, and C interop.";
    let jsonld = build_article_jsonld(
        &site.name,
        true,
        "Super-C vs C, C++, Rust, Zig, Go, and Odin",
        desc,
        "compare.html",
        "",
        "",
        "",
    );
    render_html_head(&mut out, site, title, desc, "compare.html", "article", false, "", &jsonld);
    render_masthead(&mut out, site, "", "compare");
    out.push_str(pages::compare_main_html());
    render_footer(&mut out, site, "");
    push_search_script(&mut out, "");
    out.push_str("</body>\n</html>\n");
    return out;
}

fn render_install_page_html(site: &model::DocSite) String {
    let mut out = String::with_capacity(12288);
    let title = "Install Super-C (macOS, Linux, Windows, WASI) - Super-C";
    let desc = "Install the single self-hosted Super-C compiler binary on macOS ARM64, Linux x86-64/ARM64, Windows x86-64, or WebAssembly WASI with zero LLVM dependencies.";
    let jsonld = build_article_jsonld(&site.name, true, "Install Super-C", desc, "install.html", "", "", "");
    render_html_head(&mut out, site, title, desc, "install.html", "article", false, "", &jsonld);
    render_masthead(&mut out, site, "", "install");
    out.push_str(pages::install_main_html());
    render_footer(&mut out, site, "");
    push_search_script(&mut out, "");
    out.push_str("</body>\n</html>\n");
    return out;
}

fn render_benchmarks_page_html(site: &model::DocSite) String {
    let mut out = String::with_capacity(16384);
    let title = "Benchmarks: Compiler Speed & Native ARM64 Codegen - Super-C";
    let desc = "Measured 13-kernel native ARM64 a64gen benchmarks vs Clang 23.1.7 -O3 -flto=full (0.82x geomean, 12/13 wins), self-hosted release compiler speed (0.43 s 1-file edit), std::json vs simdjson/Glaze/yyjson/sonic-rs/Go sonic/orjson, and std::compress (LZ4, DEFLATE, gzip, zlib, Zstd) vs liblz4, libzstd, libdeflate, zlib-ng, and zlib.";
    let jsonld = build_article_jsonld(
        &site.name,
        true,
        "Super-C Benchmarks & Performance",
        desc,
        "benchmarks.html",
        "",
        "",
        "",
    );
    render_html_head(&mut out, site, title, desc, "benchmarks.html", "article", false, "", &jsonld);
    render_masthead(&mut out, site, "", "benchmarks");
    out.push_str(pages::benchmarks_main_html());
    render_footer(&mut out, site, "");
    push_search_script(&mut out, "");
    out.push_str("</body>\n</html>\n");
    return out;
}

fn render_status_page_html(site: &model::DocSite) String {
    let mut out = String::with_capacity(16384);
    let title = "Status & Roadmap - Super-C";
    let desc = "Super-C target support matrix across 11 OS/architecture pairs, self-hosted fixpoint verification status, engineering roadmap timeline, and Apache-2.0 license.";
    let jsonld = build_article_jsonld(&site.name, true, "Super-C Status & Roadmap", desc, "status.html", "", "", "");
    render_html_head(&mut out, site, title, desc, "status.html", "article", false, "", &jsonld);
    render_masthead(&mut out, site, "", "status");
    out.push_str(pages::status_main_html());
    render_footer(&mut out, site, "");
    push_search_script(&mut out, "");
    out.push_str("</body>\n</html>\n");
    return out;
}

fn render_search_page_html(site: &model::DocSite) String {
    let mut out = String::with_capacity(4096);
    let mut title = String::from_str("Search - ");
    title.push_string(&site.name);
    let desc = "Search guides, standard library modules, structs, enums, interfaces, functions, and methods.";
    render_html_head(&mut out, site, &title, desc, "search.html", "website", true, "", "");
    render_masthead(&mut out, site, "", "search");
    out.push_str(
        "<main class=\"content narrow search-shell\" id=\"top\">\n<header class=\"search-hero\">\n<div class=\"search-hero-left\">\n<div class=\"hero-overline\"><span class=\"overline-rule\" aria-hidden=\"true\"></span><span>Client-Side Index</span></div>\n<h1>Search</h1>\n</div>\n<p class=\"search-corpus\">",
    );
    out.push_u64(site.modules.len() as u64);
    out.push_str(
        if site.modules.len() == 1 {
            " module &middot; "
        } else {
            " modules &middot; "
        },
    );
    out.push_u64(site.symbols.len() as u64);
    out.push_str(" symbols</p>\n</header>\n");
    out.push_str(
        M"(<div class="search-bar">
  <svg class="search-input-ico" viewBox="0 0 18 18" width="18" height="18" fill="none" stroke="currentColor" stroke-width="1.6" aria-hidden="true"><circle cx="8" cy="8" r="5.2"/><path d="M12 12L16 16" stroke-linecap="round"/></svg>
  <input id="page-search-input" type="search" placeholder="Type a module, struct, function, method, or guide..." autocomplete="off" autofocus aria-label="Search documentation">
  <button id="page-search-clear" class="search-clear-btn" type="button" hidden aria-label="Clear search">&times;</button>
</div>
<div id="page-search-kinds" class="kind-pills" role="group" aria-label="Filter by kind">
  <button type="button" class="kind-pill active" data-kind=""><span>All</span><span class="kind-count"></span></button>
  <button type="button" class="kind-pill" data-kind="guide"><span>Guides</span><span class="kind-count"></span></button>
  <button type="button" class="kind-pill" data-kind="module"><span>Modules</span><span class="kind-count"></span></button>
  <button type="button" class="kind-pill" data-kind="struct"><span>Structs</span><span class="kind-count"></span></button>
  <button type="button" class="kind-pill" data-kind="enum"><span>Enums</span><span class="kind-count"></span></button>
  <button type="button" class="kind-pill" data-kind="interface"><span>Interfaces</span><span class="kind-count"></span></button>
  <button type="button" class="kind-pill" data-kind="fn"><span>Functions</span><span class="kind-count"></span></button>
  <button type="button" class="kind-pill" data-kind="method"><span>Methods</span><span class="kind-count"></span></button>
  <button type="button" class="kind-pill" data-kind="const"><span>Constants</span><span class="kind-count"></span></button>
</div>
<div class="search-meta-bar">
  <div id="page-search-meta" class="muted search-page-meta"></div>
  <div class="search-keys" aria-hidden="true"><span><kbd>&uarr;</kbd><kbd>&darr;</kbd> navigate</span><span><kbd>&crarr;</kbd> open</span><span><kbd>Esc</kbd> clear</span></div>
</div>
<div id="page-search-results" class="search-page-results"></div>
</main>
)",
    );
    render_footer(&mut out, site, "");
    push_search_script(&mut out, "");
    out.push_str("</body>\n</html>\n");
    return out;
}

fn render_play_page_html(site: &model::DocSite, has_wasm: bool, worker_url: str) String {
    let mut out = String::with_capacity(6144);
    let mut title = String::from_str("Playground - ");
    title.push_string(&site.name);
    let is_superc = site.name.as_str() == "Super-C";
    let desc = if is_superc {
        "Run, lint, benchmark, and inspect LIR and native ARM64/x86-64 assembly for Super-C directly in your browser using the zero-server WebAssembly compiler."
    } else {
        "Interactive browser playground compiled with WebAssembly."
    };
    let jsonld = build_article_jsonld(&site.name, is_superc, &title, desc, "play.html", "", "", "");
    render_html_head(&mut out, site, &title, desc, "play.html", "website", false, "", &jsonld);
    render_masthead(&mut out, site, "", "play");
    let body = play::play_main_html(has_wasm, worker_url);
    out.push_string(&body);
    push_search_script(&mut out, "");
    out.push_str("<script defer src=\"");
    push_asset_url(&mut out, "", "play.js", ast::fnv(play::play_js()));
    out.push_str("\"></script>\n</body>\n</html>\n");
    return out;
}

fn render_module_section(
    out: &mut String,
    site: &model::DocSite,
    m: &model::DocModule,
    title: str,
    kind_a: u8,
    kind_b: u8,
) {
    let mut any = false;
    for ii in 0..m.items.len() {
        let k = m.items.at(ii).kind;
        if k == kind_a || k == kind_b {
            any = true;
            break;
        }
    }
    if !any {
        return;
    }
    out.push_str("<section class=\"item-group\">\n<h2>");
    push_html_esc(out, title);
    out.push_str("</h2>\n");
    for ii in 0..m.items.len() {
        let it = m.items.at(ii);
        if it.kind == kind_a || it.kind == kind_b {
            render_item_html(out, it, site, &m.path);
        }
    }
    out.push_str("</section>\n");
}

fn render_module_html(site: &model::DocSite, trees: &ModTrees, mi: usize) String {
    let m = site.modules.at(mi);
    let mname = if m.path.len() != 0 {
        m.path.as_str()
    } else {
        "root"
    };
    let mut title = String::from_str(mname);
    title.push_str(" - ");
    title.push_string(&site.name);
    let is_superc = site.name.as_str() == "Super-C";
    let mut fallback_desc = String::from_str("API documentation for module ");
    fallback_desc.push_str(mname);
    fallback_desc.push_str(" in ");
    fallback_desc.push_string(&site.name);
    fallback_desc.push_byte(b'.');
    let desc = clean_meta_desc(&m.doc.summary, &fallback_desc);
    let jsonld = build_article_jsonld(
        &site.name,
        is_superc,
        mname,
        &desc,
        &m.page,
        "API Modules",
        "index.html#modules",
        "",
    );

    let mut out = String::with_capacity(8192);
    render_html_head(&mut out, site, &title, &desc, &m.page, "article", false, "../", &jsonld);
    render_masthead(&mut out, site, "../", "");
    out.push_str("<div class=\"layout\">\n");
    render_sidebar(&mut out, site, trees, &m.path, "", "../", mi as i64);
    out.push_str("<main class=\"content\" id=\"top\">\n<header class=\"page-header\">\n");
    out.push_str("<div class=\"breadcrumb\"><a href=\"../index.html\">");
    push_html_esc(&mut out, &site.name);
    out.push_str("</a> / <a href=\"../index.html#modules\">Modules</a> / <span>");
    push_html_esc(
        &mut out,
        if m.path.len() != 0 {
            m.path.as_str()
        } else {
            "root"
        },
    );
    out.push_str("</span></div>\n<h1>Module <code>");
    push_html_esc(
        &mut out,
        if m.path.len() != 0 {
            m.path.as_str()
        } else {
            "root"
        },
    );
    out.push_str("</code></h1>\n");
    let loc = short_source_loc(&m.file, 0);
    if loc.len() != 0 {
        out.push_str("<div class=\"src-loc\">");
        push_html_esc(&mut out, &loc);
        out.push_str("</div>\n");
    }
    out.push_str("</header>\n");

    render_doc_markdown_html(&mut out, &m.doc, site, &m.path);

    render_module_section(&mut out, site, m, "Structs", model::ITEM_STRUCT, model::ITEM_STRUCT);
    render_module_section(&mut out, site, m, "Unions", model::ITEM_UNION, model::ITEM_UNION);
    render_module_section(&mut out, site, m, "Enums", model::ITEM_ENUM, model::ITEM_ENUM);
    render_module_section(&mut out, site, m, "Interfaces", model::ITEM_INTERFACE, model::ITEM_INTERFACE);
    render_module_section(&mut out, site, m, "Functions", model::ITEM_FN, model::ITEM_FN);
    render_module_section(&mut out, site, m, "Methods", model::ITEM_METHOD, model::ITEM_METHOD);
    render_module_section(&mut out, site, m, "Type Aliases", model::ITEM_TYPE, model::ITEM_TYPE);
    render_module_section(&mut out, site, m, "Constants", model::ITEM_CONST, model::ITEM_STATIC);

    out.push_str("</main>\n</div>\n");
    render_footer(&mut out, site, "../");
    push_search_script(&mut out, "../");
    out.push_str("</body>\n</html>\n");
    return out;
}

const fn count_ticks(s: str, start: usize) usize {
    let mut n: usize = 0;
    while start + n < s.len() && s[start + n] == b'`' {
        n += 1;
    }
    return n;
}

fn heading_anchor(text: str) String {
    let mut out = String::with_capacity(text.len());
    let mut prev_dash = true;
    for i in 0..text.len() {
        let b = text[i];
        if b >= b'A' && b <= b'Z' {
            out.push_byte(b + 32);
            prev_dash = false;
        } else if b >= b'a' && b <= b'z' || b >= b'0' && b <= b'9' || b == b'_' {
            out.push_byte(b);
            prev_dash = false;
        } else if !prev_dash {
            out.push_byte(b'-');
            prev_dash = true;
        }
    }
    while out.len() != 0 && out.as_str()[out.len() - 1] == b'-' {
        out.pop_byte();
    }
    return out;
}

// Render inline Markdown spans for guide prose (code spans, intra-doc symbol links, relative `.md`
// guide links, emphasis, and HTML escaping) relative to `cur_rel`.
fn push_guide_inline_md(out: &mut String, text: str, site: &model::DocSite, cur_rel: str) {
    let mut i: usize = 0;
    while i < text.len() {
        let b = text[i];
        if b == b'[' && i + 2 < text.len() && text[i + 1] == b'`' {
            let mut j = i + 2;
            while j < text.len() && text[j] != b'`' {
                j += 1;
            }
            if j + 1 < text.len() && text[j] == b'`' && text[j + 1] == b']' && (j + 2 >= text.len() || text[j + 2] != b'(') {
                let target = text.slice(i + 2, j).trim();
                let href = model::resolve_link(site, "", target);
                if href.len() != 0 {
                    out.push_str("<a class=\"doc-link\" href=\"../");
                    push_html_esc(out, &href);
                    out.push_str("\"><code>");
                    push_html_esc(out, target);
                    out.push_str("</code></a>");
                } else {
                    out.push_str("<code>");
                    push_html_esc(out, target);
                    out.push_str("</code>");
                }
                i = j + 2;
                continue;
            }
        }
        if b == b'[' {
            let mut close_br = i + 1;
            let mut in_bt = false;
            while close_br < text.len() {
                if text[close_br] == b'`' {
                    in_bt = !in_bt;
                } else if !in_bt && text[close_br] == b']' {
                    break;
                }
                close_br += 1;
            }
            if close_br + 2 < text.len() && text[close_br] == b']' && text[close_br + 1] == b'(' {
                let disp = text.slice(i + 1, close_br);
                if text[close_br + 2] == b'`' {
                    let mut close_bt = close_br + 3;
                    while close_bt < text.len() && text[close_bt] != b'`' {
                        close_bt += 1;
                    }
                    if close_bt + 1 < text.len() && text[close_bt] == b'`' && text[close_bt + 1] == b')' {
                        let target = text.slice(close_br + 3, close_bt).trim();
                        let href = model::resolve_link(site, "", target);
                        if href.len() != 0 {
                            out.push_str("<a class=\"doc-link\" href=\"../");
                            push_html_esc(out, &href);
                            out.push_str("\">");
                            push_guide_inline_md(out, disp, site, cur_rel);
                            out.push_str("</a>");
                        } else {
                            out.push_str("<code>");
                            push_html_esc(out, disp);
                            out.push_str("</code>");
                        }
                        i = close_bt + 2;
                        continue;
                    }
                } else {
                    let mut close_p = close_br + 2;
                    while close_p < text.len() && text[close_p] != b')' {
                        close_p += 1;
                    }
                    if close_p < text.len() && text[close_p] == b')' {
                        let url = text.slice(close_br + 2, close_p).trim();
                        let gh = model::resolve_guide_link(site, cur_rel, url);
                        if gh.len() != 0 {
                            out.push_str("<a href=\"");
                            push_html_esc(out, &gh);
                            out.push_str("\">");
                            push_guide_inline_md(out, disp, site, cur_rel);
                            out.push_str("</a>");
                            i = close_p + 1;
                            continue;
                        }
                        if url.starts_with("http://") || url.starts_with("https://") || url.starts_with("#") {
                            out.push_str("<a href=\"");
                            push_html_esc(out, url);
                            out.push_str("\">");
                            push_guide_inline_md(out, disp, site, cur_rel);
                            out.push_str("</a>");
                            i = close_p + 1;
                            continue;
                        }
                        push_guide_inline_md(out, disp, site, cur_rel);
                        i = close_p + 1;
                        continue;
                    }
                }
            }
        }
        if b == b'`' {
            let nticks = count_ticks(text, i);
            let mut j = i + nticks;
            let mut found = false;
            while j < text.len() {
                if text[j] == b'`' {
                    let ct = count_ticks(text, j);
                    if ct == nticks {
                        found = true;
                        break;
                    }
                    j += ct;
                } else {
                    j += 1;
                }
            }
            if found {
                let inner = text.slice(i + nticks, j);
                let trimmed = if nticks > 1 && inner.len() >= 2 && inner[0] == b' ' && inner[inner.len() - 1] == b' ' {
                    inner.slice(1, inner.len() - 1)
                } else {
                    inner
                };
                out.push_str("<code>");
                push_html_esc(out, trimmed);
                out.push_str("</code>");
                i = j + nticks;
                continue;
            }
        }
        if b == b'*' && i + 1 < text.len() && text[i + 1] == b'*' {
            let mut j = i + 2;
            let mut found = false;
            while j + 1 < text.len() {
                if text[j] == b'*' && text[j + 1] == b'*' {
                    found = true;
                    break;
                }
                j += 1;
            }
            if found && j > i + 2 {
                out.push_str("<strong>");
                push_guide_inline_md(out, text.slice(i + 2, j), site, cur_rel);
                out.push_str("</strong>");
                i = j + 2;
                continue;
            }
        }
        if b == b'*' && i + 1 < text.len() && text[i + 1] != b' ' && text[i + 1] != b'*' {
            let mut j = i + 1;
            while j < text.len() && text[j] != b'*' {
                j += 1;
            }
            if j < text.len() && j > i + 1 && text[j - 1] != b' ' {
                out.push_str("<em>");
                push_guide_inline_md(out, text.slice(i + 1, j), site, cur_rel);
                out.push_str("</em>");
                i = j + 1;
                continue;
            }
        }
        push_html_esc(out, text.slice(i, i + 1));
        i += 1;
    }
}

const fn is_table_sep_line(line: str) bool {
    if !line.contains("|") {
        return false;
    }
    let mut dashes: usize = 0;
    for i in 0..line.len() {
        let b = line[i];
        if b == b'-' {
            dashes += 1;
        } else if b != b'|' && b != b':' && b != b' ' && b != b'\t' {
            return false;
        }
    }
    return dashes > 0;
}

const fn is_guide_hr(line: str) bool {
    if line.len() < 3 {
        return false;
    }
    let ch = line[0];
    if ch != b'-' && ch != b'*' && ch != b'_' {
        return false;
    }
    let mut n: usize = 0;
    for i in 0..line.len() {
        let b = line[i];
        if b == ch {
            n += 1;
        } else if b != b' ' && b != b'\t' {
            return false;
        }
    }
    return n >= 3;
}

fn parse_table_cells(line: str) Vector<String> {
    let mut cells = Vector::<String>::new();
    let mut s = line.trim();
    if s.len() != 0 && s[0] == b'|' {
        s = s.slice(1, s.len());
    }
    if s.len() != 0 && s[s.len() - 1] == b'|' {
        s = s.slice(0, s.len() - 1);
    }
    let mut cur = String::new();
    let mut in_bt = false;
    let mut i: usize = 0;
    while i < s.len() {
        let b = s[i];
        if b == b'\\' && i + 1 < s.len() && s[i + 1] == b'|' {
            cur.push_byte(b'|');
            i += 2;
            continue;
        }
        if b == b'`' {
            in_bt = !in_bt;
            cur.push_byte(b);
            i += 1;
            continue;
        }
        if !in_bt && b == b'|' {
            cells.push(String::from_str(cur.as_str().trim()));
            cur.clear();
            i += 1;
            continue;
        }
        cur.push_byte(b);
        i += 1;
    }
    cells.push(String::from_str(cur.as_str().trim()));
    return cells;
}

fn flush_guide_blocks(out: &mut String, in_p: &mut bool, in_ul: &mut bool, in_ol: &mut bool, in_bq: &mut bool) {
    if *in_p {
        out.push_str("</p>\n");
        *in_p = false;
    }
    if *in_ul {
        out.push_str("</li>\n</ul>\n");
        *in_ul = false;
    }
    if *in_ol {
        out.push_str("</li>\n</ol>\n");
        *in_ol = false;
    }
    if *in_bq {
        out.push_str("</p></blockquote>\n");
        *in_bq = false;
    }
}

fn fence_lang(info: str) str {
    let s = info.trim();
    let mut end = s.len();
    for i in 0..s.len() {
        let b = s[i];
        if b == b' ' || b == b'\t' || b == b',' {
            end = i;
            break;
        }
    }
    return s.slice(0, end);
}

fn fence_tools(info: str) String {
    let t = info.trim();
    let mut out = String::new();
    let mut i: usize = 0;
    while i < t.len() {
        let s = i;
        while i < t.len() && t[i] != b',' && t[i] != b' ' && t[i] != b'\t' {
            i += 1;
        }
        let part = t.slice(s, i).trim();
        if part == "hotspot" || part == "inspect" || part == "test" || part == "bench" {
            if out.len() != 0 {
                out.push_byte(b',');
            }
            out.push_str(part);
        }
        while i < t.len() && (t[i] == b',' || t[i] == b' ' || t[i] == b'\t') {
            i += 1;
        }
    }
    return out;
}

// Render a full standalone Markdown guide `g.raw` into an HTML `<article>`, handling headings,
// nested lists, blockquotes, tables, fenced code blocks, and cross-links to API items and sibling guides.
fn render_guide_markdown_html(out: &mut String, g: &model::DocGuide, site: &model::DocSite) {
    let raw = g.raw.as_str();
    let cur_rel = g.rel_path.as_str();
    out.push_str("<article class=\"guide-body\">\n");
    let mut i: usize = 0;
    let mut in_p = false;
    let mut in_ul = false;
    let mut in_ol = false;
    let mut in_bq = false;
    let mut in_fence = false;
    let mut fence_ticks: usize = 0;
    let mut cur_fence_lang = String::new();
    let mut cur_fence_kind: u8 = ext::FENCE_OTHER;
    let mut cur_fence_tools = String::new();
    let mut cur_fence_code = String::new();
    let mut cur_fence_disp = String::new();
    let mut skipped_first_h1 = false;

    while i < raw.len() {
        let ls = i;
        while i < raw.len() && !is_eol(raw[i]) {
            i += 1;
        }
        let line = raw.slice(ls, i);
        let trimmed = line.trim();
        let ni = next_line(raw, i);

        if in_fence {
            if ext::is_fence_close(trimmed, fence_ticks) {
                emit_code_block_html(
                    out,
                    &cur_fence_lang,
                    cur_fence_kind,
                    &cur_fence_tools,
                    &cur_fence_code,
                    &cur_fence_disp,
                );
                cur_fence_lang = String::new();
                cur_fence_kind = ext::FENCE_OTHER;
                cur_fence_tools = String::new();
                cur_fence_code = String::new();
                cur_fence_disp = String::new();
                in_fence = false;
                fence_ticks = 0;
            } else {
                let is_hidden = cur_fence_kind != ext::FENCE_OTHER && (line == "#" || line.starts_with("# "));
                if is_hidden {
                    let hidden_body = if line.len() > 2 {
                        line.slice(2, line.len())
                    } else {
                        ""
                    };
                    cur_fence_code.push_str(hidden_body);
                    cur_fence_code.push_byte(b'\n');
                } else {
                    cur_fence_code.push_str(line);
                    cur_fence_code.push_byte(b'\n');
                    cur_fence_disp.push_str(line);
                    cur_fence_disp.push_byte(b'\n');
                }
            }
            i = ni;
            continue;
        }

        let open_ticks = ext::fence_open_ticks(trimmed);
        if open_ticks >= 3 {
            flush_guide_blocks(out, &mut in_p, &mut in_ul, &mut in_ol, &mut in_bq);
            let info = trimmed.slice(open_ticks, trimmed.len());
            cur_fence_lang = String::from_str(fence_lang(info));
            cur_fence_kind = ext::classify_fence_lang(info);
            cur_fence_tools = fence_tools(info);
            cur_fence_code = String::new();
            cur_fence_disp = String::new();
            in_fence = true;
            fence_ticks = open_ticks;
            i = ni;
            continue;
        }

        if trimmed.len() == 0 {
            flush_guide_blocks(out, &mut in_p, &mut in_ul, &mut in_ol, &mut in_bq);
            i = ni;
            continue;
        }

        if trimmed[0] == b'#' {
            let mut hashes: usize = 0;
            while hashes < trimmed.len() && hashes < 6 && trimmed[hashes] == b'#' {
                hashes += 1;
            }
            if hashes > 0 && hashes < trimmed.len() && trimmed[hashes] == b' ' {
                let htext = trimmed.slice(hashes + 1, trimmed.len()).trim();
                if hashes == 1 && !skipped_first_h1 {
                    skipped_first_h1 = true;
                    i = ni;
                    continue;
                }
                flush_guide_blocks(out, &mut in_p, &mut in_ul, &mut in_ol, &mut in_bq);
                let htag = if hashes == 1 {
                    "h1"
                } else if hashes == 2 {
                    "h2"
                } else if hashes == 3 {
                    "h3"
                } else if hashes == 4 {
                    "h4"
                } else if hashes == 5 {
                    "h5"
                } else {
                    "h6"
                };
                let hid = heading_anchor(htext);
                out.push_byte(b'<');
                out.push_str(htag);
                if hid.len() != 0 {
                    out.push_str(" id=\"");
                    push_html_esc(out, &hid);
                    out.push_byte(b'"');
                }
                out.push_byte(b'>');
                push_guide_inline_md(out, htext, site, cur_rel);
                out.push_str("</");
                out.push_str(htag);
                out.push_str(">\n");
                i = ni;
                continue;
            }
        }

        if is_guide_hr(trimmed) {
            flush_guide_blocks(out, &mut in_p, &mut in_ul, &mut in_ol, &mut in_bq);
            out.push_str("<hr>\n");
            i = ni;
            continue;
        }

        if trimmed.contains("|") && ni < raw.len() {
            let mut n2 = ni;
            while n2 < raw.len() && !is_eol(raw[n2]) {
                n2 += 1;
            }
            let next_trimmed = raw.slice(ni, n2).trim();
            if is_table_sep_line(next_trimmed) {
                flush_guide_blocks(out, &mut in_p, &mut in_ul, &mut in_ol, &mut in_bq);
                let headers = parse_table_cells(trimmed);
                out.push_str("<div class=\"table-wrap\"><table class=\"dir-table\"><thead><tr>");
                for ci in 0..headers.len() {
                    out.push_str("<th>");
                    push_guide_inline_md(out, headers.at(ci).as_str(), site, cur_rel);
                    out.push_str("</th>");
                }
                out.push_str("</tr></thead><tbody>\n");
                i = next_line(raw, n2);
                while i < raw.len() {
                    let rs = i;
                    let mut re = i;
                    while re < raw.len() && !is_eol(raw[re]) {
                        re += 1;
                    }
                    let rtrim = raw.slice(rs, re).trim();
                    if rtrim.len() == 0 || !rtrim.contains("|") || count_ticks(rtrim, 0) >= 3 {
                        break;
                    }
                    let cells = parse_table_cells(rtrim);
                    out.push_str("<tr>");
                    for ci in 0..cells.len() {
                        out.push_str("<td>");
                        push_guide_inline_md(out, cells.at(ci).as_str(), site, cur_rel);
                        out.push_str("</td>");
                    }
                    out.push_str("</tr>\n");
                    i = next_line(raw, re);
                }
                out.push_str("</tbody></table></div>\n");
                continue;
            }
        }

        if trimmed[0] == b'>' {
            let bq_body = if trimmed.len() > 1 && trimmed[1] == b' ' {
                trimmed.slice(2, trimmed.len()).trim()
            } else {
                trimmed.slice(1, trimmed.len()).trim()
            };
            if in_p || in_ul || in_ol {
                flush_guide_blocks(out, &mut in_p, &mut in_ul, &mut in_ol, &mut in_bq);
            }
            if !in_bq {
                out.push_str("<blockquote><p>");
                in_bq = true;
            } else {
                out.push_byte(b' ');
            }
            push_guide_inline_md(out, bq_body, site, cur_rel);
            i = ni;
            continue;
        }

        if trimmed.starts_with("- ") || trimmed.starts_with("* ") || trimmed.starts_with("+ ") {
            if in_p || in_ol || in_bq {
                flush_guide_blocks(out, &mut in_p, &mut in_ul, &mut in_ol, &mut in_bq);
            }
            if !in_ul {
                out.push_str("<ul>\n<li>");
                in_ul = true;
            } else {
                out.push_str("</li>\n<li>");
            }
            push_guide_inline_md(out, trimmed.slice(2, trimmed.len()).trim(), site, cur_rel);
            i = ni;
            continue;
        }

        let (is_ord, ord_off) = is_ordered_item(trimmed);
        if is_ord {
            if in_p || in_ul || in_bq {
                flush_guide_blocks(out, &mut in_p, &mut in_ul, &mut in_ol, &mut in_bq);
            }
            if !in_ol {
                out.push_str("<ol>\n<li>");
                in_ol = true;
            } else {
                out.push_str("</li>\n<li>");
            }
            push_guide_inline_md(out, trimmed.slice(ord_off, trimmed.len()).trim(), site, cur_rel);
            i = ni;
            continue;
        }

        if (in_ul || in_ol) && (line.starts_with("  ") || line.starts_with("\t")) {
            out.push_byte(b' ');
            push_guide_inline_md(out, trimmed, site, cur_rel);
            i = ni;
            continue;
        }

        if in_ul || in_ol || in_bq {
            flush_guide_blocks(out, &mut in_p, &mut in_ul, &mut in_ol, &mut in_bq);
        }
        if !in_p {
            out.push_str("<p>");
            in_p = true;
        } else {
            out.push_byte(b' ');
        }
        push_guide_inline_md(out, trimmed, site, cur_rel);
        i = ni;
    }

    if in_fence {
        emit_code_block_html(out, &cur_fence_lang, cur_fence_kind, &cur_fence_tools, &cur_fence_code, &cur_fence_disp);
    }
    flush_guide_blocks(out, &mut in_p, &mut in_ul, &mut in_ol, &mut in_bq);
    out.push_str("</article>\n");
}

fn render_guide_html(site: &model::DocSite, trees: &ModTrees, gi: usize, emit_markdown: bool) String {
    let g = site.guides.at(gi);
    let in_book = is_book_guide(&g.rel_path);
    let is_superc = site.name.as_str() == "Super-C";
    let mut title = g.title.clone();
    title.push_str(
        if in_book && is_superc {
            " - The Super-C Book"
        } else {
            " - "
        },
    );
    if !(in_book && is_superc) {
        title.push_string(&site.name);
    }
    let mut fallback_desc = g.title.clone();
    fallback_desc.push_str(" in ");
    fallback_desc.push_string(&site.name);
    fallback_desc.push_str(" documentation.");
    let desc = clean_meta_desc(&g.summary, &fallback_desc);
    let bs_idx = first_book_guide(site);
    let sec_name = if in_book {
        "The Super-C Book"
    } else {
        "Guides"
    };
    let sec_rel = if in_book && bs_idx >= 0 {
        site.guides.at(bs_idx as usize).page.as_str()
    } else {
        "index.html"
    };
    let jsonld = build_article_jsonld(&site.name, is_superc, &g.title, &desc, &g.page, sec_name, sec_rel, "");

    let mut out = String::with_capacity(8192);
    render_html_head(&mut out, site, &title, &desc, &g.page, "article", false, "../", &jsonld);
    render_masthead(
        &mut out,
        site,
        "../",
        if in_book {
            "book"
        } else {
            "guides"
        },
    );
    out.push_str("<div class=\"layout\">\n");
    render_sidebar(&mut out, site, trees, "", &g.slug, "../", -1);
    out.push_str("<main class=\"content guide-page\" id=\"top\">\n<header class=\"page-header\">\n");
    out.push_str("<div class=\"page-meta-row\"><div class=\"breadcrumb\"><a href=\"../index.html\">");
    push_html_esc(&mut out, &site.name);
    if in_book {
        let bs = first_book_guide(site);
        if bs >= 0 {
            out.push_str("</a> / <a href=\"../");
            push_html_esc(&mut out, &site.guides.at(bs as usize).page);
            out.push_str("\">Book</a>");
        } else {
            out.push_str("</a> / <span>Book</span>");
        }
        let chap = book_chapter_key(&g.rel_path);
        if chap.len() != 0 {
            let clabel = format_chapter_label(chap);
            out.push_str(" / <span>");
            push_html_esc(&mut out, &clabel);
            out.push_str("</span>");
        }
        out.push_str(" / <span>");
    } else {
        out.push_str("</a> / <span>Guides</span> / <span>");
    }
    push_html_esc(&mut out, &g.title);
    out.push_str("</span></div>");
    if emit_markdown {
        out.push_str("<a class=\"raw-md-link\" href=\"");
        push_html_esc(&mut out, &g.slug);
        out.push_str(".md\">raw .md &#8599;</a>");
    }
    out.push_str("</div>\n<h1>");
    push_html_esc(&mut out, &g.title);
    out.push_str("</h1>\n<div class=\"src-loc\">");
    push_html_esc(&mut out, &g.rel_path);
    out.push_str("</div>\n</header>\n");

    render_guide_markdown_html(&mut out, g, site);

    let mut prev_idx: i64 = -1;
    let mut next_idx: i64 = -1;
    for k in 0..gi {
        if is_book_guide(&site.guides.at(k).rel_path) == in_book {
            prev_idx = k as i64;
        }
    }
    for k in gi + 1..site.guides.len() {
        if is_book_guide(&site.guides.at(k).rel_path) == in_book {
            next_idx = k as i64;
            break;
        }
    }
    if prev_idx >= 0 || next_idx >= 0 {
        out.push_str("<nav class=\"chapter-pager\" aria-label=\"Chapter navigation\">\n");
        if prev_idx >= 0 {
            let prev = site.guides.at(prev_idx as usize);
            out.push_str("<a class=\"pager-link pager-prev\" href=\"../");
            push_html_esc(&mut out, &prev.page);
            out.push_str("\" rel=\"prev\"><span class=\"pager-dir\">&larr; Previous</span><span class=\"pager-title\">");
            push_html_esc(&mut out, &prev.title);
            out.push_str("</span></a>\n");
        } else {
            out.push_str("<span></span>\n");
        }
        if next_idx >= 0 {
            let next = site.guides.at(next_idx as usize);
            out.push_str("<a class=\"pager-link pager-next\" href=\"../");
            push_html_esc(&mut out, &next.page);
            out.push_str("\" rel=\"next\"><span class=\"pager-dir\">Next &rarr;</span><span class=\"pager-title\">");
            push_html_esc(&mut out, &next.title);
            out.push_str("</span></a>\n");
        } else {
            out.push_str("<span></span>\n");
        }
        out.push_str("</nav>\n");
    }

    out.push_str("</main>\n</div>\n");
    render_footer(&mut out, site, "../");
    push_search_script(&mut out, "../");
    out.push_str("</body>\n</html>\n");
    return out;
}

fn push_site_search_entry(out: &mut String, first: &mut bool, name: str, url: str, summary: str) {
    if !*first {
        out.push_byte(b',');
    }
    *first = false;
    out.push_str("{\"name\":");
    push_json_esc(out, name);
    out.push_str(",\"short\":");
    push_json_esc(out, name);
    out.push_str(",\"mod\":\"\",\"kind\":\"guide\",\"url\":");
    push_json_esc(out, url);
    out.push_str(",\"sig\":\"\",\"summary\":");
    push_json_esc(out, summary);
    out.push_byte(b'}');
}

fn render_search_index_json(site: &model::DocSite) String {
    let mut out = String::with_capacity(4096);
    out.push_byte(b'[');
    let mut first = true;
    for i in 0..site.symbols.len() {
        if !first {
            out.push_byte(b',');
        }
        first = false;
        let s = site.symbols.at(i);
        let mut url = s.page.clone();
        if s.anchor.len() != 0 {
            url.push_byte(b'#');
            url.push_string(&s.anchor);
        }
        out.push_str("{\"name\":");
        push_json_esc(&mut out, &s.qual_name);
        out.push_str(",\"short\":");
        push_json_esc(&mut out, &s.short_name);
        out.push_str(",\"mod\":");
        push_json_esc(&mut out, &s.mod_path);
        out.push_str(",\"kind\":");
        push_json_esc(&mut out, &s.kind);
        out.push_str(",\"url\":");
        push_json_esc(&mut out, &url);
        out.push_str(",\"sig\":");
        push_json_esc(&mut out, &s.signature);
        out.push_str(",\"summary\":");
        push_json_esc(&mut out, &s.summary);
        out.push_byte(b'}');
    }
    if site.name.as_str() == "Super-C" {
        push_site_search_entry(
            &mut out,
            &mut first,
            "Compare: Super-C vs C, C++, Rust, Zig, Go, and Odin",
            "compare.html",
            "Side-by-side comparison of memory safety, static proofs, concurrency, custom allocators, portable SIMD, zero-LLVM codegen, and tradeoffs.",
        );
        push_site_search_entry(
            &mut out,
            &mut first,
            "Benchmarks: Compiler Speed & Native ARM64 Codegen",
            "benchmarks.html",
            "Measured self-hosted compile times, binary sizes, and 13-kernel native a64gen benchmarks vs Apple Clang 21 -O3.",
        );
        push_site_search_entry(
            &mut out,
            &mut first,
            "Install Super-C (macOS, Linux, Windows, WASI)",
            "install.html",
            "One-line curl installer, GitHub release archives, WASI invocation, LSP setup, and building from source.",
        );
        push_site_search_entry(
            &mut out,
            &mut first,
            "Status, Target Matrix & FAQ",
            "status.html",
            "All 11 OS/ISA targets, self-hosted fixpoint verification, active roadmap, Apache-2.0 license, and FAQ.",
        );
    }
    out.push_str("]\n");
    return out;
}

fn push_sitemap_url(out: &mut String, rel: str, priority: str) {
    out.push_str("  <url><loc>");
    push_canonical_url(out, rel);
    out.push_str("</loc><priority>");
    out.push_str(priority);
    out.push_str("</priority></url>\n");
}

fn render_sitemap_xml(site: &model::DocSite) String {
    let mut out = String::with_capacity(8192);
    out.push_str("<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n");
    out.push_str("<urlset xmlns=\"http://www.sitemaps.org/schemas/sitemap/0.9\">\n");
    push_sitemap_url(&mut out, "index.html", "1.0");
    push_sitemap_url(&mut out, "compare.html", "0.9");
    push_sitemap_url(&mut out, "benchmarks.html", "0.9");
    push_sitemap_url(&mut out, "install.html", "0.9");
    push_sitemap_url(&mut out, "status.html", "0.9");
    push_sitemap_url(&mut out, "play.html", "0.8");
    for gi in 0..site.guides.len() {
        let g = site.guides.at(gi);
        let prio = if is_book_guide(&g.rel_path) {
            "0.8"
        } else {
            "0.7"
        };
        push_sitemap_url(&mut out, &g.page, prio);
    }
    for mi in 0..site.modules.len() {
        push_sitemap_url(&mut out, &site.modules.at(mi).page, "0.6");
    }
    out.push_str("</urlset>\n");
    return out;
}

const fn render_robots_txt() str<'static> {
    return "User-agent: *\nAllow: /\nDisallow: /play/\n\nSitemap: https://antoinebastide47.github.io/super-c/sitemap.xml\n";
}

const fn style_css() str<'static> {
    return M"(:root {
  --bg: #f7f3eb;
  --bg-card: #fcfaf5;
  --bg-alt: #eee8dc;
  --bg-code: #f2ede3;
  --mast-bg: rgba(247, 243, 235, 0.9);
  --fg: #181614;
  --fg-muted: #5c554c;
  --fg-dim: #8a8277;
  --border: rgba(24, 22, 20, 0.13);
  --border-strong: rgba(24, 22, 20, 0.28);
  --ink-btn-bg: #181614;
  --ink-btn-fg: #f7f3eb;
  --accent: #9a4f1c;
  --accent-soft: rgba(154, 79, 28, 0.1);
  --req: #15803d;
  --ens: #1d4ed8;
  --inv: #7e22ce;
  --warn: #a16207;
  --danger: #b91c1c;
  --tok-kw: #a626a4;
  --tok-builtin-type: #a626a4;
  --tok-fn: #3b6fd8;
  --tok-type: #b57600;
  --tok-str: #3f8a42;
  --tok-num: #986801;
  --tok-cmt: #7e838c;
  --tok-attr: #b57600;
  --tok-var: #d14338;
  --tok-param: #d14338;
  --tok-prop: #d14338;
  --tok-brk-0: #b57600;
  --tok-brk-1: #a626a4;
  --tok-brk-2: #3b6fd8;
  --ed-bg: var(--bg-card);
  --hover-bg: #f4efe5;
  --hover-border: rgba(24, 22, 20, 0.24);
  --hover-sep: rgba(24, 22, 20, 0.11);
  --hover-code-bg: rgba(24, 22, 20, 0.05);
  --hover-shadow: 0 10px 30px rgba(24, 22, 20, 0.14);
  --suggest-sel-bg: #181614;
  --suggest-sel-fg: #f7f3eb;
  --suggest-match: #9a4f1c;
  --inlay-bg: rgba(138, 130, 119, 0.22);
  --inlay-fg: #6b6359;
  --ed-active-line: rgba(24, 22, 20, 0.032);
  --ed-active-line-border: rgba(24, 22, 20, 0.065);
  --ed-sel-bg: #dfccb3;
  --ed-sel-bg-blur: #ebe4d6;
  --ed-caret: #181614;
  --gut-active-fg: #181614;
  --diag-err: #dc2626;
  --diag-warn: #b45309;
  --diag-info: #9a4f1c;
  --radius: 6px;
  --radius-sm: 4px;
  --mast-h: 72px;
  --ease: cubic-bezier(0.22, 0.7, 0.25, 1);
  --font-display: "Iowan Old Style", "Baskerville", "Palatino Linotype", Georgia, "Times New Roman", serif;
  --font-sans: "Avenir Next", -apple-system, BlinkMacSystemFont, "Inter", "Segoe UI", system-ui, sans-serif;
  --font-mono: ui-monospace, "SF Mono", "JetBrains Mono", "IBM Plex Mono", SFMono-Regular, Menlo, Consolas, monospace;
}
@media (prefers-color-scheme: dark) {
  :root:not([data-theme="light"]) {
    --bg: #0c0c0e;
    --bg-card: #131316;
    --bg-alt: #1a1a1f;
    --bg-code: #111114;
    --mast-bg: rgba(12, 12, 14, 0.88);
    --fg: #f3efe6;
    --fg-muted: #9a968e;
    --fg-dim: #68645d;
    --border: rgba(243, 239, 230, 0.11);
    --border-strong: rgba(243, 239, 230, 0.24);
    --ink-btn-bg: #f3efe6;
    --ink-btn-fg: #0c0c0e;
    --accent: #eab367;
    --accent-soft: rgba(234, 179, 103, 0.13);
    --req: #4ade80;
    --ens: #7dbcfa;
    --inv: #c084fc;
    --warn: #eab367;
    --danger: #f87171;
    --tok-kw: #c084fc;
    --tok-builtin-type: #c084fc;
    --tok-fn: #7dbcfa;
    --tok-type: #f9d949;
    --tok-str: #7cbe74;
    --tok-num: #f2a26e;
    --tok-cmt: #6f6c66;
    --tok-attr: #f9d949;
    --tok-var: #ed6a74;
    --tok-param: #ed6a74;
    --tok-prop: #ed6a74;
    --tok-brk-0: #f9d949;
    --tok-brk-1: #c084fc;
    --tok-brk-2: #7dbcfa;
    --ed-bg: #111114;
    --hover-bg: #17171c;
    --hover-border: rgba(243, 239, 230, 0.2);
    --hover-sep: rgba(243, 239, 230, 0.09);
    --hover-code-bg: rgba(243, 239, 230, 0.055);
    --hover-shadow: 0 14px 40px rgba(0, 0, 0, 0.65);
    --suggest-sel-bg: #2a241c;
    --suggest-sel-fg: #f7f3eb;
    --suggest-match: #eab367;
    --inlay-bg: rgba(154, 150, 142, 0.16);
    --inlay-fg: #9a968e;
    --ed-active-line: rgba(243, 239, 230, 0.03);
    --ed-active-line-border: rgba(243, 239, 230, 0.055);
    --ed-sel-bg: rgba(234, 179, 103, 0.24);
    --ed-sel-bg-blur: rgba(243, 239, 230, 0.1);
    --ed-caret: #f3efe6;
    --gut-active-fg: #f3efe6;
    --diag-err: #f87171;
    --diag-warn: #eab367;
    --diag-info: #7dbcfa;
  }
}
:root[data-theme="dark"] {
  --bg: #0c0c0e;
  --bg-card: #131316;
  --bg-alt: #1a1a1f;
  --bg-code: #111114;
  --mast-bg: rgba(12, 12, 14, 0.88);
  --fg: #f3efe6;
  --fg-muted: #9a968e;
  --fg-dim: #68645d;
  --border: rgba(243, 239, 230, 0.11);
  --border-strong: rgba(243, 239, 230, 0.24);
  --ink-btn-bg: #f3efe6;
  --ink-btn-fg: #0c0c0e;
  --accent: #eab367;
  --accent-soft: rgba(234, 179, 103, 0.13);
  --req: #4ade80;
  --ens: #7dbcfa;
  --inv: #c084fc;
  --warn: #eab367;
  --danger: #f87171;
  --tok-kw: #c084fc;
  --tok-builtin-type: #c084fc;
  --tok-fn: #7dbcfa;
  --tok-type: #f9d949;
  --tok-str: #7cbe74;
  --tok-num: #f2a26e;
  --tok-cmt: #6f6c66;
  --tok-attr: #f9d949;
  --tok-var: #ed6a74;
  --tok-param: #ed6a74;
  --tok-prop: #ed6a74;
  --tok-brk-0: #f9d949;
  --tok-brk-1: #c084fc;
  --tok-brk-2: #7dbcfa;
  --ed-bg: #111114;
  --hover-bg: #17171c;
  --hover-border: rgba(243, 239, 230, 0.2);
  --hover-sep: rgba(243, 239, 230, 0.09);
  --hover-code-bg: rgba(243, 239, 230, 0.055);
  --hover-shadow: 0 14px 40px rgba(0, 0, 0, 0.65);
  --suggest-sel-bg: #2a241c;
  --suggest-sel-fg: #f7f3eb;
  --suggest-match: #eab367;
  --inlay-bg: rgba(154, 150, 142, 0.16);
  --inlay-fg: #9a968e;
  --ed-active-line: rgba(243, 239, 230, 0.03);
  --ed-active-line-border: rgba(243, 239, 230, 0.055);
  --ed-sel-bg: rgba(234, 179, 103, 0.24);
  --ed-sel-bg-blur: rgba(243, 239, 230, 0.1);
  --ed-caret: #f3efe6;
  --gut-active-fg: #f3efe6;
  --diag-err: #f87171;
  --diag-warn: #eab367;
  --diag-info: #7dbcfa;
}
* { box-sizing: border-box; }
html { scroll-behavior: smooth; }
body { margin: 0; font-family: var(--font-sans); background: var(--bg); color: var(--fg); line-height: 1.65; text-rendering: optimizeLegibility; -webkit-font-smoothing: antialiased; -moz-osx-font-smoothing: grayscale; }
::selection { background: var(--accent); color: var(--ink-btn-fg); }
a { color: var(--accent); text-decoration: none; }
a:hover { text-decoration: underline; }
code, pre { font-family: var(--font-mono); font-size: 0.88em; }
code { background: var(--bg-code); border: 1px solid var(--border); padding: 0.08em 0.34em; border-radius: var(--radius-sm); }
pre { background: var(--bg-code); border: 1px solid var(--border); border-radius: var(--radius); padding: 0.85rem 1rem; overflow-x: auto; position: relative; }
pre code { background: none; border: none; padding: 0; }
.mast { position: sticky; top: 0; z-index: 40; height: var(--mast-h); background: var(--mast-bg); backdrop-filter: blur(16px) saturate(140%); -webkit-backdrop-filter: blur(16px) saturate(140%); border-bottom: 1px solid var(--border); }
.mast-inner { max-width: 1800px; margin: 0 auto; height: 100%; padding: 0 clamp(1.25rem, 3vw, 2.75rem); display: grid; grid-template-columns: 1fr auto 1fr; align-items: center; gap: 1.5rem; }
.mast-brand { justify-self: start; display: inline-flex; align-items: center; gap: 0.72rem; color: var(--fg); white-space: nowrap; transition: opacity 0.16s ease; }
.mast-brand:hover { text-decoration: none; color: var(--fg); opacity: 0.86; }
.mast-mark { display: inline-flex; align-items: center; justify-content: center; color: var(--fg); flex-shrink: 0; }
.mast-name { font-family: var(--font-display); font-weight: 600; font-size: 1.52rem; letter-spacing: -0.042em; line-height: 1; }
.mast-nav { justify-self: center; display: flex; align-items: stretch; gap: clamp(1.35rem, 2.8vw, 2.85rem); height: 100%; }
.mast-nav a { position: relative; display: inline-flex; align-items: center; color: var(--fg-muted); font-family: var(--font-sans); font-size: 0.94rem; font-weight: 500; letter-spacing: -0.012em; padding: 0 0.1rem; transition: color 0.18s ease; }
.mast-nav a:hover { color: var(--fg); text-decoration: none; }
.mast-nav a.active { color: var(--accent); }
.mast-nav a.active::after { content: ""; position: absolute; left: 50%; bottom: -3px; width: 6px; height: 6px; background: var(--accent); transform: translateX(-50%) rotate(45deg); }
.mast-actions { justify-self: end; display: flex; align-items: center; gap: 0.6rem; }
.cmd-trigger { display: inline-flex; align-items: center; gap: 0.55rem; height: 36px; padding: 0 0.65rem 0 0.85rem; border: 1px solid var(--border); border-radius: var(--radius); background: transparent; color: var(--fg-muted); font-family: var(--font-sans); font-size: 0.84rem; font-weight: 500; cursor: pointer; transition: border-color 0.16s ease, color 0.16s ease, background 0.16s ease; }
.cmd-trigger:hover { border-color: var(--border-strong); color: var(--fg); background: var(--bg-alt); }
.cmd-trigger kbd { font-family: var(--font-mono); font-size: 0.7rem; padding: 0.1rem 0.36rem; margin-left: 0.4rem; border: 1px solid var(--border); border-radius: 3px; background: var(--bg-card); color: var(--fg-dim); }
.theme-btn { width: 36px; height: 36px; border: 1px solid var(--border); border-radius: var(--radius); background: transparent; color: var(--fg-muted); cursor: pointer; display: inline-flex; align-items: center; justify-content: center; transition: border-color 0.16s ease, color 0.16s ease, background 0.16s ease; }
.theme-btn:hover { color: var(--fg); border-color: var(--border-strong); background: var(--bg-alt); }
.theme-btn .ico-sun { display: none; }
.theme-btn .ico-moon { display: block; }
@media (prefers-color-scheme: dark) {
  :root:not([data-theme="light"]) .theme-btn .ico-sun { display: block; }
  :root:not([data-theme="light"]) .theme-btn .ico-moon { display: none; }
}
:root[data-theme="dark"] .theme-btn .ico-sun { display: block; }
:root[data-theme="dark"] .theme-btn .ico-moon { display: none; }
.layout { display: grid; grid-template-columns: 316px minmax(0, 1fr); min-height: calc(100vh - var(--mast-h)); max-width: 1800px; margin: 0 auto; }
.layout.layout-home { display: block; max-width: none; margin: 0; }
.home-drawer { position: fixed; top: var(--mast-h); left: 0; bottom: 0; width: min(356px, 90vw); z-index: 60; background: var(--bg); border-right: 1px solid var(--border-strong); transform: translateX(-105%); transition: transform 0.24s var(--ease); display: flex; flex-direction: column; box-shadow: 24px 0 64px rgba(0, 0, 0, 0.45); }
.home-drawer.open { transform: translateX(0); }
.drawer-backdrop { position: fixed; inset: var(--mast-h) 0 0 0; z-index: 55; background: rgba(0, 0, 0, 0.54); backdrop-filter: blur(4px); -webkit-backdrop-filter: blur(4px); }
.drawer-backdrop[hidden] { display: none; }
.drawer-head { display: flex; align-items: center; justify-content: space-between; padding: 0.75rem 1rem; border-bottom: 1px solid var(--border); font-family: var(--font-mono); font-size: 0.74rem; font-weight: 600; text-transform: uppercase; letter-spacing: 0.1em; color: var(--fg-muted); }
.drawer-close { appearance: none; -webkit-appearance: none; width: 28px; height: 28px; border: 1px solid var(--border); border-radius: var(--radius-sm); background: transparent; color: var(--fg-muted); font-size: 1.1rem; line-height: 1; cursor: pointer; display: inline-flex; align-items: center; justify-content: center; }
.drawer-close:hover { color: var(--fg); border-color: var(--border-strong); }
.home-drawer .sidebar { position: static; height: auto; flex: 1; border-right: none; padding-top: 0.85rem; }
.sidebar { border-right: 1px solid var(--border); padding: 1.35rem 1.15rem 2.5rem; position: sticky; top: var(--mast-h); height: calc(100vh - var(--mast-h)); overflow-y: auto; background: var(--bg); }
.search-box input { width: 100%; padding: 0.48rem 0.7rem; border: 1px solid var(--border); border-radius: var(--radius-sm); background: var(--bg-card); color: var(--fg); font-family: var(--font-mono); font-size: 0.8rem; outline: none; transition: border-color 0.14s ease; }
.search-box input:focus { border-color: var(--accent); }
.search-results { margin-top: 0.45rem; border: 1px solid var(--border-strong); border-radius: var(--radius); background: var(--bg-card); max-height: 48vh; overflow-y: auto; }
.search-hit { display: block; padding: 0.72rem 0.85rem; border-bottom: 1px solid var(--border); color: var(--fg); transition: background 0.1s ease, box-shadow 0.1s ease; }
.search-hit:last-child { border-bottom: none; }
.search-hit:hover, .search-hit.selected { background: var(--bg-alt); box-shadow: inset 2px 0 0 var(--accent); text-decoration: none; }
.hit-row { display: flex; align-items: baseline; gap: 0.8rem; min-width: 0; }
.hit-kind { display: inline-block; width: 48px; font-family: var(--font-mono); font-size: 0.68rem; font-weight: 600; text-transform: uppercase; letter-spacing: 0.06em; color: var(--fg-dim); flex-shrink: 0; }
.hit-kind-fn, .hit-kind-method { color: var(--tok-fn); }
.hit-kind-struct, .hit-kind-enum, .hit-kind-interface, .hit-kind-type { color: var(--tok-type); }
.hit-kind-const { color: var(--tok-num); }
.hit-kind-guide { color: var(--req); }
.hit-kind-module { color: var(--tok-kw); }
.hit-name { font-family: var(--font-mono); font-size: 0.88rem; font-weight: 500; color: var(--fg); overflow: hidden; text-overflow: ellipsis; white-space: nowrap; min-width: 0; }
.hit-name mark { background: var(--accent-soft); color: var(--accent); border-radius: 2px; padding: 0 2px; font-weight: 600; }
.hit-go { margin-left: auto; font-family: var(--font-mono); font-size: 0.78rem; color: var(--fg-dim); opacity: 0; transition: opacity 0.12s ease; flex-shrink: 0; }
.search-hit:hover .hit-go, .search-hit.selected .hit-go { opacity: 1; color: var(--accent); }
.hit-sig { margin-top: 0.24rem; padding-left: calc(48px + 0.8rem); font-family: var(--font-mono); font-size: 0.76rem; color: var(--fg-dim); white-space: nowrap; overflow: hidden; text-overflow: ellipsis; }
.search-hit-meta { margin-top: 0.2rem; padding-left: calc(48px + 0.8rem); font-size: 0.84rem; color: var(--fg-muted); line-height: 1.45; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
.sidebar .search-hit { padding: 0.45rem 0.55rem; }
.sidebar .hit-row { gap: 0.45rem; }
.sidebar .hit-kind { width: 34px; font-size: 0.62rem; }
.sidebar .hit-name { font-size: 0.8rem; }
.sidebar .hit-sig, .sidebar .hit-go { display: none; }
.sidebar .search-hit-meta { padding-left: 0; font-size: 0.74rem; }
.sidebar h4 { margin: 1.25rem 0 0.42rem; font-family: var(--font-mono); font-size: 0.68rem; font-weight: 600; text-transform: uppercase; letter-spacing: 0.09em; color: var(--fg-dim); }
.sidebar .sidebar-head { display: flex; align-items: center; justify-content: space-between; gap: 0.5rem; margin: 1.25rem 0 0.42rem; }
.sidebar .sidebar-head h4 { margin: 0; }
.tree-actions { display: inline-flex; align-items: center; gap: 0.2rem; flex-shrink: 0; }
.tree-act-btn { appearance: none; -webkit-appearance: none; font-family: var(--font-mono); font-size: 0.74rem; font-weight: 500; line-height: 1; padding: 0.34rem 0.6rem; border: 1px solid var(--border); border-radius: var(--radius-sm); background: transparent; color: var(--fg-muted); cursor: pointer; transition: color 0.14s ease, border-color 0.14s ease, background 0.14s ease; }
.tree-act-btn:hover { color: var(--fg); border-color: var(--border-strong); background: var(--bg-alt); }
.sidebar .tree-act-btn { width: 22px; height: 22px; padding: 0; display: inline-flex; align-items: center; justify-content: center; border-color: transparent; background: transparent; font-size: 0.88rem; }
.sidebar .tree-act-btn:hover { background: var(--bg-alt); border-color: var(--border); color: var(--fg); }
.sidebar ul { list-style: none; padding: 0; margin: 0; }
.sidebar li { margin: 0.06rem 0; }
.sidebar li a { display: flex; align-items: baseline; gap: 0.45rem; padding: 0.24rem 0.5rem; border-radius: var(--radius-sm); color: var(--fg-muted); font-size: 0.85rem; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; transition: background 0.1s ease, color 0.1s ease; }
.sidebar li.active a, .sidebar li a:hover { background: var(--bg-alt); color: var(--fg); text-decoration: none; }
.sidebar li.active a { font-weight: 600; color: var(--accent); }
.sidebar ul.tree-children { list-style: none; margin: 0.1rem 0 0.25rem 0.65rem; padding: 0 0 0 0.55rem; border-left: 1px solid var(--border); }
.tree-dir { margin: 0; }
.tree-summary, .code-tree-summary { list-style: none; list-style-type: none; }
.tree-summary::-webkit-details-marker, .code-tree-summary::-webkit-details-marker { display: none; }
.tree-summary::marker, .code-tree-summary::marker { content: ""; display: none; }
.tree-summary { display: flex; align-items: center; gap: 0.45rem; padding: 0.3rem 0.5rem; border-radius: var(--radius-sm); cursor: pointer; color: var(--fg); font-size: 0.85rem; line-height: 1.38; user-select: none; }
.tree-summary:focus-visible { outline: 1.5px solid var(--accent); outline-offset: 1px; }
.tree-summary:hover { background: var(--bg-alt); }
.tree-summary.active { background: var(--accent-soft); font-weight: 600; color: var(--accent); }
.tree-chev { width: 0.75rem; height: 0.75rem; flex-shrink: 0; display: inline-flex; align-items: center; justify-content: center; color: var(--fg-dim); }
.tree-chev::before { content: ""; display: block; width: 0.34rem; height: 0.34rem; border-right: 1.5px solid currentColor; border-bottom: 1.5px solid currentColor; transform: rotate(-45deg) translate(-1px, -1px); transition: transform 0.12s ease; }
details[open] > summary .tree-chev::before { transform: rotate(45deg) translate(-1px, -1px); }
.tree-folder, .tree-link { flex: 1; min-width: 0; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; font-family: var(--font-mono); font-size: 0.8rem; }
.tree-folder { font-weight: 500; color: var(--fg); }
.sidebar .tree-summary a.tree-link { padding: 0; background: transparent; color: var(--fg); display: block; font-weight: 500; }
.sidebar .tree-summary a.tree-link:hover { color: var(--accent); background: transparent; text-decoration: none; }
.sidebar .tree-summary.active a.tree-link { color: var(--accent); font-weight: 600; }
.tree-count { font-family: var(--font-mono); font-size: 0.69rem; color: var(--fg-dim); margin-left: auto; flex-shrink: 0; }
.sidebar ul.tree-list > li.tree-leaf > a { padding: 0.24rem 0.45rem 0.24rem 1.45rem; font-family: var(--font-mono); font-size: 0.8rem; line-height: 1.35; }
.sidebar ul.tree-children > li.tree-leaf > a { padding: 0.22rem 0.45rem; font-family: var(--font-mono); font-size: 0.8rem; line-height: 1.35; }
.sidebar ul li.tree-leaf.active > a { background: var(--accent-soft); color: var(--accent); font-weight: 600; }
.sidebar .book-tree .tree-folder { font-family: var(--font-sans); font-size: 0.86rem; font-weight: 560; white-space: normal; overflow: visible; text-overflow: clip; line-height: 1.35; }
.sidebar .book-tree ul.tree-children { margin: 0.16rem 0 0.35rem 0.7rem; padding: 0 0 0 0.6rem; }
.sidebar .book-tree ul.tree-list > li.tree-leaf > a, .sidebar .book-tree ul.tree-children > li.tree-leaf > a { font-family: var(--font-sans); font-size: 0.84rem; line-height: 1.4; padding: 0.28rem 0.5rem; white-space: normal; overflow: visible; text-overflow: clip; }
.sidebar .book-tree ul.tree-list > li.tree-leaf > a { padding-left: 1.45rem; }
.sidebar .book-tree li { margin: 0.1rem 0; }
.chap-num { font-family: var(--font-mono); font-size: 0.72rem; color: var(--fg-dim); flex-shrink: 0; }
.toc-kind { font-size: 0.7rem; color: var(--fg-dim); font-family: var(--font-mono); flex-shrink: 0; }
.content { padding: 2.5rem clamp(2rem, 4.5vw, 4.5rem) 5rem; max-width: 1200px; width: 100%; }
.content.narrow { max-width: 1160px; margin: 0 auto; }
.content.guide-page { max-width: 1200px; }
.content.landing { max-width: none; padding: 0 0 5rem; }
.home-stage { position: relative; overflow: hidden; padding: clamp(1.25rem, 2.6vh, 2rem) clamp(1.25rem, 3.5vw, 3rem) clamp(3rem, 6vh, 4.75rem); border-bottom: 1px solid var(--border); }
.stage-aura { position: absolute; inset: 0; pointer-events: none; background: radial-gradient(ellipse 72% 58% at 50% 6%, rgba(154, 79, 28, 0.14), rgba(154, 79, 28, 0.04) 44%, transparent 74%); }
@media (prefers-color-scheme: dark) {
  :root:not([data-theme="light"]) .stage-aura { background: radial-gradient(ellipse 72% 62% at 50% 4%, rgba(234, 179, 103, 0.16), rgba(196, 98, 42, 0.06) 44%, transparent 74%); }
}
:root[data-theme="dark"] .stage-aura { background: radial-gradient(ellipse 72% 62% at 50% 4%, rgba(234, 179, 103, 0.16), rgba(196, 98, 42, 0.06) 44%, transparent 74%); }
.stage-grid { position: absolute; inset: 0; pointer-events: none; background-image: linear-gradient(to right, var(--border) 1px, transparent 1px), linear-gradient(to bottom, var(--border) 1px, transparent 1px); background-size: 72px 72px; opacity: 0.42; -webkit-mask-image: radial-gradient(ellipse 68% 68% at 50% 28%, #000 5%, transparent 76%); mask-image: radial-gradient(ellipse 68% 68% at 50% 28%, #000 5%, transparent 76%); }
.stage-inner { position: relative; z-index: 1; max-width: 1360px; margin: 0 auto; text-align: center; }
.hero-overline { display: inline-flex; align-items: center; gap: 0.85rem; color: var(--accent); font-family: var(--font-sans); font-size: 0.72rem; font-weight: 600; letter-spacing: 0.2em; text-transform: uppercase; margin-bottom: 1.35rem; }
.overline-rule { position: relative; display: inline-block; width: 42px; height: 1px; background: linear-gradient(90deg, transparent, currentColor); }
.overline-rule::after { content: ""; position: absolute; right: 0; top: 50%; width: 5px; height: 5px; background: currentColor; transform: translate(50%, -50%) rotate(45deg); }
.home-stage h1 { margin: 0 auto 0; font-family: var(--font-display); font-size: clamp(3.35rem, 6.8vw, 6.1rem); font-weight: 400; letter-spacing: -0.052em; line-height: 0.94; color: var(--fg); text-wrap: balance; }
.home-stage h1 em { font-style: italic; color: var(--accent); font-weight: 400; }
.hero-install { display: flex; justify-content: center; margin-top: clamp(2.35rem, 4.6vh, 3.05rem); }
.btn { display: inline-flex; align-items: center; justify-content: center; gap: 0.55rem; min-height: 46px; padding: 0 1.45rem; border: 1px solid var(--border-strong); border-radius: var(--radius); background: transparent; color: var(--fg); font-family: var(--font-sans); font-size: 0.94rem; font-weight: 560; letter-spacing: -0.012em; cursor: pointer; line-height: 1.2; transition: border-color 0.18s ease, background 0.18s ease, color 0.18s ease, transform 0.22s var(--ease); }
.btn:hover { border-color: var(--fg-muted); background: var(--bg-alt); text-decoration: none; transform: translateY(-1px); }
.btn:active { transform: translateY(0); }
.btn:disabled { opacity: 0.45; cursor: not-allowed; transform: none; }
.btn-primary { background: var(--ink-btn-bg); border-color: var(--ink-btn-bg); color: var(--ink-btn-fg); font-weight: 600; }
.btn-primary:hover { background: var(--ink-btn-bg); border-color: var(--ink-btn-bg); color: var(--ink-btn-fg); opacity: 0.9; }
.hero-colophon { display: flex; flex-wrap: wrap; align-items: center; gap: 0.4rem 0.65rem; margin-top: 2rem; font-family: var(--font-mono); font-size: 0.8rem; color: var(--fg-dim); font-variant-numeric: tabular-nums; }
.hero-colophon-center { justify-content: center; padding-bottom: 1.5rem; border-bottom: 1px solid var(--border); }
.hero-colophon a { color: var(--fg-muted); transition: color 0.14s ease; }
.hero-colophon a:hover { color: var(--accent); text-decoration: none; }
.colophon-sep { color: var(--fg-dim); opacity: 0.6; }
.home-pipeline { position: relative; margin: 1rem auto 0; max-width: 1280px; text-align: left; border: 1px solid var(--border-strong); border-radius: 10px; background: var(--bg-card); box-shadow: 0 28px 80px rgba(0, 0, 0, 0.24), 0 0 0 1px rgba(234, 179, 103, 0.08); overflow: hidden; }
@media (prefers-color-scheme: dark) {
  :root:not([data-theme="light"]) .home-pipeline { box-shadow: 0 34px 96px rgba(0, 0, 0, 0.72), 0 0 96px -18px rgba(234, 179, 103, 0.22); }
}
:root[data-theme="dark"] .home-pipeline { box-shadow: 0 34px 96px rgba(0, 0, 0, 0.72), 0 0 96px -18px rgba(234, 179, 103, 0.22); }
.pipe-glow { position: absolute; inset: -1px 10% auto; height: 2px; background: linear-gradient(90deg, transparent, var(--accent), transparent); opacity: 0.9; pointer-events: none; z-index: 3; }
.pipe-rail { position: relative; display: grid; grid-template-columns: repeat(5, minmax(0, 1fr)); padding: 1.35rem 1.25rem 1.2rem; border-bottom: 1px solid var(--border); background: var(--bg-alt); }
.pipe-spine { position: absolute; left: 10%; right: 10%; top: 2.95rem; height: 2px; background: var(--border-strong); pointer-events: none; z-index: 1; }
.pipe-spine-fill { height: 100%; width: 0%; background: linear-gradient(90deg, var(--accent-2), var(--accent)); box-shadow: 0 0 14px rgba(234, 179, 103, 0.55); transition: width 0.28s var(--ease); }
.pipe-node { position: relative; z-index: 2; appearance: none; -webkit-appearance: none; border: 0; border-radius: 7px; background: transparent; padding: 0.25rem 0.5rem 0.45rem; display: flex; flex-direction: column; align-items: center; text-align: center; cursor: pointer; color: var(--fg-muted); transition: color 0.16s ease, background 0.16s ease; }
.pipe-node:hover { color: var(--fg); background: var(--accent-soft); }
.pipe-node:focus-visible { outline: 2px solid var(--accent); outline-offset: -2px; }
.pipe-num { font-family: var(--font-mono); font-size: 0.68rem; font-weight: 600; letter-spacing: 0.12em; color: var(--fg-dim); margin-bottom: 0.52rem; transition: color 0.16s ease; }
.pipe-dot { width: 10px; height: 10px; transform: rotate(45deg); border: 1.5px solid var(--border-strong); background: var(--bg-alt); margin-bottom: 0.72rem; transition: border-color 0.2s ease, background 0.2s ease, box-shadow 0.2s ease, transform 0.2s var(--ease); }
.pipe-node.passed .pipe-dot { border-color: var(--accent); background: var(--accent); }
.pipe-node.passed .pipe-num { color: var(--accent); }
.pipe-node.active { color: var(--fg); }
.pipe-node.active .pipe-num { color: var(--accent); }
.pipe-node.active .pipe-dot { border-color: var(--accent); background: var(--accent); transform: rotate(45deg) scale(1.22); box-shadow: 0 0 0 5px var(--accent-soft), 0 0 18px rgba(234, 179, 103, 0.7); }
.pipe-name { font-family: var(--font-sans); font-size: 0.88rem; font-weight: 600; letter-spacing: -0.015em; color: inherit; line-height: 1.25; }
.pipe-sub { font-family: var(--font-mono); font-size: 0.69rem; color: var(--fg-dim); margin-top: 0.2rem; line-height: 1.3; }
.pipe-node.active .pipe-sub { color: var(--fg-muted); }
.pipe-detail { display: grid; grid-template-columns: minmax(0, 0.92fr) minmax(0, 1.08fr); height: 432px; }
.pipe-spec { padding: 1.5rem 1.8rem 1.4rem; border-right: 1px solid var(--border); display: flex; flex-direction: column; justify-content: space-between; gap: 0.65rem; background: var(--bg-card); min-height: 0; overflow-y: auto; }
.pipe-spec-top { display: flex; align-items: center; justify-content: space-between; gap: 0.75rem; flex-wrap: wrap; }
.pipe-step { font-family: var(--font-mono); font-size: 0.72rem; font-weight: 600; letter-spacing: 0.14em; color: var(--accent); }
.pipe-badge { font-family: var(--font-mono); font-size: 0.72rem; color: var(--req); padding: 0.14rem 0.52rem; border: 1px solid var(--border); border-radius: 3px; background: var(--bg-alt); white-space: nowrap; }
.pipe-title { margin: 0.35rem 0 0.5rem; font-family: var(--font-display); font-size: clamp(1.5rem, 2.1vw, 1.98rem); font-weight: 400; letter-spacing: -0.036em; line-height: 1.08; color: var(--fg); border: 0; padding: 0; }
.pipe-desc { margin: 0; font-size: 0.92rem; line-height: 1.6; color: var(--fg-muted); }
.pipe-facts { margin: 0.65rem 0 0; border-top: 1px solid var(--border); }
.pipe-fact-row { display: grid; grid-template-columns: 88px minmax(0, 1fr); gap: 0.75rem; padding: 0.52rem 0; border-bottom: 1px solid var(--border); align-items: baseline; }
.pipe-fact-row dt { font-family: var(--font-mono); font-size: 0.7rem; text-transform: uppercase; letter-spacing: 0.09em; color: var(--fg-dim); margin: 0; }
.pipe-fact-row dd { font-family: var(--font-mono); font-size: 0.78rem; color: var(--fg); margin: 0; line-height: 1.45; }
.pipe-deep-link { display: inline-flex; align-items: center; gap: 0.35rem; align-self: flex-start; margin-top: 0.25rem; font-family: var(--font-sans); font-size: 0.85rem; font-weight: 560; color: var(--accent); border-bottom: 1px solid transparent; padding-bottom: 2px; transition: border-color 0.16s ease; }
.pipe-deep-link:hover { border-bottom-color: var(--accent); text-decoration: none; }
.pipe-artifact { display: flex; flex-direction: column; min-width: 0; min-height: 0; background: var(--ed-bg); }
.pipe-art-head { display: flex; align-items: center; justify-content: space-between; gap: 0.75rem; padding: 0.62rem 1.05rem; border-bottom: 1px solid var(--border); background: var(--bg-alt); }
.pipe-art-title { display: inline-flex; align-items: center; gap: 0.6rem; min-width: 0; }
.pipe-art-name { font-family: var(--font-mono); font-size: 0.8rem; font-weight: 600; color: var(--fg); }
.pipe-art-tag { font-family: var(--font-mono); font-size: 0.7rem; color: var(--accent); padding: 0.1rem 0.48rem; border: 1px solid var(--border); border-radius: 3px; background: var(--accent-soft); white-space: nowrap; }
.pipe-arch-tabs { display: inline-flex; border: 1px solid var(--border); border-radius: var(--radius-sm); overflow: hidden; background: var(--bg-card); }
.pipe-arch-tabs[hidden] { display: none; }
.pipe-arch-btn { appearance: none; -webkit-appearance: none; border: 0; border-right: 1px solid var(--border); background: transparent; color: var(--fg-muted); font-family: var(--font-mono); font-size: 0.72rem; font-weight: 500; padding: 0.2rem 0.62rem; cursor: pointer; }
.pipe-arch-btn:last-child { border-right: 0; }
.pipe-arch-btn:hover { color: var(--fg); }
.pipe-arch-btn.active { background: var(--accent-soft); color: var(--accent); font-weight: 600; }
.pipe-view { flex: 1; min-height: 0; padding: 0.85rem 0; overflow: auto; font-family: var(--font-mono); font-size: 13px; line-height: 1.65; color: var(--fg); }
.pipe-src-grid { display: flex; min-width: max-content; }
.pipe-src-gutter { padding: 0 12px 0 14px; text-align: right; color: var(--fg-dim); border-right: 1px solid var(--border); user-select: none; flex-shrink: 0; }
.pipe-src-code { padding: 0 18px 0 16px; white-space: pre; }
.pipe-proof-list { padding: 0.35rem 1.25rem 0.5rem; display: flex; flex-direction: column; gap: 0.55rem; }
.pipe-proof-item { display: grid; grid-template-columns: 78px minmax(0, 1fr); gap: 0.85rem; padding: 0.62rem 0.8rem; border: 1px solid var(--border); border-radius: 6px; background: var(--bg-card); align-items: baseline; }
.pipe-proof-tag { font-family: var(--font-mono); font-size: 0.68rem; font-weight: 700; letter-spacing: 0.08em; text-transform: uppercase; color: var(--req); }
.pipe-proof-tag.accent { color: var(--accent); }
.pipe-proof-body { font-family: var(--font-mono); font-size: 0.79rem; color: var(--fg); line-height: 1.48; }
.pipe-proof-sub { display: block; margin-top: 0.14rem; font-family: var(--font-sans); font-size: 0.78rem; color: var(--fg-muted); }
.pipe-foot { display: flex; align-items: center; justify-content: space-between; gap: 1rem; flex-wrap: wrap; padding: 0.72rem 1.15rem; border-top: 1px solid var(--border); background: var(--bg-alt); }
.pipe-trace { display: flex; align-items: center; flex-wrap: wrap; gap: 0.35rem; font-family: var(--font-mono); font-size: 0.74rem; color: var(--fg-dim); }
.pipe-trace-step { appearance: none; -webkit-appearance: none; border: 0; background: transparent; padding: 0.12rem 0.38rem; border-radius: 4px; font-family: inherit; font-size: inherit; color: var(--fg-dim); cursor: pointer; transition: color 0.14s ease, background 0.14s ease; }
.pipe-trace-step:hover { color: var(--fg); }
.pipe-trace-step.passed { color: var(--fg-muted); }
.pipe-trace-step.active { color: var(--accent); background: var(--accent-soft); font-weight: 600; }
.pipe-trace-arrow { color: var(--fg-dim); opacity: 0.55; user-select: none; }
.pipe-foot-actions { display: flex; align-items: center; gap: 0.45rem; flex-shrink: 0; }
.pipe-nav-btn { appearance: none; -webkit-appearance: none; border: 1px solid var(--border-strong); border-radius: var(--radius-sm); background: var(--bg-card); color: var(--fg-muted); font-family: var(--font-mono); font-size: 0.73rem; padding: 0.24rem 0.62rem; cursor: pointer; transition: color 0.14s ease, border-color 0.14s ease; }
.pipe-nav-btn:hover:not(:disabled) { color: var(--fg); border-color: var(--accent); }
.pipe-nav-btn:disabled { opacity: 0.38; cursor: not-allowed; }
.pipe-play-link { margin-left: 0.45rem; font-family: var(--font-sans); font-size: 0.8rem; font-weight: 550; color: var(--accent); white-space: nowrap; }
.pipe-play-link:hover { text-decoration: underline; }
.home-pillars { max-width: 1560px; margin: 0 auto; padding: clamp(2.75rem, 5.5vh, 4.25rem) clamp(1.5rem, 3.5vw, 3.5rem); display: grid; grid-template-columns: repeat(4, minmax(0, 1fr)); border-bottom: 1px solid var(--border); }
.pillar { position: relative; padding: 0.35rem clamp(1.1rem, 2.2vw, 2.25rem); }
.pillar:first-child { padding-left: 0; }
.pillar:last-child { padding-right: 0; }
.pillar + .pillar::before { content: ""; position: absolute; left: 0; top: 8%; bottom: 8%; width: 1px; background: linear-gradient(transparent, var(--border-strong), transparent); }
.pillar-metric { display: flex; align-items: baseline; gap: 0.42rem; font-family: var(--font-display); line-height: 1; margin-bottom: 0.75rem; }
.pillar-metric strong { font-weight: 400; font-size: clamp(2.4rem, 3.6vw, 3.35rem); letter-spacing: -0.05em; color: var(--fg); }
.pillar-metric em { font-style: italic; font-size: clamp(1.15rem, 1.5vw, 1.45rem); color: var(--accent); }
.pillar-title { font-family: var(--font-sans); font-size: 0.96rem; font-weight: 600; letter-spacing: -0.015em; color: var(--fg); margin-bottom: 0.32rem; }
.pillar p { margin: 0; font-size: 0.86rem; line-height: 1.55; color: var(--fg-muted); }
.home-bands { max-width: 1560px; margin: 0 auto; padding: 0 clamp(1.5rem, 3.5vw, 3.5rem); }
.book-list, .guide-list, .mod-list { display: grid; grid-template-columns: 240px minmax(0, 1fr); gap: 1.5rem clamp(2rem, 4.5vw, 4.25rem); padding: clamp(2.75rem, 5.5vh, 4.25rem) 0; border-bottom: 1px solid var(--border); align-items: start; }
.mod-list { border-bottom: none; padding-bottom: 1rem; }
.band-rail { position: sticky; top: calc(var(--mast-h) + 2rem); }
.band-rail h2 { margin: 0 0 0.55rem; font-family: var(--font-display); font-size: clamp(1.75rem, 2.3vw, 2.25rem); font-weight: 400; letter-spacing: -0.038em; line-height: 1.05; color: var(--fg); }
.band-note { margin: 0; font-size: 0.88rem; line-height: 1.5; color: var(--fg-muted); }
.band-link { display: inline-flex; align-items: center; gap: 0.35rem; margin-top: 1rem; font-family: var(--font-sans); font-size: 0.86rem; font-weight: 550; color: var(--accent); border-bottom: 1px solid transparent; padding-bottom: 2px; transition: border-color 0.16s ease; }
.band-link:hover { border-bottom-color: var(--accent); text-decoration: none; }
.band-actions { display: flex; flex-wrap: wrap; gap: 0.4rem; margin-top: 1rem; }
.band-body { min-width: 0; }
.chapter-ledger { display: grid; grid-template-columns: repeat(2, minmax(0, 1fr)); column-gap: clamp(1.75rem, 3.2vw, 3rem); border-top: 1px solid var(--border); }
.chapter-row { display: grid; grid-template-columns: 2.1rem minmax(0, 1fr) auto; align-items: baseline; gap: 0.25rem 0.7rem; padding: 1.1rem 0; border-bottom: 1px solid var(--border); color: var(--fg); transition: border-color 0.18s ease; }
.chapter-row:hover { border-bottom-color: var(--border-strong); text-decoration: none; }
.chapter-row-idx { font-family: var(--font-mono); font-size: 0.76rem; font-weight: 500; color: var(--fg-dim); font-variant-numeric: tabular-nums; transition: color 0.16s ease; }
.chapter-row:hover .chapter-row-idx { color: var(--accent); }
.chapter-row-main { display: flex; flex-direction: column; gap: 0.26rem; min-width: 0; }
.chapter-row-title { font-family: var(--font-sans); font-size: 1rem; font-weight: 560; letter-spacing: -0.015em; line-height: 1.3; color: var(--fg); transition: color 0.16s ease; }
.chapter-row:hover .chapter-row-title { color: var(--accent); }
.chapter-row-sum { font-size: 0.84rem; color: var(--fg-muted); line-height: 1.48; display: -webkit-box; -webkit-line-clamp: 2; -webkit-box-orient: vertical; overflow: hidden; }
.chapter-row-meta { display: inline-flex; align-items: baseline; gap: 0.65rem; flex-shrink: 0; padding-left: 0.5rem; }
.chapter-row-num { font-family: var(--font-mono); font-size: 0.72rem; color: var(--fg-dim); white-space: nowrap; font-variant-numeric: tabular-nums; }
.chapter-row-go { font-family: var(--font-mono); font-size: 0.86rem; color: var(--fg-dim); transition: transform 0.2s var(--ease), color 0.16s ease; }
.chapter-row:hover .chapter-row-go { transform: translateX(4px); color: var(--accent); }
.page-header { border-bottom: 1px solid var(--border); padding-bottom: 1.25rem; margin-bottom: 2rem; }
.page-header h1 { margin: 0.4rem 0 0.5rem; font-family: var(--font-display); font-size: clamp(2rem, 3.2vw, 2.75rem); font-weight: 400; letter-spacing: -0.038em; line-height: 1.08; }
.page-meta-row { display: flex; align-items: center; justify-content: space-between; gap: 1rem; flex-wrap: wrap; }
.raw-md-link { font-family: var(--font-mono); font-size: 0.75rem; color: var(--fg-muted); border: 1px solid var(--border); padding: 0.18rem 0.55rem; border-radius: var(--radius-sm); background: transparent; }
.raw-md-link:hover { color: var(--fg); border-color: var(--border-strong); text-decoration: none; }
.breadcrumb, .subtitle, .src-loc, .muted { color: var(--fg-muted); font-size: 0.86rem; }
.breadcrumb { font-family: var(--font-mono); font-size: 0.76rem; }
.breadcrumb a { color: var(--fg-muted); }
.breadcrumb a:hover { color: var(--accent); text-decoration: none; }
.table-wrap { margin: 1.15rem 0; width: 100%; overflow-x: auto; border: 1px solid var(--border); border-radius: var(--radius); background: var(--bg-card); -webkit-overflow-scrolling: touch; }
.table-wrap .dir-table { width: 100%; border: none; border-radius: 0; margin: 0; overflow: visible; font-size: 0.9rem; line-height: 1.5; }
.table-wrap .dir-table th { white-space: nowrap; padding: 0.65rem 1rem; }
.table-wrap .dir-table td { padding: 0.65rem 1rem; line-height: 1.5; }
.table-wrap .dir-table td:nth-child(n+3) { min-width: 240px; }
.table-wrap .dir-table tbody tr:hover { background: var(--bg-alt); }
.table-wrap .dir-table td code { white-space: nowrap; font-size: 0.83rem; }
.dir-table { width: 100%; border-collapse: collapse; background: var(--bg-card); border: 1px solid var(--border); border-radius: var(--radius); overflow: hidden; }
.dir-table th, .dir-table td { text-align: left; padding: 0.65rem 0.85rem; border-bottom: 1px solid var(--border); vertical-align: top; }
.dir-table tr:last-child td { border-bottom: none; }
.dir-table th { font-family: var(--font-mono); font-size: 0.72rem; text-transform: uppercase; letter-spacing: 0.06em; color: var(--fg-muted); background: var(--bg-alt); }
.def-count { font-family: var(--font-mono); font-size: 0.82rem; color: var(--fg-muted); white-space: nowrap; }
.code-tree { border-top: 1px solid var(--border); border-bottom: 1px solid var(--border); background: transparent; }
.code-tree-dir { border-bottom: 1px solid var(--border); }
.code-tree-dir:last-child { border-bottom: none; }
.code-tree-summary { display: block; padding: 0.8rem 0.5rem; cursor: pointer; user-select: none; background: transparent; transition: background 0.12s ease; }
.code-tree-summary:hover { background: var(--bg-alt); }
.code-tree-head { display: flex; align-items: center; gap: 0.6rem; }
.code-tree-name, .code-tree-link, .code-tree-link code { font-family: var(--font-mono); font-weight: 560; font-size: 0.9rem; color: var(--fg); background: none; border: none; padding: 0; }
.code-tree-link:hover, .code-tree-link:hover code { color: var(--accent); text-decoration: none; }
.code-tree-head .code-row-count { margin-left: auto; }
.code-tree-summary .code-row-sum { margin-left: 1.35rem; }
.code-tree-children { padding: 0 0 0 1.25rem; border-top: 1px solid var(--border); background: transparent; }
.code-tree-children > .code-tree-dir, .code-tree-children > .code-row { border-left: 1px solid var(--border); }
.code-tree-children > .code-row:last-child, .code-tree-children > .code-tree-dir:last-child { border-bottom: none; }
.code-row { display: block; padding: 0.75rem 0.75rem; border-bottom: 1px solid var(--border); color: var(--fg); background: transparent; transition: background 0.12s ease, box-shadow 0.12s ease; }
.code-row:last-child { border-bottom: none; }
.code-row:hover { background: var(--bg-alt); box-shadow: inset 2px 0 0 var(--accent); text-decoration: none; }
.code-row-head { display: flex; align-items: baseline; justify-content: space-between; gap: 1rem; }
.code-row-head code { background: none; border: none; padding: 0; font-weight: 560; font-size: 0.89rem; color: var(--fg); transition: color 0.14s ease; }
.code-row:hover .code-row-head code { color: var(--accent); }
.code-row-count { font-family: var(--font-mono); font-size: 0.74rem; color: var(--fg-dim); white-space: nowrap; font-variant-numeric: tabular-nums; }
.code-row-sum { margin-top: 0.22rem; font-size: 0.84rem; color: var(--fg-muted); }
.item-group { margin: 2.25rem 0; }
.item-group > h2 { border-bottom: 1px solid var(--border); padding-bottom: 0.45rem; font-family: var(--font-display); font-size: 1.45rem; font-weight: 400; letter-spacing: -0.028em; }
.doc-item { border: 1px solid var(--border); border-radius: var(--radius); padding: 1.05rem 1.25rem; margin: 1rem 0; background: var(--bg-card); }
.item-header { display: flex; justify-content: space-between; align-items: baseline; gap: 0.75rem; flex-wrap: wrap; }
.item-title { display: flex; align-items: baseline; gap: 0.45rem; flex-wrap: wrap; }
.item-name { margin: 0; font-size: 1.08rem; font-family: var(--font-mono); }
.anchor-link { color: var(--fg-dim); font-weight: 600; }
.sig { margin: 0.65rem 0; }
.badge { display: inline-block; font-size: 0.7rem; font-weight: 600; padding: 0.08rem 0.42rem; border-radius: 3px; border: 1px solid var(--border); font-family: var(--font-mono); text-transform: uppercase; letter-spacing: 0.03em; }
.badge-kind { background: var(--bg-alt); color: var(--fg); }
.badge-req { color: var(--req); border-color: var(--req); }
.badge-ens { color: var(--ens); border-color: var(--ens); }
.badge-inv { color: var(--inv); border-color: var(--inv); }
.badge-unsafe { color: var(--danger); border-color: var(--danger); }
.badge-const, .badge-sealed, .badge-default { color: var(--warn); border-color: var(--warn); }
.contracts { margin: 0.5rem 0 0.75rem; display: flex; flex-direction: column; gap: 0.3rem; }
.contract { display: flex; align-items: baseline; gap: 0.45rem; flex-wrap: wrap; }
.callout { border: 1px solid var(--border); border-left: 3px solid var(--accent); background: var(--bg-card); padding: 0.6rem 0.9rem; border-radius: var(--radius-sm); margin: 0.8rem 0; }
.callout-panics, .callout-safety { border-left-color: var(--danger); }
.callout-errors, .callout-ownership { border-left-color: var(--warn); }
.callout-complexity { border-left-color: var(--inv); }
.callout-label { font-family: var(--font-mono); font-size: 0.8rem; font-weight: 700; margin-right: 0.3rem; }
.sub-section { margin-top: 1rem; }
.sub-section h4 { margin: 0.5rem 0; font-family: var(--font-mono); font-size: 0.74rem; text-transform: uppercase; letter-spacing: 0.06em; color: var(--fg-dim); }
.member-list { list-style: none; padding: 0; margin: 0; }
.member-list li { padding: 0.4rem 0; border-top: 1px solid var(--border); }
.method-item { border-top: 1px solid var(--border); padding: 0.7rem 0; }
.method-head { display: flex; align-items: baseline; gap: 0.5rem; flex-wrap: wrap; }
.method-head .sig { flex: 1; margin: 0; }
.conformance-item { border-top: 1px solid var(--border); padding: 0.65rem 0; }
.guide-body h2 { border-bottom: 1px solid var(--border); padding-bottom: 0.4rem; margin-top: 2.35rem; font-family: var(--font-display); font-size: 1.65rem; font-weight: 400; letter-spacing: -0.03em; }
.guide-body h3, .guide-body h4 { margin-top: 1.55rem; letter-spacing: -0.015em; }
.guide-body blockquote { border-left: 2px solid var(--accent); margin: 1.1rem 0; padding: 0.25rem 1.05rem; color: var(--fg-muted); }
.guide-body hr { border: 0; border-top: 1px solid var(--border); margin: 1.85rem 0; }
.guide-body table { margin: 1rem 0; }
.guide-body .table-wrap table { margin: 0; }
.code-wrap { position: relative; margin: 1rem 0; }
.code-wrap > pre { margin: 0; }
.code-wrap.code-wrap-sc { border: 1px solid var(--border); border-radius: var(--radius); background: var(--ed-bg); overflow: clip; }
.code-wrap.code-wrap-sc .code-pane-head { position: sticky; top: var(--mast-h); z-index: 12; padding: 0.34rem 0.7rem; background: var(--bg-alt); border-top-left-radius: calc(var(--radius) - 1px); border-top-right-radius: calc(var(--radius) - 1px); }
.code-wrap.code-wrap-sc .play-editor-wrap.play-editor-readonly { min-height: 0; flex: none; border-bottom-left-radius: calc(var(--radius) - 1px); border-bottom-right-radius: calc(var(--radius) - 1px); }
.code-wrap.code-wrap-sc.has-output .play-editor-wrap.play-editor-readonly { border-bottom-left-radius: 0; border-bottom-right-radius: 0; }
.code-wrap.code-wrap-sc .play-editor-readonly .play-editor-stage { min-height: 0; cursor: text; }
.code-wrap.code-wrap-sc .play-editor-readonly .play-gutter { padding: 10px 10px 10px 6px; min-width: 42px; }
.code-wrap.code-wrap-sc .play-editor-readonly .play-highlight { padding: 10px 14px; pointer-events: auto; user-select: text; }
.code-wrap.code-wrap-sc .code-output { border: 0; border-top: 1px solid var(--border); border-radius: 0 0 calc(var(--radius) - 1px) calc(var(--radius) - 1px); }
.code-wrap.has-output > pre { border-bottom-left-radius: 0; border-bottom-right-radius: 0; border-bottom: 0; }
.code-tools { position: absolute; top: 0.45rem; right: 0.45rem; display: flex; align-items: center; gap: 0.3rem; z-index: 2; }
.code-tools-inline { display: flex; align-items: center; gap: 0.3rem; }
.code-tool-btn { display: inline-flex; align-items: center; justify-content: center; gap: 0.28rem; font-family: var(--font-mono); font-size: 0.72rem; line-height: 1.1; padding: 0.22rem 0.52rem; border: 1px solid var(--border); border-radius: var(--radius-sm); background: var(--bg-card); color: var(--fg-muted); cursor: pointer; transition: border-color 0.12s ease, color 0.12s ease, background 0.12s ease; }
.code-tool-btn:hover:not(:disabled) { color: var(--fg); border-color: var(--border-strong); background: var(--bg-alt); }
.code-tool-btn:disabled { opacity: 0.55; cursor: wait; }
.code-tool-run, .code-tool-play { color: var(--ink-btn-fg); border-color: var(--ink-btn-bg); background: var(--ink-btn-bg); font-weight: 600; }
.code-tool-run:hover:not(:disabled), .code-tool-play:hover:not(:disabled) { opacity: 0.85; color: var(--ink-btn-fg); background: var(--ink-btn-bg); border-color: var(--ink-btn-bg); }
.code-tool-copy { padding: 0.22rem 0.36rem; min-width: 26px; min-height: 24px; }
.code-tool-copy svg { display: block; width: 14px; height: 14px; }
.code-tool-copy.copied { color: var(--req); border-color: var(--req); }
.code-output { border: 1px solid var(--border); border-bottom-left-radius: var(--radius); border-bottom-right-radius: var(--radius); background: var(--bg-code); overflow: hidden; }
.code-output[hidden] { display: none; }
.code-output-head { display: flex; align-items: center; justify-content: space-between; gap: 0.5rem; padding: 0.3rem 0.75rem; background: var(--bg-card); border-bottom: 1px solid var(--border); font-family: var(--font-mono); font-size: 0.72rem; color: var(--fg-muted); }
.code-output-status { font-weight: 500; }
.code-output-status.ok { color: var(--req); }
.code-output-status.err { color: var(--danger); }
.code-output-status.warn { color: var(--warn); }
.code-output-status.busy { color: var(--accent); }
.code-output-close { border: 0; background: transparent; color: var(--fg-muted); cursor: pointer; font-size: 0.92rem; line-height: 1; padding: 0.05rem 0.32rem; border-radius: 3px; }
.code-output-close:hover { color: var(--fg); background: var(--bg-alt); }
.code-output-body { margin: 0; padding: 0.65rem 0.9rem; font-family: var(--font-mono); font-size: 0.83rem; line-height: 1.5; white-space: pre-wrap; overflow-x: auto; max-height: 320px; overflow-y: auto; border: 0; border-radius: 0; background: transparent; color: var(--fg); }
.code-output-stderr { color: var(--danger); }
.code-output-empty { color: var(--fg-muted); font-style: italic; }
.chapter-pager { margin-top: 3rem; padding-top: 1.25rem; border-top: 1px solid var(--border); display: grid; grid-template-columns: 1fr 1fr; gap: 0.85rem; }
.pager-link { display: flex; flex-direction: column; gap: 0.22rem; padding: 0.95rem 1.1rem; border: 1px solid var(--border); border-radius: var(--radius); background: var(--bg-card); color: var(--fg); transition: border-color 0.14s ease, background 0.14s ease; }
.pager-link:hover { border-color: var(--border-strong); background: var(--bg-alt); text-decoration: none; }
.pager-next { text-align: right; }
.pager-dir { font-family: var(--font-mono); font-size: 0.72rem; text-transform: uppercase; letter-spacing: 0.06em; color: var(--fg-dim); }
.pager-title { font-weight: 600; font-size: 0.94rem; }
.content.narrow.search-shell { max-width: 1800px; padding: clamp(2.5rem, 6vh, 4.25rem) clamp(1.25rem, 3vw, 2.75rem) 5rem; }
.search-hero { display: flex; align-items: flex-end; justify-content: space-between; gap: 1rem 2rem; flex-wrap: wrap; margin-bottom: 2.25rem; }
.search-hero-left .hero-overline { margin-bottom: 0.85rem; }
.search-hero h1 { margin: 0; font-family: var(--font-display); font-size: clamp(2.75rem, 5vw, 4.1rem); font-weight: 400; letter-spacing: -0.048em; line-height: 0.96; color: var(--fg); }
.search-corpus { margin: 0 0 0.35rem; font-family: var(--font-mono); font-size: 0.8rem; color: var(--fg-dim); font-variant-numeric: tabular-nums; }
.search-bar { display: flex; align-items: center; gap: 0.85rem; padding: 0.7rem 0; border-bottom: 1.5px solid var(--border-strong); transition: border-color 0.18s ease; }
.search-bar:focus-within { border-bottom-color: var(--accent); }
.search-input-ico { color: var(--fg-dim); flex-shrink: 0; transition: color 0.16s ease; }
.search-bar:focus-within .search-input-ico { color: var(--accent); }
.search-bar input { flex: 1; min-width: 0; padding: 0.25rem 0; font-family: var(--font-sans); font-size: clamp(1.08rem, 1.7vw, 1.35rem); font-weight: 450; letter-spacing: -0.015em; border: none; outline: none; background: transparent; color: var(--fg); }
.search-bar input::placeholder { color: var(--fg-dim); }
.search-clear-btn { appearance: none; -webkit-appearance: none; width: 28px; height: 28px; border: 1px solid var(--border); border-radius: var(--radius-sm); background: transparent; color: var(--fg-muted); font-size: 1.05rem; line-height: 1; cursor: pointer; display: inline-flex; align-items: center; justify-content: center; flex-shrink: 0; transition: color 0.14s ease, border-color 0.14s ease; }
.search-clear-btn[hidden] { display: none; }
.search-clear-btn:hover { color: var(--fg); border-color: var(--border-strong); }
.kind-pills { display: flex; flex-wrap: wrap; gap: 0.25rem 1.55rem; border-bottom: 1px solid var(--border); margin-top: 0.35rem; }
.kind-pill { display: inline-flex; align-items: baseline; gap: 0.42rem; padding: 0.72rem 0; margin-bottom: -1px; border: none; border-bottom: 2px solid transparent; background: transparent; color: var(--fg-muted); font-family: var(--font-sans); font-size: 0.86rem; font-weight: 500; cursor: pointer; transition: color 0.16s ease, border-color 0.16s ease; }
.kind-pill:hover { color: var(--fg); }
.kind-pill.active { color: var(--fg); border-bottom-color: var(--accent); font-weight: 600; }
.kind-count { font-family: var(--font-mono); font-size: 0.72rem; color: var(--fg-dim); font-variant-numeric: tabular-nums; }
.kind-pill.active .kind-count { color: var(--accent); }
.kind-count:empty { display: none; }
.search-meta-bar { display: flex; align-items: center; justify-content: space-between; gap: 1rem; flex-wrap: wrap; margin: 1.25rem 0 0.5rem; }
.search-page-meta { margin: 0; font-family: var(--font-mono); font-size: 0.78rem; color: var(--fg-dim); }
.search-keys { display: inline-flex; align-items: center; gap: 1rem; font-family: var(--font-mono); font-size: 0.72rem; color: var(--fg-dim); }
.search-keys kbd { display: inline-block; padding: 0.05rem 0.34rem; margin-right: 0.2rem; border: 1px solid var(--border); border-radius: 3px; background: var(--bg-card); color: var(--fg-muted); font-family: var(--font-mono); font-size: 0.68rem; }
.search-page-results { border-top: 1px solid var(--border); }
.search-page-results:empty { display: none; }
.search-page-results .search-hit { padding: 0.9rem 0.65rem; }
.search-group-head { display: flex; align-items: baseline; justify-content: space-between; gap: 1rem; padding: 1.55rem 0.65rem 0.55rem; border-bottom: 1px solid var(--border); }
.search-group-head:first-child { padding-top: 0.85rem; }
.search-group-title { font-family: var(--font-mono); font-size: 0.72rem; font-weight: 600; text-transform: uppercase; letter-spacing: 0.11em; color: var(--accent); }
.search-group-more { appearance: none; -webkit-appearance: none; border: 0; background: transparent; padding: 0; font-family: var(--font-mono); font-size: 0.74rem; color: var(--fg-muted); cursor: pointer; transition: color 0.14s ease; }
.search-group-more:hover { color: var(--accent); }
.search-empty { padding: 3rem 1.5rem; text-align: center; font-family: var(--font-mono); font-size: 0.86rem; color: var(--fg-muted); }
.cmd-backdrop { position: fixed; inset: 0; background: rgba(0, 0, 0, 0.64); backdrop-filter: blur(8px); -webkit-backdrop-filter: blur(8px); z-index: 100; display: flex; align-items: flex-start; justify-content: center; padding: 11vh 1rem 1rem; }
.cmd-backdrop[hidden] { display: none; }
.cmd-modal { width: 100%; max-width: 660px; background: var(--bg-card); border: 1px solid var(--border-strong); border-radius: var(--radius); box-shadow: 0 28px 72px rgba(0, 0, 0, 0.58); overflow: hidden; }
.cmd-input-row { display: flex; align-items: center; border-bottom: 1px solid var(--border); padding: 0.8rem 1rem; gap: 0.7rem; }
.cmd-input-row svg { color: var(--fg-dim); flex-shrink: 0; }
.cmd-input-row input { flex: 1; border: none; outline: none; background: transparent; color: var(--fg); font-size: 0.98rem; font-family: var(--font-sans); }
.cmd-input-row kbd { font-family: var(--font-mono); font-size: 0.7rem; padding: 0.08rem 0.35rem; border: 1px solid var(--border); border-radius: 3px; background: var(--bg-alt); color: var(--fg-muted); }
.cmd-list { max-height: 54vh; overflow-y: auto; }
.cmd-foot { display: flex; align-items: center; justify-content: space-between; gap: 0.75rem; padding: 0.5rem 1rem; border-top: 1px solid var(--border); background: var(--bg-alt); font-family: var(--font-mono); font-size: 0.7rem; color: var(--fg-dim); }
.cmd-foot kbd { padding: 0.04rem 0.28rem; margin-right: 0.16rem; border: 1px solid var(--border); border-radius: 3px; background: var(--bg-card); color: var(--fg-muted); font-family: var(--font-mono); font-size: 0.66rem; }
.cmd-empty { padding: 1.75rem 1rem; color: var(--fg-muted); font-family: var(--font-mono); font-size: 0.84rem; text-align: center; }
.play-shell { max-width: 1800px; margin: 0 auto; padding: 1rem clamp(1.25rem, 3vw, 2.75rem) 1.5rem; display: flex; flex-direction: column; gap: 0.85rem; min-height: calc(100vh - var(--mast-h)); }
.play-toolbar { display: flex; align-items: center; justify-content: space-between; gap: 0.75rem; flex-wrap: wrap; }
.play-toolbar-left, .play-toolbar-actions { display: flex; align-items: center; gap: 0.5rem; flex-wrap: wrap; }
.play-title { margin: 0; font-family: var(--font-display); font-size: 1.5rem; font-weight: 400; letter-spacing: -0.03em; }
.play-toolbar .btn { min-height: 34px; padding: 0 0.85rem; font-size: 0.84rem; }
.play-select { padding: 0.42rem 0.65rem; border: 1px solid var(--border); border-radius: 6px; background: var(--bg-card); color: var(--fg); font-size: 0.88rem; font-family: var(--font-sans); }
.play-inspect-panel { display: flex; flex-direction: column; flex: 1; min-height: 0; overflow: hidden; }
.play-inspect-panel[hidden] { display: none; }
.play-inspect-bar { display: flex; align-items: center; gap: 0.5rem; flex-wrap: wrap; padding: 0.42rem 0.7rem; border-bottom: 1px solid var(--border); background: var(--bg-alt); }
.play-stage-group { display: inline-flex; align-items: center; border: 1px solid var(--border); border-radius: 6px; overflow: hidden; background: var(--bg-card); }
.play-stage-btn { appearance: none; -webkit-appearance: none; padding: 0.25rem 0.58rem; border: none; border-right: 1px solid var(--border); background: transparent; color: var(--fg-muted); font-family: var(--font-sans); font-size: 0.78rem; font-weight: 500; cursor: pointer; }
.play-stage-btn:last-child { border-right: none; }
.play-stage-btn:hover { color: var(--fg); }
.play-stage-btn.active { background: var(--accent-soft); color: var(--accent); font-weight: 600; }
.play-select-sm { padding: 0.26rem 0.5rem; font-size: 0.8rem; font-family: var(--font-mono); }
.play-flags-input { flex: 1; min-width: 150px; padding: 0.26rem 0.55rem; border: 1px solid var(--border); border-radius: 6px; background: var(--bg-card); color: var(--fg); font-family: var(--font-mono); font-size: 0.8rem; }
.play-flags-input:focus { outline: none; border-color: var(--accent); }
.play-banner { padding: 0.65rem 0.9rem; border: 1px solid var(--warn); border-radius: 6px; background: var(--bg-alt); color: var(--fg); font-size: 0.88rem; }
.play-workspace { display: grid; grid-template-columns: minmax(0, 1.05fr) minmax(0, 0.95fr); gap: 0.85rem; flex: 1; min-height: 540px; }
.play-pane { display: flex; flex-direction: column; border: 1px solid var(--border); border-radius: var(--radius); background: var(--bg-card); overflow: hidden; }
.play-pane-head { display: flex; align-items: center; justify-content: space-between; gap: 0.75rem; padding: 0.45rem 0.8rem; border-bottom: 1px solid var(--border); background: var(--bg-alt); font-size: 0.82rem; }
.play-pane-title-group { display: inline-flex; align-items: center; gap: 0.45rem; }
.play-pane-label { font-family: var(--font-mono); font-weight: 600; }
.play-lsp-badge { appearance: none; -webkit-appearance: none; font-family: var(--font-mono); font-size: 0.72rem; line-height: 1.1; padding: 0.16rem 0.48rem; border-radius: 999px; border: 1px solid var(--border); background: var(--bg-card); color: var(--fg-muted); cursor: pointer; }
.play-lsp-badge.lsp-ok { color: var(--req); border-color: var(--req); }
.play-lsp-badge.lsp-warn { color: var(--warn); border-color: var(--warn); }
.play-lsp-badge.lsp-err { color: var(--danger); border-color: var(--danger); }
.play-lsp-badge.lsp-busy { color: var(--accent); border-color: var(--accent); }
.play-mini-btn { appearance: none; -webkit-appearance: none; font-family: var(--font-sans); font-size: 0.73rem; line-height: 1.1; padding: 0.16rem 0.45rem; border-radius: 4px; border: 1px solid var(--border); background: transparent; color: var(--fg-muted); cursor: pointer; }
.play-mini-btn.active { background: var(--accent-soft); color: var(--accent); border-color: var(--accent); }
.play-mini-btn:hover { color: var(--fg); border-color: var(--accent); }
.play-status { font-family: var(--font-mono); font-size: 0.78rem; color: var(--fg-muted); }
.play-status.status-ok { color: var(--req); }
.play-status.status-warn { color: var(--warn); }
.play-status.status-err { color: var(--danger); }
.play-status.status-busy { color: var(--accent); }
.play-metrics { font-family: var(--font-mono); font-size: 0.76rem; color: var(--fg-muted); white-space: nowrap; flex-shrink: 0; }
.play-editor-wrap { position: relative; display: flex; flex: 1; min-height: 480px; overflow: hidden; background: var(--ed-bg); }
.play-gutter { margin: 0; padding: 14px 10px 14px 8px; min-width: 50px; text-align: right; color: var(--fg-muted); background: var(--ed-bg); border: none; border-right: 1px solid var(--border); border-radius: 0; font-family: var(--font-mono); font-size: 13.5px; line-height: 22px; user-select: none; overflow: hidden; flex-shrink: 0; }
.gut-line { position: relative; height: 22px; line-height: 22px; padding-left: 10px; }
.gut-line.gut-active { color: var(--gut-active-fg); font-weight: 600; }
.gut-line.gut-err::before, .gut-line.gut-warn::before { content: ""; position: absolute; left: 1px; top: 50%; width: 6px; height: 6px; border-radius: 50%; transform: translateY(-50%); }
.gut-line.gut-err::before { background: var(--diag-err); }
.gut-line.gut-warn::before { background: var(--diag-warn); }
.play-editor-stage { position: relative; flex: 1; min-width: 0; min-height: 480px; overflow: auto; cursor: text; background: var(--ed-bg); }
.play-editor-stage.ctrl-link-mode { cursor: pointer; }
.play-surface { position: relative; min-width: 100%; min-height: 100%; width: max-content; }
.play-sel-layer { position: absolute; inset: 0; pointer-events: none; z-index: 0; }
.ed-active-line { position: absolute; left: 0; right: 0; height: 22px; background: var(--ed-active-line); box-shadow: inset 0 1px 0 var(--ed-active-line-border), inset 0 -1px 0 var(--ed-active-line-border); }
.ed-sel { position: absolute; height: 22px; background: var(--ed-sel-bg-blur); border-radius: 2px; }
.play-editor-stage.focused .ed-sel { background: var(--ed-sel-bg); }
.ed-def-link { position: absolute; height: 20px; border-bottom: 1.5px solid var(--accent); pointer-events: none; }
.play-highlight { position: relative; z-index: 1; margin: 0; padding: 14px 16px; border: none; border-radius: 0; background: transparent; color: var(--fg); font-family: var(--font-mono); font-size: 13.5px; font-weight: 400; line-height: 22px; letter-spacing: normal; word-spacing: normal; font-variant-ligatures: none; tab-size: 4; white-space: pre; pointer-events: none; user-select: none; box-sizing: border-box; }
.ed-line { height: 22px; line-height: 22px; white-space: pre; }
.inlay-slot { display: inline; padding: 0 3px; user-select: none; pointer-events: none; }
.inlay-hint { display: inline; padding: 1px 4px; border-radius: 3px; background: var(--inlay-bg); color: var(--inlay-fg); font-family: var(--font-mono); font-size: 0.88em; font-style: normal; font-weight: 400; line-height: 1; vertical-align: baseline; }
.play-caret { position: absolute; z-index: 2; width: 2px; height: 20px; margin-top: 1px; background: var(--ed-caret); pointer-events: none; animation: sc-caret-blink 1.06s steps(1, end) infinite; }
.play-caret.typing { animation: none; opacity: 1; }
.play-caret[hidden] { display: none; }
@keyframes sc-caret-blink { 0%, 50% { opacity: 1; } 50.01%, 100% { opacity: 0; } }
.play-code-input { position: absolute; top: 14px; left: 16px; width: 2px; height: 22px; padding: 0; margin: 0; border: 0; outline: none; resize: none; background: transparent; color: transparent; caret-color: transparent; opacity: 0; pointer-events: none; overflow: hidden; white-space: pre; overflow-wrap: normal; z-index: 0; }
.tok-kw { color: var(--tok-kw); }
.tok-builtin-type { color: var(--tok-builtin-type); }
.tok-fn, .tok-method { color: var(--tok-fn); }
.tok-type, .tok-enum, .tok-iface, .tok-tparam, .tok-ns { color: var(--tok-type); }
.tok-enum-mem, .tok-prop { color: var(--tok-prop); }
.tok-str { color: var(--tok-str); }
.tok-num { color: var(--tok-num); }
.tok-cmt { color: var(--tok-cmt); font-style: italic; }
.tok-attr { color: var(--tok-attr); }
.tok-var { color: var(--tok-var); }
.tok-param { color: var(--tok-param); }
.tok-brk-0 { color: var(--tok-brk-0); }
.tok-brk-1 { color: var(--tok-brk-1); }
.tok-brk-2 { color: var(--tok-brk-2); }
.diag-err { text-decoration: underline wavy var(--diag-err); text-decoration-thickness: 1.5px; text-underline-offset: 2px; }
.diag-warn { text-decoration: underline wavy var(--diag-warn); text-decoration-thickness: 1.5px; text-underline-offset: 2px; }
.diag-info { text-decoration: underline dotted var(--diag-info); text-underline-offset: 2px; }
.play-popover { position: fixed; z-index: 200; background: var(--hover-bg); border: 1px solid var(--hover-border); border-radius: 4px; box-shadow: var(--hover-shadow); color: var(--fg); font-family: var(--font-sans); font-size: 13px; line-height: 1.45; }
.play-popover[hidden] { display: none; }
.play-hover { padding: 0; width: max-content; min-width: 180px; max-width: min(560px, calc(100vw - 24px)); max-height: min(360px, calc(100vh - 32px)); overflow-y: auto; pointer-events: auto; user-select: text; }
.hover-row { padding: 6px 10px; }
.hover-row + .hover-row { border-top: 1px solid var(--hover-sep); }
.hover-row-code { padding: 6px 10px; }
.play-hover pre, .comp-doc pre, .play-sig pre { margin: 0; padding: 0; border: none; border-radius: 0; background: transparent; overflow-x: auto; font-family: var(--font-mono); font-size: 12.5px; line-height: 1.45; white-space: pre-wrap; word-break: break-word; }
.play-hover pre code, .comp-doc pre code, .play-sig pre code { background: transparent; padding: 0; border: none; border-radius: 0; font-size: inherit; color: var(--fg); }
.hover-layout { font-family: var(--font-mono); font-size: 12px; color: var(--fg-muted); display: flex; flex-wrap: wrap; gap: 0.75rem; }
.hover-md { font-size: 13px; line-height: 1.5; color: var(--fg); }
.hover-md p { margin: 0 0 6px; }
.hover-md p:last-child { margin-bottom: 0; }
.hover-md h1, .hover-md h2, .hover-md h3 { margin: 6px 0 4px; font-size: 13px; font-weight: 600; color: var(--fg); }
.hover-md h1:first-child, .hover-md h2:first-child, .hover-md h3:first-child { margin-top: 0; }
.hover-md ul { margin: 4px 0 6px; padding-left: 18px; }
.hover-md li { margin: 2px 0; }
.hover-md code { font-family: var(--font-mono); font-size: 12px; background: var(--hover-code-bg); padding: 1px 4px; border-radius: 3px; color: var(--fg); }
.hover-md .hover-ref { color: var(--accent); background: var(--hover-code-bg); font-family: var(--font-mono); font-size: 12px; padding: 1px 4px; border-radius: 3px; }
.hover-md pre.hover-example { margin: 6px 0; padding: 6px 8px; background: var(--hover-code-bg); border-radius: 3px; border: 1px solid var(--hover-sep); }
.hover-md pre.hover-example:last-child { margin-bottom: 0; }
.hover-diag { display: flex; align-items: baseline; gap: 6px; font-family: var(--font-sans); font-size: 12.5px; line-height: 1.45; border-left: 3px solid transparent; }
.hover-diag-err { border-left-color: var(--diag-err); }
.hover-diag-warn { border-left-color: var(--diag-warn); }
.hover-diag-info { border-left-color: var(--diag-info); }
.hover-diag-msg { color: var(--fg); word-break: break-word; }
.hover-diag-src { color: var(--fg-muted); font-size: 11.5px; white-space: nowrap; }
.play-sig { padding: 0; width: max-content; min-width: 180px; max-width: min(560px, calc(100vw - 24px)); pointer-events: none; }
.sig-head { display: flex; align-items: baseline; gap: 8px; }
.sig-index { font-family: var(--font-mono); font-size: 11px; color: var(--fg-muted); flex-shrink: 0; }
.sig-active { font-weight: 700; color: var(--suggest-match); }
.play-complete { display: flex; align-items: stretch; padding: 0; overflow: hidden; max-width: min(740px, calc(100vw - 24px)); }
.comp-list { min-width: 260px; max-width: 420px; max-height: 264px; overflow-y: auto; padding: 3px 0; flex-shrink: 0; }
.comp-doc { width: 300px; max-height: 264px; overflow-y: auto; border-left: 1px solid var(--hover-sep); background: var(--hover-bg); padding: 0; }
.comp-doc[hidden] { display: none; }
.comp-item { appearance: none; -webkit-appearance: none; width: 100%; height: 24px; display: flex; align-items: center; gap: 7px; padding: 0 10px 0 7px; border: none; border-radius: 0; background: transparent; color: var(--fg); font-family: var(--font-mono); font-size: 12.5px; text-align: left; cursor: pointer; }
.comp-item:hover { background: var(--hover-code-bg); }
.comp-item.selected, .comp-item.selected:hover { background: var(--suggest-sel-bg); color: var(--suggest-sel-fg); }
.comp-item.selected .comp-detail { color: rgba(255, 255, 255, 0.82); }
.comp-item.selected .comp-match { color: #75beff; }
.comp-kind { width: 18px; height: 18px; display: inline-flex; align-items: center; justify-content: center; font-family: var(--font-mono); font-size: 10px; font-weight: 700; border-radius: 3px; flex-shrink: 0; background: var(--hover-code-bg); color: var(--fg-muted); }
.comp-kind-fn { color: #b180d7; background: rgba(177, 128, 215, 0.16); }
.comp-kind-var { color: #4fc1ff; background: rgba(79, 193, 255, 0.16); }
.comp-kind-type { color: #ee9d28; background: rgba(238, 157, 40, 0.16); }
.comp-kind-kw { color: var(--tok-kw); background: rgba(255, 123, 114, 0.14); }
.comp-kind-attr { color: var(--tok-attr); background: rgba(227, 179, 65, 0.16); }
.comp-kind-mod { color: #4ec9b0; background: rgba(78, 201, 176, 0.16); }
.comp-label { overflow: hidden; text-overflow: ellipsis; white-space: nowrap; flex-shrink: 0; max-width: 220px; }
.comp-match { background: transparent; color: var(--suggest-match); font-weight: 700; }
.comp-detail { margin-left: auto; padding-left: 10px; font-size: 11.5px; color: var(--fg-muted); overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
.play-tabs { display: flex; gap: 0.25rem; flex-wrap: wrap; }
.play-tab { display: inline-flex; align-items: center; gap: 0.35rem; padding: 0.22rem 0.6rem; border: 1px solid transparent; border-radius: 5px; background: transparent; color: var(--fg-muted); font-size: 0.8rem; font-weight: 500; cursor: pointer; font-family: var(--font-sans); }
.play-tab.active { background: var(--bg-card); color: var(--fg); border-color: var(--border); }
.play-prob-count { font-family: var(--font-mono); font-size: 0.72rem; padding: 0.02rem 0.36rem; border-radius: 999px; background: var(--bg-alt); color: var(--fg-muted); }
.play-prob-count.has-err { background: rgba(241, 76, 76, 0.18); color: var(--diag-err); }
.play-prob-count.has-warn { background: rgba(204, 167, 0, 0.18); color: var(--diag-warn); }
.play-problems { flex: 1; overflow-y: auto; background: var(--bg-card); padding: 4px 0; }
.play-prob-empty { padding: 12px 14px; color: var(--fg-muted); font-size: 12.5px; }
.play-prob-file { display: flex; align-items: center; gap: 6px; padding: 4px 10px; font-family: var(--font-sans); font-size: 12.5px; font-weight: 600; color: var(--fg); }
.play-prob-file-badge { margin-left: auto; font-family: var(--font-mono); font-size: 11px; padding: 0 6px; border-radius: 999px; background: var(--hover-code-bg); color: var(--fg-muted); }
.play-prob-row { appearance: none; -webkit-appearance: none; width: 100%; display: flex; align-items: baseline; gap: 7px; padding: 4px 12px 4px 24px; border: none; background: transparent; color: var(--fg); text-align: left; cursor: pointer; font-family: var(--font-sans); font-size: 12.5px; line-height: 1.4; }
.play-prob-row:hover { background: var(--hover-code-bg); }
.prob-icon { width: 15px; height: 15px; display: inline-flex; align-items: center; justify-content: center; border-radius: 50%; font-size: 10px; font-weight: 700; flex-shrink: 0; line-height: 1; }
.prob-icon-err { color: var(--diag-err); border: 1.5px solid var(--diag-err); }
.prob-icon-warn { color: var(--diag-warn); font-size: 12px; }
.prob-icon-info { color: var(--diag-info); border: 1.5px solid var(--diag-info); }
.prob-msg { color: var(--fg); word-break: break-word; }
.prob-src { color: var(--fg-muted); font-size: 11.5px; white-space: nowrap; }
.prob-loc { margin-left: auto; padding-left: 8px; font-family: var(--font-mono); font-size: 11.5px; color: var(--fg-muted); flex-shrink: 0; white-space: nowrap; }
.play-output { flex: 1; margin: 0; border: none; border-radius: 0; background: var(--bg-card); padding: 0.9rem 1rem; font-size: 0.86rem; line-height: 1.55; white-space: pre-wrap; word-break: break-word; overflow: auto; }
.play-hotspot { white-space: pre; word-break: normal; font-size: 0.8rem; line-height: 1.5; }
.play-inspect { flex: 1; overflow: auto; background: var(--ed-bg); color: var(--fg); font-family: var(--font-mono); font-size: 12.5px; line-height: 1.55; padding: 8px 0; white-space: pre; }
.code-inspect-panel { display: flex; flex-direction: column; }
.code-inspect-panel[hidden] { display: none; }
.code-inspect-body { max-height: 440px; }
.code-output-body[hidden] { display: none; }
.code-wrap .play-highlight > .ed-line { border-left: 3px solid transparent; padding-left: 4px; margin-left: -7px; transition: background-color 60ms linear; }
.play-inspect[hidden] { display: none; }
.play-inspect-empty { padding: 12px 14px; color: var(--fg-muted); font-family: var(--font-sans); font-size: 0.86rem; white-space: normal; }
.ins-line { display: flex; align-items: baseline; padding: 0 12px 0 8px; min-height: 19px; border-left: 3px solid transparent; transition: background-color 60ms linear; }
.ins-line[data-src-line] { cursor: pointer; }
.ins-ln { display: inline-block; width: 32px; flex-shrink: 0; color: var(--fg-muted); font-size: 11px; text-align: right; margin-right: 10px; user-select: none; opacity: 0.72; }
.ins-code { flex: 1; white-space: pre; }
.ins-fn-hdr { color: var(--tok-fn); font-weight: 600; }
.ins-off { color: var(--fg-muted); }
.ins-op { color: var(--tok-kw); }
.ins-reg { color: var(--tok-var); }
.ins-num { color: var(--tok-num); }
.ins-str { color: var(--tok-str); }
.ins-sym { color: var(--tok-type); }
.ins-cmt { color: var(--tok-cmt); font-style: italic; }
.ed-gb-band { position: absolute; left: 0; right: 0; height: 22px; pointer-events: none; border-left: 3px solid transparent; }
.gb-c0 { background: rgba(97, 175, 239, 0.11); }
.gb-c1 { background: rgba(152, 195, 121, 0.11); }
.gb-c2 { background: rgba(229, 192, 123, 0.11); }
.gb-c3 { background: rgba(198, 120, 221, 0.11); }
.gb-c4 { background: rgba(86, 182, 194, 0.11); }
.gb-c5 { background: rgba(224, 108, 117, 0.11); }
.gb-c6 { background: rgba(209, 154, 102, 0.11); }
.gb-c7 { background: rgba(140, 175, 255, 0.11); }
.gb-c0.gb-active { background: rgba(97, 175, 239, 0.28); border-left-color: #61afef; }
.gb-c1.gb-active { background: rgba(152, 195, 121, 0.28); border-left-color: #98c379; }
.gb-c2.gb-active { background: rgba(229, 192, 123, 0.28); border-left-color: #e5c07b; }
.gb-c3.gb-active { background: rgba(198, 120, 221, 0.28); border-left-color: #c678dd; }
.gb-c4.gb-active { background: rgba(86, 182, 194, 0.28); border-left-color: #56b6c2; }
.gb-c5.gb-active { background: rgba(224, 108, 117, 0.28); border-left-color: #e06c75; }
.gb-c6.gb-active { background: rgba(209, 154, 102, 0.28); border-left-color: #d19a66; }
.gb-c7.gb-active { background: rgba(140, 175, 255, 0.28); border-left-color: #8cafff; }
.ins-line.gb-active { filter: brightness(1.08); }
.play-local-loader { padding: 1rem; border-top: 1px solid var(--border); background: var(--bg-alt); font-size: 0.86rem; }
.play-local-loader p { margin: 0 0 0.6rem; }
.play-local-inputs { display: flex; flex-wrap: wrap; gap: 0.5rem; }
.content.site-page { max-width: 1800px; margin: 0 auto; padding: clamp(2.4rem, 5vh, 3.75rem) clamp(1.25rem, 3vw, 2.75rem) 4.5rem; }
.site-hero { padding-bottom: 2rem; border-bottom: 1px solid var(--border); margin-bottom: 2.5rem; }
.site-hero h1 { margin: 0 0 0.9rem; font-family: var(--font-display); font-size: clamp(2.35rem, 4.4vw, 3.6rem); font-weight: 400; letter-spacing: -0.044em; line-height: 1.02; color: var(--fg); text-wrap: balance; }
.site-lead { margin: 0; max-width: 68ch; font-size: 1.05rem; line-height: 1.62; color: var(--fg-muted); }
.site-section { margin-bottom: 3rem; }
.site-section:last-child { margin-bottom: 0; }
.site-section h2 { margin: 0 0 1rem; padding-bottom: 0.55rem; border-bottom: 1px solid var(--border); font-family: var(--font-display); font-size: clamp(1.5rem, 2.2vw, 1.95rem); font-weight: 400; letter-spacing: -0.032em; color: var(--fg); }
.site-section-head { display: flex; align-items: baseline; justify-content: space-between; gap: 1rem; flex-wrap: wrap; border-bottom: 1px solid var(--border); margin-bottom: 1rem; padding-bottom: 0.55rem; }
.site-section-head h2 { margin: 0; padding: 0; border: 0; }
.site-section-head .band-link { margin-top: 0; }
.site-note { margin: 0 0 1.15rem; font-size: 0.92rem; line-height: 1.6; color: var(--fg-muted); max-width: none; }
.cmp-filters { display: flex; flex-wrap: wrap; gap: 0.4rem; margin-top: 1.35rem; }
.cmp-table-wrap { overflow-x: auto; border: 1px solid var(--border-strong); border-radius: var(--radius); background: var(--bg-card); margin-bottom: 1rem; }
.cmp-table { width: 100%; border-collapse: collapse; margin: 0; font-size: 0.87rem; line-height: 1.5; }
.cmp-table th, .cmp-table td { padding: 0.72rem 0.9rem; border-bottom: 1px solid var(--border); border-right: 1px solid var(--border); text-align: left; vertical-align: top; }
.cmp-table th:last-child, .cmp-table td:last-child { border-right: 0; }
.cmp-table tbody tr:last-child th, .cmp-table tbody tr:last-child td { border-bottom: 0; }
.cmp-table thead th { background: var(--bg-alt); font-family: var(--font-mono); font-size: 0.74rem; font-weight: 600; text-transform: uppercase; letter-spacing: 0.06em; color: var(--fg-muted); white-space: nowrap; }
.cmp-table tbody th { font-weight: 600; color: var(--fg); white-space: nowrap; background: var(--bg-card); }
.cmp-table tfoot th, .cmp-table tfoot td { background: var(--bg-alt); border-top: 1px solid var(--border-strong); border-bottom: 0; font-weight: 600; }
.cmp-table.cmp-matrix { table-layout: fixed; min-width: 1020px; font-size: 0.84rem; line-height: 1.45; }
.cmp-table.cmp-matrix th, .cmp-table.cmp-matrix td { padding: 0.9rem 0.95rem; border-right: 0; overflow-wrap: break-word; }
.cmp-table.cmp-matrix th:first-child { width: 14.5%; border-right: 1px solid var(--border); }
.cmp-table.cmp-matrix thead th { padding: 0.82rem 0.95rem; font-size: 0.72rem; letter-spacing: 0.07em; white-space: normal; border-bottom: 1px solid var(--border-strong); color: var(--fg-muted); }
.cmp-table.cmp-matrix tbody th { font-weight: 560; font-size: 0.84rem; color: var(--fg-muted); white-space: normal; background: transparent; }
.cmp-table.cmp-matrix tbody tr:nth-child(even) { background: rgba(128, 128, 128, 0.032); }
.cmp-table.cmp-matrix tbody tr:hover { background: var(--bg-alt); }
.cmp-main { display: block; font-weight: 560; color: var(--fg); line-height: 1.35; }
.cmp-sub { display: block; margin-top: 0.22rem; font-size: 0.75rem; line-height: 1.42; color: var(--fg-dim); }
.cmp-table .cmp-dim { opacity: 0.28; transition: opacity 0.16s ease; }
.cmp-table .cmp-focus { background: var(--bg-alt); }
.site-card-grid { display: grid; grid-template-columns: repeat(2, minmax(0, 1fr)); gap: 1.1rem; }
.site-page-wide .site-card-grid { grid-template-columns: repeat(3, minmax(0, 1fr)); }
.site-card { padding: 1.35rem 1.45rem; border: 1px solid var(--border); border-radius: var(--radius); background: var(--bg-card); display: flex; flex-direction: column; gap: 0.55rem; }
.site-card-honest { border-color: var(--border-strong); background: var(--bg-alt); }
.site-card-kicker { font-family: var(--font-mono); font-size: 0.71rem; font-weight: 600; letter-spacing: 0.1em; text-transform: uppercase; color: var(--accent); }
.site-card h3 { margin: 0; font-family: var(--font-display); font-size: 1.28rem; font-weight: 400; letter-spacing: -0.025em; color: var(--fg); line-height: 1.2; }
.site-card p { margin: 0; font-size: 0.9rem; line-height: 1.58; color: var(--fg-muted); }
.site-cta-row { display: flex; flex-wrap: wrap; gap: 0.85rem 2rem; margin-top: 1.35rem; }
.site-cta-row .band-link { margin-top: 0; }
.inst-cmd-card { border: 1px solid var(--border-strong); border-radius: var(--radius); background: var(--ed-bg); overflow: hidden; margin-bottom: 0.85rem; }
.inst-cmd-compact { margin: 0.25rem 0 0.35rem; }
.inst-cmd-head { display: flex; align-items: center; justify-content: space-between; gap: 0.75rem; padding: 0.48rem 0.85rem; border-bottom: 1px solid var(--border); background: var(--bg-alt); }
.inst-cmd-label { font-family: var(--font-mono); font-size: 0.73rem; color: var(--fg-muted); }
.inst-cmd-pre { margin: 0; padding: 0.85rem 1rem; border: 0; background: transparent; overflow-x: auto; font-family: var(--font-mono); font-size: 0.86rem; line-height: 1.5; color: var(--fg); }
.inst-cmd-pre code { background: transparent; padding: 0; border: 0; font-size: inherit; color: inherit; }
.inst-sub-cmds { display: grid; grid-template-columns: repeat(auto-fit, minmax(260px, 1fr)); gap: 0.85rem; }
.inst-quick-title { display: inline-flex; align-items: center; gap: 0.7rem; flex-wrap: wrap; }
.inst-host-badge { margin-left: 0.5rem; vertical-align: middle; }
.cmp-table tbody tr.inst-row-match, .cmp-table tbody tr.inst-row-match th { background: var(--bg-alt); }
.bench-env-strip { display: flex; flex-wrap: wrap; gap: 0.45rem 1.4rem; margin-top: 1.25rem; padding: 0.72rem 1rem; border: 1px solid var(--border); border-radius: var(--radius); background: var(--bg-card); font-family: var(--font-mono); font-size: 0.76rem; color: var(--fg-muted); }
.bench-env-strip strong { color: var(--fg); }
.bench-pillars { max-width: none; padding: 1.5rem 0 2.5rem; margin-bottom: 2.5rem; }
.bench-table { font-size: 0.82rem; line-height: 1.38; }
.bench-table th, .bench-table td { padding: 0.44rem 0.74rem; }
.bench-table thead th { padding: 0.5rem 0.74rem; }
.bench-table tfoot th, .bench-table tfoot td { padding: 0.5rem 0.74rem; }
.bench-table td { white-space: nowrap; font-variant-numeric: tabular-nums; }
.bench-table tfoot td[colspan] { white-space: normal; }
.bench-ratio { display: inline-block; min-width: 3.4rem; font-family: var(--font-mono); font-size: 0.8rem; font-weight: 600; }
.bench-ratio-inline { font-family: var(--font-mono); font-size: 0.79rem; font-weight: 600; }
.bench-ratio.win, .bench-ratio-inline.win { color: var(--req); }
.bench-ratio.tie, .bench-ratio-inline.tie { color: var(--accent); }
.bench-ratio.slow, .bench-ratio-inline.slow { color: var(--danger); }
.bench-bar { display: inline-block; vertical-align: middle; width: 120px; height: 7px; border-radius: 99px; background: var(--bg-alt); border: 1px solid var(--border); overflow: hidden; margin-left: 0.45rem; }
.bench-bar-fill { display: block; height: 100%; border-radius: 99px; }
.bench-bar-fill.win { background: var(--req); }
.bench-bar-fill.tie { background: var(--accent); }
.bench-bar-fill.slow { background: var(--danger); }
.status-pill { display: inline-block; font-family: var(--font-mono); font-size: 0.72rem; padding: 0.12rem 0.5rem; border-radius: 3px; border: 1px solid var(--border); background: var(--bg-alt); color: var(--fg-muted); }
.status-pill.ok { border-color: rgba(21, 128, 61, 0.35); background: rgba(21, 128, 61, 0.12); color: var(--req); }
.status-pill.active { border-color: rgba(234, 179, 103, 0.45); background: var(--accent-soft); color: var(--accent); }
.rm-timeline { position: relative; display: flex; flex-direction: column; margin: 1.5rem 0 1.4rem; padding: 0; list-style: none; }
.rm-step { position: relative; display: grid; grid-template-columns: 32px minmax(0, 1fr); gap: 1.1rem; padding-bottom: 1.5rem; }
.rm-step:last-child { padding-bottom: 0; }
.rm-rail { position: relative; display: flex; flex-direction: column; align-items: center; }
.rm-rail::after { content: ""; position: absolute; top: 24px; bottom: -14px; left: 50%; width: 2px; transform: translateX(-50%); background: var(--border-strong); }
.rm-step:last-child .rm-rail::after { display: none; }
.rm-step.is-done .rm-rail::after { background: var(--req); opacity: 0.5; }
.rm-step.is-active .rm-rail::after { background: linear-gradient(180deg, var(--accent), var(--border-strong)); }
.rm-node { position: relative; z-index: 2; width: 13px; height: 13px; margin-top: 0.95rem; transform: rotate(45deg); border-radius: 2px; border: 2px solid var(--border-strong); background: var(--bg); flex-shrink: 0; }
.rm-step.is-done .rm-node { border-color: var(--req); background: var(--req); box-shadow: 0 0 0 4px rgba(74, 222, 128, 0.14); }
.rm-step.is-active .rm-node { border-color: var(--accent); background: var(--accent); box-shadow: 0 0 0 5px var(--accent-soft); }
.rm-card { padding: 1.15rem 1.35rem; border: 1px solid var(--border); border-radius: var(--radius); background: var(--bg-card); }
.rm-step.is-done .rm-card { border-color: rgba(74, 222, 128, 0.24); }
.rm-step.is-active .rm-card { border-color: rgba(234, 179, 103, 0.42); }
.rm-head { display: flex; flex-wrap: wrap; align-items: center; gap: 0.5rem 0.75rem; margin-bottom: 0.45rem; }
.rm-stage { font-family: var(--font-mono); font-size: 0.72rem; font-weight: 600; letter-spacing: 0.08em; text-transform: uppercase; color: var(--fg-muted); }
.rm-card h3 { margin: 0 0 0.45rem; font-family: var(--font-display); font-size: 1.28rem; font-weight: 400; letter-spacing: -0.025em; color: var(--fg); line-height: 1.2; }
.rm-card p { margin: 0; font-size: 0.91rem; line-height: 1.58; color: var(--fg-muted); }
.rm-chips { display: flex; flex-wrap: wrap; gap: 0.4rem; list-style: none; margin: 0.8rem 0 0; padding: 0; }
.rm-chips li { font-family: var(--font-mono); font-size: 0.72rem; padding: 0.16rem 0.52rem; border: 1px solid var(--border); border-radius: 3px; background: var(--bg-alt); color: var(--fg-muted); }
.rm-license-bar { display: flex; flex-wrap: wrap; align-items: center; justify-content: space-between; gap: 0.5rem 1.25rem; padding: 0.85rem 1.15rem; border: 1px solid var(--border); border-radius: var(--radius); background: var(--bg-alt); font-size: 0.86rem; color: var(--fg-muted); }
.rm-license-bar strong { color: var(--fg); }
.site-footer { border-top: 1px solid var(--border); background: var(--bg-alt); margin-top: 3rem; }
.footer-inner { max-width: 1560px; margin: 0 auto; padding: 2.5rem clamp(1.25rem, 3.5vw, 3.5rem); display: flex; align-items: flex-start; justify-content: space-between; gap: 2.5rem; flex-wrap: wrap; }
.footer-brand { max-width: 34ch; }
.footer-logo { font-family: var(--font-display); font-size: 1.32rem; font-weight: 400; letter-spacing: -0.03em; color: var(--fg); text-decoration: none; }
.footer-logo:hover { color: var(--accent); text-decoration: none; }
.footer-copy { margin: 0.45rem 0 0; font-size: 0.84rem; line-height: 1.55; color: var(--fg-muted); }
.footer-links { display: flex; flex-wrap: wrap; gap: 1.75rem 3.25rem; }
.footer-col { display: flex; flex-direction: column; gap: 0.42rem; min-width: 112px; }
.footer-col-title { font-family: var(--font-mono); font-size: 0.7rem; font-weight: 600; letter-spacing: 0.12em; text-transform: uppercase; color: var(--fg-dim); margin-bottom: 0.2rem; }
.footer-col a { font-size: 0.86rem; color: var(--fg-muted); text-decoration: none; transition: color 0.14s ease; }
.footer-col a:hover { color: var(--accent); text-decoration: none; }
@media (max-width: 1120px) {
  .book-list, .guide-list, .mod-list { grid-template-columns: 1fr; gap: 1.25rem; }
  .band-rail { position: static; }
  .home-pillars { grid-template-columns: repeat(2, minmax(0, 1fr)); row-gap: 2rem; }
  .pillar { padding: 0.35rem 1.25rem; }
  .pillar:nth-child(odd) { padding-left: 0; }
  .pillar:nth-child(odd)::before { display: none; }
  .mast-nav { gap: 1.15rem; font-size: 0.86rem; }
  .site-page-wide .site-card-grid { grid-template-columns: repeat(2, minmax(0, 1fr)); }
}
@media (max-width: 960px) {
  .pipe-rail { grid-template-columns: 1fr; gap: 0.35rem; padding: 0.85rem; }
  .pipe-spine { display: none; }
  .pipe-node { flex-direction: row; justify-content: flex-start; gap: 0.7rem; text-align: left; padding: 0.5rem 0.7rem; }
  .pipe-num, .pipe-dot { margin-bottom: 0; }
  .pipe-sub { margin-top: 0; margin-left: auto; }
  .pipe-detail { grid-template-columns: 1fr; height: auto; }
  .pipe-spec { border-right: 0; border-bottom: 1px solid var(--border); overflow-y: visible; }
  .pipe-view { max-height: 360px; }
  .site-card-grid, .site-page-wide .site-card-grid { grid-template-columns: 1fr; }
}
@media (max-width: 900px) {
  :root { --mast-h: 62px; }
  .mast-inner { grid-template-columns: auto 1fr auto; gap: 0.75rem; }
  .mast-name { font-size: 1.28rem; }
  .mast-nav { gap: 1rem; font-size: 0.86rem; }
  .cmd-trigger span { display: none; }
  .layout { grid-template-columns: 1fr; }
  .sidebar { position: static; height: auto; border-right: none; border-bottom: 1px solid var(--border); }
  .content { padding: 1.5rem 1.2rem 3rem; }
  .content.landing { padding: 0 0 3rem; }
  .chapter-ledger { grid-template-columns: 1fr; }
  .home-pillars { grid-template-columns: 1fr; }
  .pillar { padding: 0.5rem 0; }
  .pillar + .pillar::before { display: none; }
  .play-workspace { grid-template-columns: 1fr; }
  .chapter-pager { grid-template-columns: 1fr; }
  .search-keys { display: none; }
}
)";
}

const fn search_js() str<'static> {
    return M"((function () {
  var root = document.body.getAttribute('data-root') || '';
  var index = null;
  var loading = false;
  var pending = [];

  function flush(data) {
    index = Array.isArray(data) ? data : [];
    var q = pending;
    pending = [];
    for (var i = 0; i < q.length; i++) q[i](index);
  }

  function loadIndex(cb) {
    if (index !== null) { cb(index); return; }
    if (Array.isArray(window.__SC_SEARCH_INDEX__)) {
      index = window.__SC_SEARCH_INDEX__;
      cb(index);
      return;
    }
    pending.push(cb);
    if (loading) return;
    loading = true;
    var s = document.createElement('script');
    s.src = root + 'search-index.js';
    s.onload = function () {
      if (Array.isArray(window.__SC_SEARCH_INDEX__)) {
        flush(window.__SC_SEARCH_INDEX__);
      } else {
        flush([]);
      }
    };
    s.onerror = function () {
      fetch(root + 'search-index.json').then(function (r) { return r.json(); }).then(function (data) {
        flush(data);
      }).catch(function () { flush([]); });
    };
    (document.head || document.body).appendChild(s);
  }

  function score(entry, q) {
    var n = (entry.short || '').toLowerCase();
    var f = (entry.name || '').toLowerCase();
    var s = (entry.summary || '').toLowerCase();
    if (n === q || f === q) return 1000;
    if (n.indexOf(q) === 0) return 800 - n.length;
    if (f.indexOf(q) === 0) return 700 - f.length;
    var ni = n.indexOf(q);
    if (ni >= 0) return 500 - ni;
    var fi = f.indexOf(q);
    if (fi >= 0) return 400 - fi;
    var qi = 0;
    for (var i = 0; i < f.length && qi < q.length; i++) {
      if (f[i] === q[qi]) qi++;
    }
    if (qi === q.length) return 250 - f.length;
    if (s.indexOf(q) >= 0) return 100;
    return 0;
  }

  function kindOrder(k) {
    if (k === 'guide') return 0;
    if (k === 'module') return 1;
    if (k === 'interface') return 2;
    if (k === 'struct' || k === 'enum' || k === 'union' || k === 'type') return 3;
    if (k === 'fn') return 4;
    if (k === 'const' || k === 'static') return 5;
    if (k === 'method') return 6;
    return 7;
  }

  function pathDepth(name) {
    if (!name) return 99;
    var n = 0;
    var idx = -1;
    while ((idx = name.indexOf('::', idx + 2)) >= 0) n++;
    return n;
  }

  function isStdEntry(e) {
    var nm = e.name || '';
    return nm === 'std' || nm.indexOf('std::') === 0;
  }

  function browseCmp(a, b) {
    var ka = kindOrder(a.e.kind);
    var kb = kindOrder(b.e.kind);
    if (ka !== kb) return ka - kb;
    if (a.e.kind === 'guide') return a.i - b.i;
    var sa = isStdEntry(a.e) ? 0 : 1;
    var sb = isStdEntry(b.e) ? 0 : 1;
    if (sa !== sb) return sa - sb;
    var da = pathDepth(a.e.name);
    var db = pathDepth(b.e.name);
    if (da !== db) return da - db;
    var na = (a.e.name || '').toLowerCase();
    var nb = (b.e.name || '').toLowerCase();
    if (na < nb) return -1;
    if (na > nb) return 1;
    return a.i - b.i;
  }

  function queryIndex(data, q, kind, limit) {
    var hits = [];
    for (var i = 0; i < data.length; i++) {
      var e = data[i];
      if (kind && e.kind !== kind) continue;
      if (!q) {
        hits.push({ sc: 1, i: i, e: e });
      } else {
        var sc = score(e, q);
        if (sc > 0) hits.push({ sc: sc, i: i, e: e });
      }
    }
    if (!q) {
      hits.sort(browseCmp);
    } else {
      hits.sort(function (a, b) { return b.sc - a.sc || (a.e.name < b.e.name ? -1 : 1); });
    }
    var out = [];
    for (var k = 0; k < hits.length && k < limit; k++) out.push(hits[k].e);
    return out;
  }

  function kindShort(kind) {
    if (kind === 'interface') return 'iface';
    if (kind === 'method') return 'meth';
    if (kind === 'module') return 'mod';
    return kind || 'item';
  }

  function appendHighlighted(el, text, q) {
    if (!q) {
      el.textContent = text;
      return;
    }
    var low = text.toLowerCase();
    var idx = low.indexOf(q);
    if (idx < 0) {
      el.textContent = text;
      return;
    }
    if (idx > 0) el.appendChild(document.createTextNode(text.slice(0, idx)));
    var mk = document.createElement('mark');
    mk.textContent = text.slice(idx, idx + q.length);
    el.appendChild(mk);
    if (idx + q.length < text.length) el.appendChild(document.createTextNode(text.slice(idx + q.length)));
  }

  function makeHitLink(e, q) {
    var a = document.createElement('a');
    a.className = 'search-hit';
    a.href = root + e.url;
    var top = document.createElement('div');
    top.className = 'hit-row';
    var badge = document.createElement('span');
    badge.className = 'hit-kind hit-kind-' + (e.kind || 'item');
    badge.textContent = kindShort(e.kind);
    top.appendChild(badge);
    var nameEl = document.createElement('span');
    nameEl.className = 'hit-name';
    appendHighlighted(nameEl, e.name || '', q || '');
    top.appendChild(nameEl);
    var go = document.createElement('span');
    go.className = 'hit-go';
    go.setAttribute('aria-hidden', 'true');
    go.textContent = '\u21b5';
    top.appendChild(go);
    a.appendChild(top);
    if (e.sig) {
      var sig = document.createElement('div');
      sig.className = 'hit-sig';
      sig.textContent = e.sig;
      a.appendChild(sig);
    }
    if (e.summary) {
      var meta = document.createElement('div');
      meta.className = 'search-hit-meta';
      meta.textContent = e.summary;
      a.appendChild(meta);
    }
    return a;
  }

  var activePageInput = null;
  var activeDrawer = null;
  var activeDrawerBackdrop = null;
  var activeLspObserver = null;
  var prewarmTriggered = false;
  var cachedHostKey = null;
  var hostKeyResolved = false;

  function initChromeAndSearch() {
  // Theme toggle.
  var themeBtn = document.getElementById('theme-toggle');
  if (themeBtn) {
    themeBtn.addEventListener('click', function () {
      var cur = document.documentElement.getAttribute('data-theme');
      if (!cur) {
        cur = window.matchMedia && window.matchMedia('(prefers-color-scheme: dark)').matches ? 'dark' : 'light';
      }
      var next = cur === 'dark' ? 'light' : 'dark';
      document.documentElement.setAttribute('data-theme', next);
      try { localStorage.setItem('sc_theme', next); } catch (_) {}
    });
  }

  var cmdOpenBtn = document.getElementById('cmd-open');
  if (cmdOpenBtn) cmdOpenBtn.addEventListener('click', openCmd);

  // Sidebar quick filter.
  var input = document.getElementById('doc-search');
  var panel = document.getElementById('search-results');
  if (input && panel) {
    input.addEventListener('input', function () {
      var q = input.value.trim().toLowerCase();
      if (!q) { panel.hidden = true; panel.textContent = ''; return; }
      loadIndex(function (data) {
        var items = queryIndex(data, q, '', 25);
        panel.textContent = '';
        if (items.length === 0) { panel.hidden = true; return; }
        for (var i = 0; i < items.length; i++) panel.appendChild(makeHitLink(items[i], q));
        panel.hidden = false;
      });
    });
  }

  // Dedicated search.html controller.
  var pageInput = document.getElementById('page-search-input');
  activePageInput = pageInput;
  var pageClear = document.getElementById('page-search-clear');
  var pageResults = document.getElementById('page-search-results');
  var pageMeta = document.getElementById('page-search-meta');
  var kindBox = document.getElementById('page-search-kinds');
  if (pageInput && pageResults) {
    var activeKind = '';
    var pageSel = -1;
    function updatePageSelection() {
      var links = pageResults.querySelectorAll('.search-hit');
      for (var i = 0; i < links.length; i++) {
        var on = i === pageSel;
        links[i].classList.toggle('selected', on);
        if (on && links[i].scrollIntoView) links[i].scrollIntoView({ block: 'nearest' });
      }
    }
    function renderPageSearch() {
      var raw = pageInput.value;
      var q = raw.trim().toLowerCase();
      if (pageClear) pageClear.hidden = raw.length === 0;
      loadIndex(function (data) {
        var counts = { '': 0 };
        for (var ci = 0; ci < data.length; ci++) {
          var ce = data[ci];
          if (!q || score(ce, q) > 0) {
            counts['']++;
            counts[ce.kind] = (counts[ce.kind] || 0) + 1;
          }
        }
        if (kindBox) {
          var kbtns = kindBox.querySelectorAll('.kind-pill');
          for (var kb = 0; kb < kbtns.length; kb++) {
            var kk = kbtns[kb].getAttribute('data-kind') || '';
            var kc = kbtns[kb].querySelector('.kind-count');
            if (kc) kc.textContent = String(counts[kk] || 0);
          }
        }
        pageResults.textContent = '';
        if (!q && !activeKind && data.length > 0) {
          var groups = [
            { title: 'The Book & Guides', kinds: ['guide'], jumpKind: 'guide', limit: 8 },
            { title: 'Modules', kinds: ['module'], jumpKind: 'module', limit: 10 },
            { title: 'Types & Interfaces', kinds: ['struct', 'enum', 'interface', 'type'], jumpKind: 'struct', limit: 10 },
            { title: 'Functions', kinds: ['fn'], jumpKind: 'fn', limit: 10 }
          ];
          var shownCount = 0;
          for (var gi = 0; gi < groups.length; gi++) {
            var grp = groups[gi];
            var ghits = [];
            for (var di = 0; di < data.length; di++) {
              if (grp.kinds.indexOf(data[di].kind) >= 0) ghits.push({ sc: 1, i: di, e: data[di] });
            }
            if (ghits.length === 0) continue;
            ghits.sort(browseCmp);
            var ghead = document.createElement('div');
            ghead.className = 'search-group-head';
            var gtitle = document.createElement('span');
            gtitle.className = 'search-group-title';
            gtitle.textContent = grp.title;
            ghead.appendChild(gtitle);
            if (ghits.length > grp.limit) {
              var gmore = document.createElement('button');
              gmore.type = 'button';
              gmore.className = 'search-group-more';
              gmore.textContent = 'View all ' + ghits.length + ' \u2192';
              (function (targetKind) {
                gmore.addEventListener('click', function () {
                  activeKind = targetKind;
                  if (kindBox) {
                    var btns = kindBox.querySelectorAll('.kind-pill');
                    for (var bi = 0; bi < btns.length; bi++) {
                      btns[bi].classList.toggle('active', (btns[bi].getAttribute('data-kind') || '') === targetKind);
                    }
                  }
                  renderPageSearch();
                });
              })(grp.jumpKind);
              ghead.appendChild(gmore);
            }
            pageResults.appendChild(ghead);
            for (var ri = 0; ri < ghits.length && ri < grp.limit; ri++) {
              pageResults.appendChild(makeHitLink(ghits[ri].e, ''));
              shownCount++;
            }
          }
          pageSel = shownCount > 0 ? 0 : -1;
          if (shownCount === 0) {
            var empty0 = document.createElement('div');
            empty0.className = 'search-empty';
            empty0.textContent = 'No indexed symbols found.';
            pageResults.appendChild(empty0);
          } else {
            updatePageSelection();
          }
          if (pageMeta) {
            pageMeta.textContent = 'Browsing ' + data.length + ' indexed entries';
          }
          return;
        }
        var items = queryIndex(data, q, activeKind, 100);
        pageSel = items.length > 0 ? 0 : -1;
        if (items.length === 0) {
          var empty = document.createElement('div');
          empty.className = 'search-empty';
          empty.textContent = q ? 'No matches for "' + raw.trim() + '". Try a shorter prefix or another kind filter.' : 'No indexed symbols found.';
          pageResults.appendChild(empty);
        } else {
          for (var i = 0; i < items.length; i++) pageResults.appendChild(makeHitLink(items[i], q));
          updatePageSelection();
        }
        if (pageMeta) {
          var total = counts[activeKind] || 0;
          var shown = items.length < total ? items.length + ' of ' + total : String(total);
          pageMeta.textContent = shown + (total === 1 ? ' match' : ' matches') + (q ? ' for "' + raw.trim() + '"' : '');
        }
      });
    }
    pageInput.addEventListener('input', renderPageSearch);
    pageInput.addEventListener('keydown', function (ev) {
      var links = pageResults.querySelectorAll('.search-hit');
      if (ev.key === 'Escape') {
        if (pageInput.value) {
          ev.preventDefault();
          pageInput.value = '';
          renderPageSearch();
        }
      } else if (ev.key === 'ArrowDown' && links.length > 0) {
        ev.preventDefault();
        pageSel = (pageSel + 1) % links.length;
        updatePageSelection();
      } else if (ev.key === 'ArrowUp' && links.length > 0) {
        ev.preventDefault();
        pageSel = (pageSel - 1 + links.length) % links.length;
        updatePageSelection();
      } else if (ev.key === 'Enter' && links.length > 0 && pageSel >= 0) {
        ev.preventDefault();
        navigateTo(links[pageSel].href);
      }
    });
    if (pageClear) {
      pageClear.addEventListener('click', function () {
        pageInput.value = '';
        pageInput.focus();
        renderPageSearch();
      });
    }
    if (kindBox) {
      var pills = kindBox.querySelectorAll('.kind-pill');
      for (var p = 0; p < pills.length; p++) {
        pills[p].addEventListener('click', function () {
          activeKind = this.getAttribute('data-kind') || '';
          for (var j = 0; j < pills.length; j++) pills[j].classList.toggle('active', pills[j] === this);
          renderPageSearch();
        });
      }
    }
    var params = new URLSearchParams(window.location.search || '');
    if (params.get('q')) pageInput.value = params.get('q');
    renderPageSearch();
  }

  // Expand all / Collapse all tree buttons.
  var treeBtns = document.querySelectorAll('.tree-act-btn[data-tree-toggle]');
  for (var tb = 0; tb < treeBtns.length; tb++) {
    treeBtns[tb].addEventListener('click', function () {
      var sel = this.getAttribute('data-tree-target');
      var open = this.getAttribute('data-tree-toggle') === 'open';
      var scope = sel ? document.querySelector(sel) : document;
      if (!scope) return;
      var tdirs = scope.querySelectorAll('details');
      for (var d = 0; d < tdirs.length; d++) tdirs[d].open = open;
    });
  }
  }

  // Global Quick Search (/).
  var cmdBackdrop = document.createElement('div');
  cmdBackdrop.className = 'cmd-backdrop';
  cmdBackdrop.hidden = true;
  cmdBackdrop.innerHTML = '<div class="cmd-modal" role="dialog" aria-modal="true" aria-label="Search documentation"><div class="cmd-input-row"><svg viewBox="0 0 16 16" width="15" height="15" fill="none" stroke="currentColor" stroke-width="1.6" aria-hidden="true"><circle cx="7" cy="7" r="4.5"/><path d="M10.5 10.5L14 14" stroke-linecap="round"/></svg><input id="cmd-input" type="search" placeholder="Jump to guide, module, or symbol..." autocomplete="off"><kbd>Esc</kbd></div><div id="cmd-list" class="cmd-list"></div><div class="cmd-foot"><span><kbd>&uarr;</kbd><kbd>&darr;</kbd> navigate &middot; <kbd>&crarr;</kbd> open</span><span>Super-C Index</span></div></div>';
  document.body.appendChild(cmdBackdrop);
  var cmdInput = document.getElementById('cmd-input');
  var cmdList = document.getElementById('cmd-list');
  var cmdSel = 0;

  function updateCmdSelection() {
    var links = cmdList.querySelectorAll('.search-hit');
    for (var i = 0; i < links.length; i++) {
      var on = i === cmdSel;
      links[i].classList.toggle('selected', on);
      if (on && links[i].scrollIntoView) links[i].scrollIntoView({ block: 'nearest' });
    }
  }

  function renderCmd() {
    var q = cmdInput.value.trim().toLowerCase();
    loadIndex(function (data) {
      var items = queryIndex(data, q, '', 20);
      cmdList.textContent = '';
      cmdSel = 0;
      if (items.length === 0) {
        var emp = document.createElement('div');
        emp.className = 'cmd-empty';
        emp.textContent = 'No matching symbols or guides.';
        cmdList.appendChild(emp);
        return;
      }
      for (var i = 0; i < items.length; i++) cmdList.appendChild(makeHitLink(items[i], q));
      updateCmdSelection();
    });
  }

  function openCmd() {
    cmdBackdrop.hidden = false;
    cmdInput.value = '';
    cmdInput.focus();
    renderCmd();
  }

  function closeCmd() {
    cmdBackdrop.hidden = true;
  }

  cmdBackdrop.addEventListener('click', function (ev) {
    if (ev.target === cmdBackdrop) closeCmd();
  });
  cmdInput.addEventListener('input', renderCmd);
  cmdInput.addEventListener('keydown', function (ev) {
    var links = cmdList.querySelectorAll('.search-hit');
    if (ev.key === 'Escape') {
      closeCmd();
    } else if (ev.key === 'ArrowDown' && links.length > 0) {
      ev.preventDefault();
      cmdSel = (cmdSel + 1) % links.length;
      updateCmdSelection();
    } else if (ev.key === 'ArrowUp' && links.length > 0) {
      ev.preventDefault();
      cmdSel = (cmdSel - 1 + links.length) % links.length;
      updateCmdSelection();
    } else if (ev.key === 'Enter' && links.length > 0) {
      ev.preventDefault();
      closeCmd();
      navigateTo(links[cmdSel].href);
    }
  });

  document.addEventListener('keydown', function (ev) {
    var active = document.activeElement;
    var tag = active ? active.tagName : '';
    var typing = tag === 'INPUT' || tag === 'TEXTAREA' || tag === 'SELECT' || !!(active && active.isContentEditable);
    if (ev.key === '/' && !typing && cmdBackdrop.hidden && !ev.metaKey && !ev.ctrlKey && !ev.altKey) {
      ev.preventDefault();
      if (activePageInput) {
        activePageInput.focus();
        activePageInput.select();
      } else {
        openCmd();
      }
      return;
    }
    if (ev.key === 'Escape') {
      if (!cmdBackdrop.hidden) {
        closeCmd();
        return;
      }
      if (activeDrawer && activeDrawer.classList.contains('open')) {
        activeDrawer.classList.remove('open');
        if (activeDrawerBackdrop) activeDrawerBackdrop.hidden = true;
        return;
      }
    }
    if (!typing && cmdBackdrop.hidden && !ev.defaultPrevented && !ev.metaKey && !ev.ctrlKey && !ev.altKey && !ev.shiftKey) {
      if (ev.key === 'ArrowLeft') {
        var prevLink = document.querySelector('a.pager-prev[href]');
        if (prevLink) {
          ev.preventDefault();
          navigateTo(prevLink.href);
        }
      } else if (ev.key === 'ArrowRight') {
        var nextLink = document.querySelector('a.pager-next[href]');
        if (nextLink) {
          ev.preventDefault();
          navigateTo(nextLink.href);
        }
      }
    }
  });

  // Shared WebAssembly runner for inline snippet execution, LSP semantic coloring, and pre-warming.
  var isPlayPage = !!document.querySelector('.play-shell');
  var snippetManifestPromise = null;
  var snippetPort = null;
  var snippetReady = false;
  var snippetReadyPromise = null;
  var snippetReadyResolve = null;
  var snippetReadyReject = null;
  var snippetNextId = 1;
  var snippetPending = {};
  var snippetLspPending = {};
  var snippetLspVer = 1;
  var snippetLspQueue = [];
  var snippetLspBusy = false;
  var snippetExecActive = 0;
  var snippetStatusCbs = [];

  var SEM_CLASSES = [
    'tok-ns', 'tok-type', 'tok-enum', 'tok-enum-mem', 'tok-iface', 'tok-tparam',
    'tok-param', 'tok-var', 'tok-prop', 'tok-fn', 'tok-method', 'tok-kw'
  ];
  var KW_SET = {
    'fn': 1, 'pub': 1, 'let': 1, 'mut': 1, 'const': 1, 'static': 1, 'return': 1,
    'if': 1, 'else': 1, 'while': 1, 'for': 1, 'in': 1, 'do': 1, 'loop': 1, 'break': 1,
    'continue': 1, 'switch': 1, 'case': 1, 'struct': 1, 'enum': 1, 'union': 1, 'interface': 1,
    'extend': 1, 'type': 1, 'import': 1, 'as': 1, 'extern': 1, 'unsafe': 1, 'move': 1,
    'dyn': 1, 'where': 1, 'defer': 1, 'requires': 1, 'ensures': 1, 'decreases': 1,
    'invariant': 1, 'panics': 1, 'spec': 1, 'lemma': 1, 'forall': 1, 'exists': 1,
    'old': 1, 'ghost': 1, 'assert': 1, 'self': 1, 'Self': 1, 'launch': 1, 'select': 1,
    'sizeof': 1, 'alignof': 1, 'static_assert': 1, 'inline': 1, 'parallel': 1, 'asm': 1,
    'by': 1, 'is': 1, 'sealed': 1
  };
  var CONST_SET = { 'true': 1, 'false': 1, 'null': 1 };
  var TYPE_SET = {
    'bool': 1, 'char': 1, 'i8': 1, 'i16': 1, 'i32': 1, 'i64': 1, 'isize': 1,
    'u8': 1, 'u16': 1, 'u32': 1, 'u64': 1, 'usize': 1, 'f32': 1, 'f64': 1,
    'c32': 1, 'c64': 1, 'va_list': 1, 'void': 1, 'never': 1, 'str': 1,
    'int': 1, 'nat': 1, 'f32x4': 1, 'f64x2': 1, 'i32x4': 1, 'u8x16': 1
  };
  var TOP_DECL_SET = {
    'pub': 1, 'struct': 1, 'enum': 1, 'union': 1, 'interface': 1, 'extend': 1,
    'type': 1, 'static': 1, 'extern': 1, 'spec': 1, 'lemma': 1, 'sealed': 1
  };

  var COPY_ICON_SVG = '<svg viewBox="0 0 16 16" fill="none" stroke="currentColor" stroke-width="1.5" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><rect x="5.5" y="5.5" width="8" height="8" rx="1.5"/><path d="M10.5 5.5V3.5A1.5 1.5 0 0 0 9 2H3.5A1.5 1.5 0 0 0 2 3.5V9a1.5 1.5 0 0 0 1.5 1.5h2"/></svg>';
  var CHECK_ICON_SVG = '<svg viewBox="0 0 16 16" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M3 8.5l3.2 3.2L13 4.8"/></svg>';

  function fallbackCopyText(text) {
    try {
      var ta = document.createElement('textarea');
      ta.value = text;
      ta.setAttribute('readonly', '');
      ta.style.position = 'fixed';
      ta.style.top = '-9999px';
      ta.style.left = '-9999px';
      ta.style.opacity = '0';
      document.body.appendChild(ta);
      ta.focus();
      ta.select();
      ta.setSelectionRange(0, text.length);
      var ok = false;
      try { ok = !!document.execCommand('copy'); } catch (_) { ok = false; }
      document.body.removeChild(ta);
      return ok;
    } catch (_) {
      return false;
    }
  }

  function copyText(text) {
    var val = String(text == null ? '' : text);
    if (navigator.clipboard && typeof navigator.clipboard.writeText === 'function') {
      return navigator.clipboard.writeText(val).then(function () {
        return true;
      }).catch(function () {
        return fallbackCopyText(val);
      });
    }
    return Promise.resolve(fallbackCopyText(val));
  }

  function escHtml(s) {
    return String(s).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
  }

  function decodeSemTokens(data) {
    var byLine = {};
    if (!data || data.length < 5) return byLine;
    var line = 0;
    var start = 0;
    for (var i = 0; i + 4 < data.length; i += 5) {
      var dl = data[i];
      var ds = data[i + 1];
      var len = data[i + 2];
      var ttype = data[i + 3];
      line += dl;
      start = dl === 0 ? start + ds : ds;
      var cls = SEM_CLASSES[ttype] || '';
      if (cls && len > 0) {
        if (!byLine[line]) byLine[line] = [];
        byLine[line].push({ start: start, end: start + len, cls: cls });
      }
    }
    return byLine;
  }

  function isMtOpen(c) { return c === 40 || c === 91 || c === 123; }
  function isMtClose(c) { return c === 41 || c === 93 || c === 125; }
  function mtCloser(c) { return c === 40 ? 41 : c === 91 ? 93 : c === 123 ? 125 : 0; }

  function tryStartMatchertext(line, i) {
    var n = line.length;
    if (line.charCodeAt(i) !== 77) return null;
    if (i > 0 && /[A-Za-z0-9_]/.test(line.charAt(i - 1))) return null;
    var j = i + 1;
    var dn = 0;
    while (j < n && isMtOpen(line.charCodeAt(j))) { j += 1; dn += 1; }
    for (var k = dn - 1; k >= 0; k--) {
      if (j >= n || line.charCodeAt(j) !== mtCloser(line.charCodeAt(i + 1 + k))) return null;
      j += 1;
    }
    if (j + 1 >= n || line.charCodeAt(j) !== 34) return null;
    var outer = line.charCodeAt(j + 1);
    if (!isMtOpen(outer)) return null;
    return {
      openSeq: line.slice(i + 1, i + 1 + dn),
      closeSeq: line.slice(i + 1 + dn, i + 1 + 2 * dn),
      outer: outer,
      afterOpen: j + 2
    };
  }

  function pushMtDelims(spans, start, count, isOpen, brk) {
    for (var k = 0; k < count; k++) {
      if (isOpen) {
        spans.push({ start: start + k, end: start + k + 1, cls: 'tok-brk-' + (brk.depth % 3) });
        brk.depth += 1;
      } else {
        if (brk.depth > 0) brk.depth -= 1;
        spans.push({ start: start + k, end: start + k + 1, cls: 'tok-brk-' + (brk.depth % 3) });
      }
    }
  }

  function scanMtTemplate(line, i, segStart, mt, spans, brk) {
    var n = line.length;
    var top = mt[mt.length - 1];
    while (i < n) {
      var c = line.charCodeAt(i);
      if (isMtOpen(c)) {
        if (top.openSeq.length > 0 && line.slice(i, i + top.openSeq.length) === top.openSeq) {
          if (i > segStart) spans.push({ start: segStart, end: i, cls: 'tok-str' });
          pushMtDelims(spans, i, top.openSeq.length, true, brk);
          i += top.openSeq.length;
          top.inHole = true;
          top.holeDepth = 0;
          return i;
        }
        top.stack.push(c);
        i += 1;
      } else if (isMtClose(c)) {
        if (top.stack.length === 1) {
          if (c === mtCloser(top.stack[0])) {
            i += 1;
            if (i < n && line.charCodeAt(i) === 34) i += 1;
            spans.push({ start: segStart, end: i, cls: 'tok-str' });
            mt.pop();
            return i;
          }
          i += 1;
        } else {
          top.stack.pop();
          i += 1;
        }
      } else {
        i += 1;
      }
    }
    if (n > segStart) spans.push({ start: segStart, end: n, cls: 'tok-str' });
    return n;
  }

  function lexLineSpans(line, brkState) {
    var spans = [];
    var n = line.length;
    var i = 0;
    var prevWord = '';
    var brk = brkState || { depth: 0 };
    if (!brk.mt) brk.mt = [];
    var isImportLine = /^\s*(?:pub(?:\s*\x28[a-z]+\x29)?\s+)?import\s+/.test(line);
    while (i < n) {
      if (brk.mt.length > 0 && !brk.mt[brk.mt.length - 1].inHole) {
        i = scanMtTemplate(line, i, i, brk.mt, spans, brk);
        prevWord = '';
        continue;
      }
      var ch = line.charCodeAt(i);
      if (ch === 47 && i + 1 < n && line.charCodeAt(i + 1) === 47) {
        spans.push({ start: i, end: n, cls: 'tok-cmt' });
        break;
      }
      // Matchertext raw string and delimiter-chain interpolation: M"(...)", M{}"(...)", M[]"(...)"
      if (ch === 77) {
        var mtStart = tryStartMatchertext(line, i);
        if (mtStart) {
          brk.mt.push({
            openSeq: mtStart.openSeq,
            closeSeq: mtStart.closeSeq,
            stack: [mtStart.outer],
            inHole: false,
            holeDepth: 0
          });
          var segStart = i;
          if (mtStart.openSeq.length > 0) {
            var dn = mtStart.openSeq.length;
            spans.push({ start: i, end: i + 1, cls: 'tok-fn' });
            pushMtDelims(spans, i + 1, dn, true, brk);
            pushMtDelims(spans, i + 1 + dn, dn, false, brk);
            segStart = i + 1 + 2 * dn;
          }
          i = scanMtTemplate(line, mtStart.afterOpen, segStart, brk.mt, spans, brk);
          prevWord = '';
          continue;
        }
      }
      // Byte/raw string prefixes: b"...", b'...', r"..."
      if ((ch === 98 || ch === 114) && (i === 0 || !/[A-Za-z0-9_]/.test(line.charAt(i - 1))) && i + 1 < n) {
        var nextP = line.charCodeAt(i + 1);
        if (nextP === 34) {
          var js = i + 2;
          while (js < n) {
            var cs = line.charCodeAt(js);
            if (ch === 98 && cs === 92 && js + 1 < n) { js += 2; continue; }
            js += 1;
            if (cs === 34) break;
          }
          spans.push({ start: i, end: js, cls: 'tok-str' });
          i = js;
          prevWord = '';
          continue;
        }
        if (ch === 98 && nextP === 39) {
          var jb = i + 2;
          var okByte = false;
          if (jb < n && line.charCodeAt(jb) === 92) {
            jb += 2;
            while (jb < n && jb < i + 7 && line.charCodeAt(jb) !== 39) jb += 1;
            if (jb < n && line.charCodeAt(jb) === 39) { jb += 1; okByte = true; }
          } else if (jb + 1 < n && line.charCodeAt(jb) !== 39 && line.charCodeAt(jb + 1) === 39) {
            jb += 2;
            okByte = true;
          }
          if (okByte) {
            spans.push({ start: i, end: jb, cls: 'tok-str' });
            i = jb;
            prevWord = '';
            continue;
          }
        }
      }
      if (ch === 34) {
        var j = i + 1;
        while (j < n) {
          var c = line.charCodeAt(j);
          if (c === 92 && j + 1 < n) { j += 2; continue; }
          j += 1;
          if (c === 34) break;
        }
        spans.push({ start: i, end: j, cls: 'tok-str' });
        i = j;
        prevWord = '';
        continue;
      }
      if (ch === 39) {
        var jc = i + 1;
        var isChar = false;
        if (jc < n && line.charCodeAt(jc) === 92) {
          jc += 2;
          while (jc < n && jc < i + 6 && line.charCodeAt(jc) !== 39) jc += 1;
          if (jc < n && line.charCodeAt(jc) === 39) { jc += 1; isChar = true; }
        } else if (jc + 1 < n && line.charCodeAt(jc) !== 39 && line.charCodeAt(jc + 1) === 39) {
          jc += 2;
          isChar = true;
        }
        if (isChar) {
          spans.push({ start: i, end: jc, cls: 'tok-str' });
          i = jc;
          prevWord = '';
          continue;
        }
        // Lifetime token ('a, 'static): keep 'static as tok-kw and leave other lifetimes plain.
        var jl = i + 1;
        if (jl < n && /[A-Za-z_]/.test(line.charAt(jl))) {
          while (jl < n && /[A-Za-z0-9_]/.test(line.charAt(jl))) jl += 1;
          if (line.slice(i + 1, jl) === 'static') {
            spans.push({ start: i + 1, end: jl, cls: 'tok-kw' });
          }
          i = jl;
          prevWord = '';
          continue;
        }
        i += 1;
        prevWord = '';
        continue;
      }
      if (ch === 64) {
        var ja = i + 1;
        while (ja < n && /[A-Za-z0-9_.]/.test(line.charAt(ja))) ja += 1;
        if (ja > i + 1) {
          spans.push({ start: i, end: ja, cls: 'tok-attr' });
          i = ja;
          prevWord = '';
          continue;
        }
      }
      if (ch >= 48 && ch <= 57 && (i === 0 || !/[A-Za-z0-9_]/.test(line.charAt(i - 1)))) {
        var jn = i + 1;
        if (ch === 48 && jn < n && (line.charCodeAt(jn) === 120 || line.charCodeAt(jn) === 88)) {
          jn += 1;
          while (jn < n && /[0-9a-fA-F_]/.test(line.charAt(jn))) jn += 1;
        } else if (ch === 48 && jn < n && (line.charCodeAt(jn) === 98 || line.charCodeAt(jn) === 66)) {
          jn += 1;
          while (jn < n && /[01_]/.test(line.charAt(jn))) jn += 1;
        } else {
          while (jn < n && /[0-9_]/.test(line.charAt(jn))) jn += 1;
          if (jn + 1 < n && line.charCodeAt(jn) === 46 && line.charCodeAt(jn + 1) >= 48 && line.charCodeAt(jn + 1) <= 57) {
            jn += 1;
            while (jn < n && /[0-9_]/.test(line.charAt(jn))) jn += 1;
          }
          if (jn < n && (line.charCodeAt(jn) === 101 || line.charCodeAt(jn) === 69)) {
            var je = jn + 1;
            if (je < n && (line.charCodeAt(je) === 43 || line.charCodeAt(je) === 45)) je += 1;
            if (je < n && line.charCodeAt(je) >= 48 && line.charCodeAt(je) <= 57) {
              jn = je;
              while (jn < n && /[0-9_]/.test(line.charAt(jn))) jn += 1;
            }
          }
        }
        while (jn < n && /[a-zA-Z0-9]/.test(line.charAt(jn))) jn += 1;
        spans.push({ start: i, end: jn, cls: 'tok-num' });
        i = jn;
        prevWord = '';
        continue;
      }
      if ((ch >= 65 && ch <= 90) || (ch >= 97 && ch <= 122) || ch === 95) {
        var jw = i + 1;
        while (jw < n && /[A-Za-z0-9_]/.test(line.charAt(jw))) jw += 1;
        var word = line.slice(i, jw);
        var nextNonSpace = jw;
        while (nextNonSpace < n && line.charCodeAt(nextNonSpace) === 32) nextNonSpace += 1;
        var nextCode = nextNonSpace < n ? line.charCodeAt(nextNonSpace) : 0;
        var next2Code = nextNonSpace + 1 < n ? line.charCodeAt(nextNonSpace + 1) : 0;
        var cls = '';
        if (CONST_SET[word]) {
          cls = 'tok-num';
        } else if (KW_SET[word]) {
          cls = 'tok-kw';
        } else if (TYPE_SET[word]) {
          cls = 'tok-builtin-type';
        } else if (prevWord === 'fn' || prevWord === 'lemma' || nextCode === 40) {
          cls = 'tok-fn';
        } else if (prevWord === 'struct' || prevWord === 'enum' || prevWord === 'union' || prevWord === 'interface' || prevWord === 'type' || (word.charCodeAt(0) >= 65 && word.charCodeAt(0) <= 90)) {
          cls = 'tok-type';
        } else if ((nextCode === 58 && next2Code === 58) || isImportLine) {
          cls = 'tok-ns';
        } else if (word !== '_') {
          cls = 'tok-var';
        }
        if (cls) spans.push({ start: i, end: jw, cls: cls });
        prevWord = word;
        i = jw;
        continue;
      }
      if (ch === 40 || ch === 91 || ch === 123) {
        if (brk.mt.length > 0 && brk.mt[brk.mt.length - 1].inHole) {
          brk.mt[brk.mt.length - 1].holeDepth += 1;
        }
        spans.push({ start: i, end: i + 1, cls: 'tok-brk-' + (brk.depth % 3) });
        brk.depth += 1;
        prevWord = '';
        i += 1;
        continue;
      }
      if (ch === 41 || ch === 93 || ch === 125) {
        if (brk.mt.length > 0 && brk.mt[brk.mt.length - 1].inHole) {
          var mtTop = brk.mt[brk.mt.length - 1];
          if (mtTop.holeDepth > 0) {
            mtTop.holeDepth -= 1;
          } else if (mtTop.closeSeq.length > 0 && line.slice(i, i + mtTop.closeSeq.length) === mtTop.closeSeq) {
            pushMtDelims(spans, i, mtTop.closeSeq.length, false, brk);
            mtTop.inHole = false;
            var nextI = i + mtTop.closeSeq.length;
            i = scanMtTemplate(line, nextI, nextI, brk.mt, spans, brk);
            prevWord = '';
            continue;
          }
        }
        if (brk.depth > 0) brk.depth -= 1;
        spans.push({ start: i, end: i + 1, cls: 'tok-brk-' + (brk.depth % 3) });
        prevWord = '';
        i += 1;
        continue;
      }
      if (ch !== 32 && ch !== 9) prevWord = '';
      i += 1;
    }
    return spans;
  }

  function renderCodeLines(text, opts) {
    var o = opts || {};
    var semByLine = o.semByLine || null;
    var diagByLine = o.diagByLine || null;
    var lineSev = o.lineSev || null;
    var hintsByLine = o.hintsByLine || null;
    var lines = String(text || '').split('\n');
    var gHtml = [];
    var out = [];
    var brk = { depth: 0 };
    for (var li = 0; li < lines.length; li++) {
      var gs = lineSev ? lineSev[li] : 0;
      var gcls = gs === 1 ? ' gut-err' : gs === 2 ? ' gut-warn' : '';
      gHtml.push('<div class="gut-line' + gcls + '">' + (li + 1) + '</div>');
      var line = lines[li];
      var len = line.length;
      var hlList = hintsByLine ? hintsByLine[li] : null;
      if (hlList && hlList.length > 1) {
        hlList.sort(function (a, b) { return a.col - b.col; });
      }
      var hintIdx = 0;
      if (len === 0) {
        var emptyBuf = [];
        if (hlList) {
          for (; hintIdx < hlList.length; hintIdx++) {
            emptyBuf.push('<span class="inlay-slot" data-line="' + li + '" data-col="0"><span class="inlay-hint">' + escHtml(hlList[hintIdx].label) + '</span></span>');
          }
        }
        out.push('<div class="ed-line">' + (emptyBuf.length ? emptyBuf.join('') : '&#8203;') + '</div>');
        continue;
      }
      var tokCls = new Array(len);
      var diagSev = diagByLine ? new Array(len) : null;
      var lex = lexLineSpans(line, brk);
      for (var lx = 0; lx < lex.length; lx++) {
        for (var p = lex[lx].start; p < Math.min(lex[lx].end, len); p++) tokCls[p] = lex[lx].cls;
      }
      var sems = semByLine ? semByLine[li] : null;
      if (sems) {
        for (var sx = 0; sx < sems.length; sx++) {
          var ss = Math.max(0, sems[sx].start);
          var se = Math.min(sems[sx].end, len);
          for (var p2 = ss; p2 < se; p2++) {
            if (tokCls[p2] !== 'tok-cmt' && tokCls[p2] !== 'tok-str' && tokCls[p2] !== 'tok-builtin-type') {
              tokCls[p2] = sems[sx].cls;
            }
          }
        }
      }
      var dlist = diagByLine ? diagByLine[li] : null;
      if (dlist && diagSev) {
        for (var dx = 0; dx < dlist.length; dx++) {
          var ds = Math.max(0, Math.min(dlist[dx].start, len - 1));
          var de = Math.max(ds + 1, Math.min(dlist[dx].end, len));
          for (var p3 = ds; p3 < de; p3++) {
            if (!diagSev[p3] || dlist[dx].sev < diagSev[p3]) diagSev[p3] = dlist[dx].sev;
          }
        }
      }
      var lineBuf = [];
      var cur = 0;
      while (cur < len) {
        while (hlList && hintIdx < hlList.length && hlList[hintIdx].col <= cur) {
          var hCol = Math.max(0, Math.min(hlList[hintIdx].col, len));
          lineBuf.push('<span class="inlay-slot" data-line="' + li + '" data-col="' + hCol + '"><span class="inlay-hint">' + escHtml(hlList[hintIdx].label) + '</span></span>');
          hintIdx += 1;
        }
        var nextHintCol = (hlList && hintIdx < hlList.length) ? Math.min(hlList[hintIdx].col, len) : len;
        var tc = tokCls[cur] || '';
        var dv = diagSev ? (diagSev[cur] || 0) : 0;
        var end = cur + 1;
        while (end < nextHintCol && (tokCls[end] || '') === tc && (diagSev ? (diagSev[end] || 0) : 0) === dv) end += 1;
        var seg = escHtml(line.slice(cur, end));
        var clsParts = [];
        if (tc) clsParts.push(tc);
        if (dv === 1) clsParts.push('diag-err');
        else if (dv === 2) clsParts.push('diag-warn');
        else if (dv > 2) clsParts.push('diag-info');
        if (clsParts.length) {
          lineBuf.push('<span class="' + clsParts.join(' ') + '">' + seg + '</span>');
        } else {
          lineBuf.push(seg);
        }
        cur = end;
      }
      while (hlList && hintIdx < hlList.length) {
        var hColEnd = Math.max(0, Math.min(hlList[hintIdx].col, len));
        lineBuf.push('<span class="inlay-slot" data-line="' + li + '" data-col="' + hColEnd + '"><span class="inlay-hint">' + escHtml(hlList[hintIdx].label) + '</span></span>');
        hintIdx += 1;
      }
      out.push('<div class="ed-line">' + lineBuf.join('') + '</div>');
    }
    return { gutterHtml: gHtml.join(''), highlightHtml: out.join(''), lineCount: lines.length };
  }

  function highlightSuperC(code) {
    var lines = String(code || '').replace(/\n$/, '').split('\n');
    var out = [];
    var brk = { depth: 0 };
    for (var i = 0; i < lines.length; i++) {
      var line = lines[i];
      var spans = lexLineSpans(line, brk);
      if (!spans.length) {
        out.push(escHtml(line));
        continue;
      }
      var buf = [];
      var cur = 0;
      for (var j = 0; j < spans.length; j++) {
        var sp = spans[j];
        if (sp.start > cur) buf.push(escHtml(line.slice(cur, sp.start)));
        buf.push('<span class="' + sp.cls + '">' + escHtml(line.slice(sp.start, sp.end)) + '</span>');
        cur = sp.end;
      }
      if (cur < line.length) buf.push(escHtml(line.slice(cur)));
      out.push(buf.join(''));
    }
    return out.join('\n');
  }

  window.__SC_CODE__ = {
    SEM_CLASSES: SEM_CLASSES,
    KW_SET: KW_SET,
    CONST_SET: CONST_SET,
    TYPE_SET: TYPE_SET,
    COPY_ICON_SVG: COPY_ICON_SVG,
    CHECK_ICON_SVG: CHECK_ICON_SVG,
    escHtml: escHtml,
    decodeSemTokens: decodeSemTokens,
    lexLineSpans: lexLineSpans,
    renderCodeLines: renderCodeLines,
    highlightSuperC: highlightSuperC,
    copyText: copyText
  };

  function snippetHasTopDecl(src) {
    var lines = src.split('\n');
    for (var i = 0; i < lines.length; i++) {
      var t = lines[i].trim();
      if (!t || t.indexOf('//') === 0 || /^import\s+/.test(t)) continue;
      if (t.charCodeAt(0) === 64) return true;
      var m = /^([A-Za-z_][A-Za-z0-9_]*)/.exec(t);
      if (!m) return false;
      var kw = m[1];
      if (TOP_DECL_SET[kw]) return true;
      if (kw === 'fn') return /^fn\s+[A-Za-z_]/.test(t);
      if (kw === 'const' || kw === 'ghost') return /^(?:const|ghost)\s+fn\b/.test(t);
      if (kw === 'unsafe') return /^unsafe\s+(?:fn|extern|interface|extend)\b/.test(t);
      return false;
    }
    return false;
  }

  function buildLspJob(pre, rawVisible) {
    var b64 = pre.getAttribute('data-code-b64');
    var fullSrc = b64 ? decodeBase64Utf8(b64) : null;
    if (fullSrc === null) fullSrc = rawVisible;
    var visLines = rawVisible.split('\n');
    var fullLines = fullSrc.split('\n');
    var fullToVis = {};
    var vi = 0;
    for (var fi = 0; fi < fullLines.length && vi < visLines.length; fi++) {
      if (fullLines[fi] === visLines[vi]) {
        fullToVis[fi] = vi;
        vi += 1;
      }
    }
    if (fullSrc.indexOf('fn main' + String.fromCharCode(40)) >= 0 || snippetHasTopDecl(fullSrc)) {
      var directMap = {};
      for (var fk in fullToVis) {
        if (Object.prototype.hasOwnProperty.call(fullToVis, fk)) {
          directMap[fk] = { vis: fullToVis[fk], colShift: 0 };
        }
      }
      return { code: fullSrc, lineMap: directMap };
    }
    var imps = [];
    var impVis = [];
    var body = [];
    var bodyVis = [];
    for (var li = 0; li < fullLines.length; li++) {
      var ln = fullLines[li];
      var mappedV = Object.prototype.hasOwnProperty.call(fullToVis, li) ? fullToVis[li] : -1;
      if (body.length === 0 && /^\s*import\s+/.test(ln)) {
        imps.push(ln);
        impVis.push(mappedV);
      } else {
        body.push(ln);
        bodyVis.push(mappedV);
      }
    }
    var outLines = [];
    var wrapMap = {};
    for (var ii = 0; ii < imps.length; ii++) {
      if (impVis[ii] >= 0) wrapMap[outLines.length] = { vis: impVis[ii], colShift: 0 };
      outLines.push(imps[ii]);
    }
    if (imps.length) outLines.push('');
    outLines.push('pub fn main() i32 ' + String.fromCharCode(123));
    for (var bi = 0; bi < body.length; bi++) {
      if (bodyVis[bi] >= 0) wrapMap[outLines.length] = { vis: bodyVis[bi], colShift: 4 };
      outLines.push('    ' + body[bi]);
    }
    outLines.push('    return 0;');
    outLines.push(String.fromCharCode(125));
    return { code: outLines.join('\n') + '\n', lineMap: wrapMap };
  }

  function pumpLspQueue() {
    if (snippetLspBusy || snippetExecActive > 0 || !snippetPort || !snippetReady || snippetLspQueue.length === 0) return;
    var item = snippetLspQueue.shift();
    if (!item || item.done) {
      pumpLspQueue();
      return;
    }
    snippetLspBusy = true;
    var id = 's_' + (snippetNextId++);
    var ver = snippetLspVer++;
    snippetLspPending[id] = function (msg) {
      snippetLspBusy = false;
      item.done = true;
      if (msg && Array.isArray(msg.semanticTokens) && msg.semanticTokens.length >= 5) {
        var rawSem = decodeSemTokens(msg.semanticTokens);
        var mapped = {};
        for (var lkey in rawSem) {
          if (!Object.prototype.hasOwnProperty.call(rawSem, lkey)) continue;
          var info = item.job.lineMap[lkey];
          if (!info) continue;
          var arr = rawSem[lkey];
          var dst = mapped[info.vis] || (mapped[info.vis] = []);
          for (var si = 0; si < arr.length; si++) {
            var s0 = arr[si].start - info.colShift;
            var e0 = arr[si].end - info.colShift;
            if (e0 > 0) dst.push({ start: Math.max(0, s0), end: e0, cls: arr[si].cls });
          }
        }
        item.highlightEl.innerHTML = renderCodeLines(item.displayText, { semByLine: mapped }).highlightHtml;
      }
      setTimeout(pumpLspQueue, 0);
    };
    snippetPort.postMessage({
      type: 'lsp-sync',
      id: id,
      version: ver,
      code: item.job.code,
      wantTokens: true,
      wantHints: false
    });
  }

  var keepAlivePorts = {};
  var fallbackWorkers = {};

  function resolveAbsUrl(relOrAbs) {
    try { return new URL(relOrAbs, window.location.href).href; } catch (_) { return relOrAbs; }
  }

  function acquireWorker(wurl, onMsg) {
    var absUrl = resolveAbsUrl(wurl);
    var preferDedicated = typeof window !== 'undefined' && window.crossOriginIsolated;
    try {
      if (!preferDedicated && typeof SharedWorker === 'function') {
        if (!keepAlivePorts[absUrl]) {
          var ka = new SharedWorker(absUrl);
          ka.port.start();
          keepAlivePorts[absUrl] = ka.port;
        }
        var sw = new SharedWorker(absUrl);
        sw.port.start();
        sw.port.onmessage = onMsg;
        return {
          postMessage: function (m, t) {
            if (t && t.length) sw.port.postMessage(m, t);
            else sw.port.postMessage(m);
          },
          release: function () {
            sw.port.onmessage = null;
            try { sw.port.close(); } catch (_) {}
          }
        };
      }
    } catch (_) {}
    var entry = fallbackWorkers[absUrl];
    if (!entry) {
      var w = new Worker(absUrl);
      entry = { worker: w, listeners: [] };
      w.onmessage = function (ev) {
        var list = entry.listeners.slice();
        for (var i = 0; i < list.length; i++) {
          try { list[i](ev); } catch (_) {}
        }
      };
      fallbackWorkers[absUrl] = entry;
    }
    entry.listeners.push(onMsg);
    return {
      postMessage: function (m, t) {
        if (t && t.length) entry.worker.postMessage(m, t);
        else entry.worker.postMessage(m);
      },
      release: function () {
        var idx = entry.listeners.indexOf(onMsg);
        if (idx >= 0) entry.listeners.splice(idx, 1);
      }
    };
  }
  window.__SC_CODE__.acquireWorker = acquireWorker;

  function fetchPlayManifest() {
    if (!snippetManifestPromise) {
      var manUrl = resolveAbsUrl(root + 'play/manifest.json');
      snippetManifestPromise = fetch(manUrl, { cache: 'no-cache' }).then(function (r) {
        return r.ok ? r.json() : null;
      }).catch(function () { return null; });
    }
    return snippetManifestPromise;
  }

  function failAllSnippetPending(err) {
    var keys = Object.keys(snippetPending);
    for (var k = 0; k < keys.length; k++) {
      var cb = snippetPending[keys[k]];
      delete snippetPending[keys[k]];
      if (cb && cb.onError) cb.onError(err);
    }
    snippetLspPending = {};
    snippetLspBusy = false;
  }

  function connectSnippetPort(wurl) {
    if (snippetPort) return snippetPort;
    var port = acquireWorker(wurl, function (ev) {
      var msg = ev.data || {};
      if (msg.type === 'ready' || msg.type === 'prewarmed') {
        snippetReady = true;
        var resFn = snippetReadyResolve;
        snippetReadyResolve = null;
        snippetReadyReject = null;
        if (resFn) resFn(port);
        pumpLspQueue();
      } else if (msg.type === 'not-bundled') {
        var errNb = new Error('not-bundled');
        var rejNb = snippetReadyReject;
        snippetReadyPromise = null;
        snippetReadyResolve = null;
        snippetReadyReject = null;
        if (rejNb) rejNb(errNb);
        failAllSnippetPending(errNb);
      } else if (msg.type === 'status') {
        var txt = msg.text || 'Loading WebAssembly compiler...';
        for (var si = 0; si < snippetStatusCbs.length; si++) {
          try { snippetStatusCbs[si](txt); } catch (_) {}
        }
      } else if (msg.type === 'lsp-sync') {
        var lcb = snippetLspPending[msg.id];
        if (lcb) {
          delete snippetLspPending[msg.id];
          lcb(msg);
        }
      } else if (msg.type === 'result') {
        var cb = snippetPending[msg.id];
        if (cb) {
          delete snippetPending[msg.id];
          cb.onResult(msg);
        }
      } else if (msg.type === 'error') {
        var err = new Error(msg.error || 'Compiler error');
        if (msg.id && snippetPending[msg.id]) {
          var ecb = snippetPending[msg.id];
          delete snippetPending[msg.id];
          ecb.onError(err);
        } else if (msg.id && snippetLspPending[msg.id]) {
          var lecb = snippetLspPending[msg.id];
          delete snippetLspPending[msg.id];
          lecb(null);
        } else if (!msg.id) {
          var rej = snippetReadyReject;
          snippetReadyPromise = null;
          snippetReadyResolve = null;
          snippetReadyReject = null;
          if (rej) rej(err);
          failAllSnippetPending(err);
        }
      }
    });
    snippetPort = port;
    return port;
  }

  function ensureSnippetRunner(onStatus) {
    if (window.location.protocol === 'file:') {
      return Promise.reject(new Error('file-protocol'));
    }
    if (snippetReady && snippetPort) {
      return Promise.resolve(snippetPort);
    }
    if (onStatus) snippetStatusCbs.push(onStatus);
    if (!snippetReadyPromise) {
      snippetReadyPromise = fetchPlayManifest().then(function (man) {
        if (!man || !man.bundled || !man.worker) {
          throw new Error('not-bundled');
        }
        var port = connectSnippetPort(root + man.worker);
        return new Promise(function (resolve, reject) {
          snippetReadyResolve = resolve;
          snippetReadyReject = reject;
          port.postMessage({ type: 'init', baseUrl: '', bundled: true });
        });
      }).catch(function (err) {
        snippetReadyPromise = null;
        throw err;
      });
    }
    function dropStatus() {
      if (!onStatus) return;
      var idx = snippetStatusCbs.indexOf(onStatus);
      if (idx >= 0) snippetStatusCbs.splice(idx, 1);
    }
    return snippetReadyPromise.then(function (port) {
      dropStatus();
      return port;
    }, function (err) {
      dropStatus();
      throw err;
    });
  }

  function decodeBase64Utf8(b64) {
    try {
      var bin = atob(b64);
      var bytes = new Uint8Array(bin.length);
      for (var i = 0; i < bin.length; i++) bytes[i] = bin.charCodeAt(i);
      return new TextDecoder('utf-8').decode(bytes);
    } catch (_) {
      return null;
    }
  }

  function detectHostTarget() {
    var ua = (navigator && navigator.userAgent) ? String(navigator.userAgent) : '';
    var plat = (navigator && navigator.userAgentData && navigator.userAgentData.platform)
      ? String(navigator.userAgentData.platform)
      : ((navigator && navigator.platform) ? String(navigator.platform) : '');
    var lowPlat = plat.toLowerCase();
    var lowUa = ua.toLowerCase();
    var os = 'linux';
    if (lowPlat.indexOf('mac') >= 0 || /macintosh|mac os x|iphone|ipad|ipod/.test(lowUa)) {
      os = 'macos';
    } else if (lowPlat.indexOf('win') >= 0 || /windows/.test(lowUa)) {
      os = 'windows';
    } else if (lowPlat.indexOf('linux') >= 0 || lowPlat.indexOf('android') >= 0 || /linux|android|cros/.test(lowUa)) {
      os = 'linux';
    }
    var arch = 'x86_64';
    if (os === 'macos') {
      arch = 'aarch64';
    } else if (os === 'windows') {
      arch = 'x86_64';
    } else if (/aarch64|arm64|armv8|armv9/.test(lowUa) || /aarch64|arm64|arm/.test(lowPlat)) {
      arch = 'aarch64';
    }
    return { target: os, arch: arch };
  }

  function parseCompilerFlags(raw) {
    var s = String(raw || '').trim();
    if (!s) return [];
    var out = [];
    var cur = '';
    var q = '';
    for (var i = 0; i < s.length; i++) {
      var ch = s.charAt(i);
      if (q) {
        if (ch === q) q = '';
        else cur += ch;
      } else if (ch === '"' || ch === "'") {
        q = ch;
      } else if (/\s/.test(ch)) {
        if (cur) { out.push(cur); cur = ''; }
      } else {
        cur += ch;
      }
    }
    if (cur) out.push(cur);
    return out;
  }

  function highlightInspectLine(line, kind) {
    if (!line) return '&nbsp;';
    if (/^\s*;/.test(line)) {
      return '<span class="ins-cmt">' + escHtml(line) + '</span>';
    }
    if (kind === 'asm') {
      if (line.charAt(0) !== ' ' && line.charAt(0) !== '\t' && line.endsWith(':')) {
        return '<span class="ins-fn-hdr">' + escHtml(line) + '</span>';
      }
      var semi = line.indexOf('  ;');
      var body = semi >= 0 ? line.slice(0, semi) : line;
      var cmt = semi >= 0 ? line.slice(semi) : '';
      var m = /^(\s*[0-9a-fA-F]+:\s+)([A-Za-z0-9_.]+)(.*)$/.exec(body);
      var out;
      if (m) {
        var rest = escHtml(m[3]).replace(/\b(0x[0-9a-fA-F]+|-?\d+)\b/g, '<span class="ins-num">$1</span>');
        out = '<span class="ins-off">' + escHtml(m[1]) + '</span><span class="ins-op">' + escHtml(m[2]) + '</span>' + rest;
      } else {
        var m2 = /^(\s*)(\.(?:asciz|ascii|quad|long|short|byte|zero))(\s+)(.*)$/.exec(body);
        if (m2) {
          var argHtml = m2[2] === '.asciz' || m2[2] === '.ascii'
            ? '<span class="ins-str">' + escHtml(m2[4]) + '</span>'
            : escHtml(m2[4]).replace(/\b(0x[0-9a-fA-F]+|-?\d+)\b/g, '<span class="ins-num">$1</span>');
          out = escHtml(m2[1]) + '<span class="ins-op">' + escHtml(m2[2]) + '</span>' + escHtml(m2[3]) + argHtml;
        } else {
          var m3 = /^(\s*)([A-Za-z0-9_.]+)(.*)$/.exec(body);
          if (m3) {
            var rest3 = escHtml(m3[3]).replace(/\b(0x[0-9a-fA-F]+|-?\d+)\b/g, '<span class="ins-num">$1</span>');
            out = escHtml(m3[1]) + '<span class="ins-op">' + escHtml(m3[2]) + '</span>' + rest3;
          } else {
            out = escHtml(body);
          }
        }
      }
      if (cmt) out += '<span class="ins-cmt">' + escHtml(cmt) + '</span>';
      return out;
    }
    if (/^(?:fn|data)\s/.test(line)) {
      return '<span class="ins-fn-hdr">' + escHtml(line) + '</span>';
    }
    var locIdx = line.indexOf(' !');
    var lbody = locIdx >= 0 ? line.slice(0, locIdx) : line;
    var lcmt = locIdx >= 0 ? line.slice(locIdx) : '';
    var semiIdx = -1;
    var inStr = false;
    for (var si = 0; si < lbody.length; si++) {
      var ch = lbody.charCodeAt(si);
      if (ch === 34 && (si === 0 || lbody.charCodeAt(si - 1) !== 92)) inStr = !inStr;
      else if (!inStr && ch === 59) { semiIdx = si; break; }
    }
    if (semiIdx >= 0) {
      lcmt = lbody.slice(semiIdx) + lcmt;
      lbody = lbody.slice(0, semiIdx);
    }
    var lirRe = /"(?:\\.|[^"\\])*"|@[A-Za-z0-9_.$]+|\b0x[0-9a-fA-F]+\b|(?<![A-Za-z0-9_])-?\d+\b|\b(?:bb?\d+)\b|\b(?:v\d+|p\d+)\b|%\w+|\b(?:i8|i16|i32|i64|i128|u8|u16|u32|u64|u128|f32|f64|ptr|void|bool|v\d+(?:i8|i16|i32|i64|f32|f64))\b|\b(?:lir|sym|summary|sig|file|range|rel|retseed|ref|total|noalias|readonly|nonnull|cold|align|global|local|ext|fn|data|iconst|fconst|vconst|call|icall|tailcall|ret|br|cbr|jmp|switch|load|store|memcpy|memset|alloca|slot|addr|ptradd|gep|add|addo|sub|subo|mul|mulo|div|sdiv|udiv|rem|srem|urem|and|or|xor|shl|shr|ashr|lshr|neg|not|fadd|fsub|fmul|fdiv|fneg|fma|icmp|fcmp|phi|cast|zext|sext|trunc|bitcast|itof|ftoi|fext|ftrunc|mov|select|splat|vop|extract|insert|shuffle|panic|assume|trap|fence|atomic|asm|unreachable)\b/g;
    var outLir = '';
    var lastIdx = 0;
    var tok;
    while ((tok = lirRe.exec(lbody)) !== null) {
      if (tok.index > lastIdx) outLir += escHtml(lbody.slice(lastIdx, tok.index));
      var t = tok[0];
      var cls = 'ins-op';
      if (t.charCodeAt(0) === 34) cls = 'ins-str';
      else if (t.charCodeAt(0) === 64) cls = 'ins-fn-hdr';
      else if (t.charCodeAt(0) === 37 || /^(?:v|p)\d+$/.test(t)) cls = 'ins-reg';
      else if (/^(?:0x|-?\d)/.test(t)) cls = 'ins-num';
      else if (/^(?:bb?\d+|i8|i16|i32|i64|i128|u8|u16|u32|u64|u128|f32|f64|ptr|void|bool|v\d+(?:i8|i16|i32|i64|f32|f64))$/.test(t)) cls = 'ins-sym';
      outLir += '<span class="' + cls + '">' + escHtml(t) + '</span>';
      lastIdx = lirRe.lastIndex;
    }
    if (lastIdx < lbody.length) outLir += escHtml(lbody.slice(lastIdx));
    if (lcmt) outLir += '<span class="ins-cmt">' + escHtml(lcmt) + '</span>';
    return outLir;
  }
  window.__SC_CODE__.highlightInspectLine = highlightInspectLine;

  function buildInspectColorMap(stage) {
    var map = {};
    var nextBand = 0;
    var seen = [];
    if (stage && Array.isArray(stage.lines)) {
      for (var i = 0; i < stage.lines.length; i++) {
        var ln = stage.lines[i] | 0;
        if (ln > 0 && map[ln] === undefined) {
          map[ln] = -1;
          seen.push(ln);
        }
      }
    }
    seen.sort(function (a, b) { return a - b; });
    for (var j = 0; j < seen.length; j++) {
      map[seen[j]] = nextBand % 8;
      nextBand += 1;
    }
    return map;
  }

  function renderInspectStageHtml(stage, kind, colorMap) {
    var text = stage && typeof stage.text === 'string' ? stage.text : '';
    var linesMap = stage && Array.isArray(stage.lines) ? stage.lines : [];
    if (!text) {
      return '<div class="play-inspect-empty">No user functions in output (add --std in Custom flags to include std).</div>';
    }
    var rows = text.split('\n');
    if (rows.length > 0 && rows[rows.length - 1] === '') rows.pop();
    var html = [];
    for (var i = 0; i < rows.length; i++) {
      var srcLn = i < linesMap.length ? (linesMap[i] | 0) : 0;
      var cls = 'ins-line';
      var attr = '';
      if (srcLn > 0) {
        var band = colorMap[srcLn];
        if (band !== undefined) cls += ' gb-c' + band;
        attr = ' data-src-line="' + srcLn + '" title="Line ' + srcLn + '"';
      }
      html.push('<div class="' + cls + '"' + attr + '><span class="ins-ln">' + (i + 1) + '</span><span class="ins-code">' + highlightInspectLine(rows[i], kind) + '</span></div>');
    }
    return html.join('');
  }

  function prepareSnippetSource(pre, rawText, forMode) {
    var b64 = pre.getAttribute('data-code-b64');
    var src = b64 ? decodeBase64Utf8(b64) : null;
    if (src === null) src = rawText || '';
    if (forMode === 'test' || forMode === 'bench') {
      return src;
    }
    if (forMode === 'edit' && (/(?:^|\n)\s*@test\b/.test(rawText || '') || /(?:^|\n)\s*@bench\b/.test(rawText || ''))) {
      return rawText || src;
    }
    if (src.indexOf('fn main' + String.fromCharCode(40)) < 0) {
      if (snippetHasTopDecl(src)) {
        var trimmed = src.replace(/\s+$/, '');
        src = trimmed + '\n\npub fn main() i32 {\n    return 0;\n}\n';
      } else {
        var lines = src.trim().split('\n');
        var imps = [];
        var body = [];
        for (var li = 0; li < lines.length; li++) {
          if (body.length === 0 && /^\s*import\s+/.test(lines[li])) imps.push(lines[li]);
          else body.push(lines[li]);
        }
        var bodyTxt = body.join('\n    ');
        var lastTrim = body.length ? body[body.length - 1].trim() : '';
        var hasRet = lastTrim === 'return 0;' || lastTrim.indexOf('return ') === 0;
        var tail = hasRet ? '\n' : '\n    return 0;\n';
        src = (imps.length ? imps.join('\n') + '\n\n' : '') + 'pub fn main() i32 {\n    ' + bodyTxt + tail + '}\n';
      }
    }
    return src;
  }

  function makeCopyBtn(textToCopy) {
    var copyBtn = document.createElement('button');
    copyBtn.type = 'button';
    copyBtn.className = 'code-tool-btn code-tool-copy';
    copyBtn.setAttribute('aria-label', 'Copy code');
    copyBtn.setAttribute('title', 'Copy');
    copyBtn.innerHTML = COPY_ICON_SVG;
    var timer = null;
    copyBtn.addEventListener('click', function () {
      copyText(textToCopy).then(function (ok) {
        if (!ok) return;
        copyBtn.innerHTML = CHECK_ICON_SVG;
        copyBtn.classList.add('copied');
        copyBtn.setAttribute('title', 'Copied');
        if (timer) clearTimeout(timer);
        timer = setTimeout(function () {
          copyBtn.innerHTML = COPY_ICON_SVG;
          copyBtn.classList.remove('copied');
          copyBtn.setAttribute('title', 'Copy');
        }, 1400);
      });
    });
    return copyBtn;
  }

  function initPageContent() {
  // Enhance code blocks using the shared playground editor surface for Super-C snippets,
  // instant VSCode/LSP coloring, inline Run, Edit (Playground), and standardized Copy icon.
  var blocks = document.querySelectorAll('pre.code-block');
  var snippetCount = 0;
  var lspObserver = null;
  if (!isPlayPage && window.location.protocol !== 'file:' && typeof IntersectionObserver === 'function') {
    lspObserver = new IntersectionObserver(function (entries) {
      for (var ei = 0; ei < entries.length; ei++) {
        var en = entries[ei];
        if (!en.isIntersecting) continue;
        var it = en.target && en.target.__scLspItem;
        if (it && !it.queued && !it.done) {
          it.queued = true;
          snippetLspQueue.unshift(it);
          lspObserver.unobserve(en.target);
          pumpLspQueue();
        }
      }
    }, { rootMargin: '250px 0px' });
  }
  activeLspObserver = lspObserver;
  for (var b = 0; b < blocks.length; b++) {
    (function (pre) {
      if (pre.closest('.play-local-loader')) return;
      var code = pre.querySelector('code');
      if (!code) return;
      var rawText = code.textContent || '';
      var displayText = rawText.replace(/\n$/, '');
      var lang = (pre.getAttribute('data-lang') || '').toLowerCase();
      var fence = (pre.getAttribute('data-fence') || '').toLowerCase();
      var isSuperC = lang === 'superc' || lang === 'spc';
      var isInspectLang = lang === 'lir' || lang === 'asm';
      var wrap = document.createElement('div');
      wrap.className = (isSuperC || isInspectLang) ? 'code-wrap code-wrap-sc' : 'code-wrap';
      pre.parentNode.insertBefore(wrap, pre);

      if (isInspectLang) {
        var iHead = document.createElement('div');
        iHead.className = 'play-pane-head code-pane-head';
        var iLabel = document.createElement('span');
        iLabel.className = 'play-pane-label';
        iLabel.textContent = lang;
        var iTools = document.createElement('div');
        iTools.className = 'code-tools-inline';
        iTools.appendChild(makeCopyBtn(displayText));
        iHead.appendChild(iLabel);
        iHead.appendChild(iTools);
        wrap.appendChild(iHead);

        var iEd = document.createElement('div');
        iEd.className = 'play-editor-wrap play-editor-readonly';
        var iGutter = document.createElement('div');
        iGutter.className = 'play-gutter';
        iGutter.setAttribute('aria-hidden', 'true');
        var iStage = document.createElement('div');
        iStage.className = 'play-editor-stage';
        var iSurf = document.createElement('div');
        iSurf.className = 'play-surface';
        var iHl = document.createElement('div');
        iHl.className = 'play-highlight';
        var iLines = displayText.split('\n');
        var iGHtml = [];
        var iOut = [];
        for (var ili = 0; ili < iLines.length; ili++) {
          iGHtml.push('<div class="ed-ln">' + (ili + 1) + '</div>');
          iOut.push('<div class="ed-line">' + highlightInspectLine(iLines[ili], lang) + '</div>');
        }
        iGutter.innerHTML = iGHtml.join('');
        iHl.innerHTML = iOut.join('');
        iSurf.appendChild(iHl);
        iStage.appendChild(iSurf);
        iEd.appendChild(iGutter);
        iEd.appendChild(iStage);
        wrap.appendChild(iEd);
        pre.parentNode.removeChild(pre);
        return;
      }

      if (!isSuperC) {
        wrap.appendChild(pre);
        var plainTools = document.createElement('div');
        plainTools.className = 'code-tools';
        plainTools.appendChild(makeCopyBtn(displayText));
        wrap.appendChild(plainTools);
        return;
      }

      // Build the exact same readonly editor DOM structure as the Playground.
      var head = document.createElement('div');
      head.className = 'play-pane-head code-pane-head';
      var label = document.createElement('span');
      label.className = 'play-pane-label';
      label.textContent = fence === 'compile_fail' ? 'super-c (compile_fail)' : 'super-c';
      var tools = document.createElement('div');
      tools.className = 'code-tools-inline';
      head.appendChild(label);
      head.appendChild(tools);
      wrap.appendChild(head);

      var edWrap = document.createElement('div');
      edWrap.className = 'play-editor-wrap play-editor-readonly';
      var gutter = document.createElement('div');
      gutter.className = 'play-gutter';
      gutter.setAttribute('aria-hidden', 'true');
      var stage = document.createElement('div');
      stage.className = 'play-editor-stage';
      var surface = document.createElement('div');
      surface.className = 'play-surface';
      var hl = document.createElement('div');
      hl.className = 'play-highlight';
      var initial = renderCodeLines(displayText, null);
      gutter.innerHTML = initial.gutterHtml;
      hl.innerHTML = initial.highlightHtml;
      surface.appendChild(hl);
      stage.appendChild(surface);
      edWrap.appendChild(gutter);
      edWrap.appendChild(stage);
      wrap.appendChild(edWrap);
      pre.parentNode.removeChild(pre);

      if (!isPlayPage && fence !== 'ignore' && window.location.protocol !== 'file:') {
        snippetCount += 1;
        var lspItem = { highlightEl: hl, displayText: displayText, job: buildLspJob(pre, displayText), queued: false, done: false };
        if (lspObserver) {
          edWrap.__scLspItem = lspItem;
          lspObserver.observe(edWrap);
        } else {
          lspItem.queued = true;
          snippetLspQueue.push(lspItem);
        }
      }

      if (fence !== 'ignore') {
        var dataTools = (pre.getAttribute('data-tools') || '').toLowerCase().split(',').filter(Boolean);
        var hasTest = /(?:^|\n)\s*@test\b/.test(displayText) || dataTools.indexOf('test') >= 0;
        var hasBench = /(?:^|\n)\s*@bench\b/.test(displayText) || dataTools.indexOf('bench') >= 0;
        var hasHotspot = dataTools.indexOf('hotspot') >= 0;
        var hasInspect = dataTools.indexOf('inspect') >= 0;

        if (!isPlayPage) {
          var outBox = document.createElement('div');
          outBox.className = 'code-output';
          outBox.hidden = true;
          var outHead = document.createElement('div');
          outHead.className = 'code-output-head';
          var outStatus = document.createElement('span');
          outStatus.className = 'code-output-status';
          var outClose = document.createElement('button');
          outClose.type = 'button';
          outClose.className = 'code-output-close';
          outClose.setAttribute('aria-label', 'Hide output');
          outClose.textContent = '\u00d7';
          outHead.appendChild(outStatus);
          outHead.appendChild(outClose);
          var outBody = document.createElement('pre');
          outBody.className = 'code-output-body';
          outBox.appendChild(outHead);
          outBox.appendChild(outBody);

          var inspectPanel = null;
          var inspectBody = null;
          var inspectStage = 'asm';
          var inspectData = null;
          var inspectColorMap = {};
          var inspectTargetSel = null;
          var inspectProfileSel = null;
          var inspectFlagsInp = null;
          var inspectStageBtns = [];
          var inspectHoverLine = 0;

          function clearSnippetGbBands() {
            inspectHoverLine = 0;
            var children = hl.children;
            for (var ci = 0; ci < children.length; ci++) {
              var cl = children[ci].classList;
              cl.remove('gb-active', 'gb-c0', 'gb-c1', 'gb-c2', 'gb-c3', 'gb-c4', 'gb-c5', 'gb-c6', 'gb-c7');
              children[ci].removeAttribute('data-gb-line');
            }
          }

          function applySnippetGbBands() {
            clearSnippetGbBands();
            var children = hl.children;
            for (var ci = 0; ci < children.length; ci++) {
              var ln = ci + 1;
              var band = inspectColorMap[ln];
              if (band !== undefined) {
                children[ci].classList.add('gb-c' + band);
                children[ci].setAttribute('data-gb-line', String(ln));
              }
            }
          }

          function setSnippetGbHover(srcLine) {
            var next = srcLine | 0;
            if (next === inspectHoverLine) return;
            inspectHoverLine = next;
            var children = hl.children;
            for (var ci = 0; ci < children.length; ci++) {
              children[ci].classList.toggle('gb-active', next > 0 && (ci + 1) === next);
            }
            if (inspectBody) {
              var rows = inspectBody.querySelectorAll('.ins-line[data-src-line]');
              for (var ri = 0; ri < rows.length; ri++) {
                var rln = parseInt(rows[ri].getAttribute('data-src-line'), 10) || 0;
                rows[ri].classList.toggle('gb-active', next > 0 && rln === next);
              }
            }
          }

          function renderSnippetInspectStage() {
            if (!inspectBody || !inspectData) return;
            var stage = inspectStage === 'lir'
              ? inspectData.lir
              : inspectStage === 'optlir'
                ? inspectData.optLir
                : inspectData.asm;
            var kind = inspectStage === 'asm' ? 'asm' : 'lir';
            inspectColorMap = buildInspectColorMap(stage);
            inspectBody.innerHTML = renderInspectStageHtml(stage, kind, inspectColorMap);
            applySnippetGbBands();
          }

          function getSnippetInspectOpts() {
            var tv = inspectTargetSel ? String(inspectTargetSel.value || 'linux:x86_64') : 'linux:x86_64';
            var parts = tv.split(':');
            var profile = inspectProfileSel ? String(inspectProfileSel.value || 'release') : 'release';
            var flags = profile === 'custom'
              ? parseCompilerFlags(inspectFlagsInp ? inspectFlagsInp.value : '-O2')
              : ['--profile=' + profile];
            return { target: parts[0] || 'linux', arch: parts[1] || 'x86_64', profile: profile, flags: flags };
          }

          if (hasInspect) {
            inspectPanel = document.createElement('div');
            inspectPanel.className = 'code-inspect-panel';
            inspectPanel.hidden = true;
            var insBar = document.createElement('div');
            insBar.className = 'play-inspect-bar';
            var stGrp = document.createElement('div');
            stGrp.className = 'play-stage-group';
            stGrp.setAttribute('role', 'tablist');
            var stDefs = [['asm', 'Assembly'], ['optlir', 'Opt LIR'], ['lir', 'LIR']];
            for (var si = 0; si < stDefs.length; si++) {
              (function (key, lbl, isFirst) {
                var sb = document.createElement('button');
                sb.type = 'button';
                sb.className = 'play-stage-btn' + (isFirst ? ' active' : '');
                sb.setAttribute('data-stage', key);
                sb.setAttribute('role', 'tab');
                sb.setAttribute('aria-selected', isFirst ? 'true' : 'false');
                sb.textContent = lbl;
                sb.addEventListener('click', function () {
                  inspectStage = key;
                  for (var k = 0; k < inspectStageBtns.length; k++) {
                    var on = inspectStageBtns[k].getAttribute('data-stage') === key;
                    inspectStageBtns[k].classList.toggle('active', on);
                    inspectStageBtns[k].setAttribute('aria-selected', on ? 'true' : 'false');
                  }
                  if (inspectData) renderSnippetInspectStage();
                });
                inspectStageBtns.push(sb);
                stGrp.appendChild(sb);
              })(stDefs[si][0], stDefs[si][1], si === 0);
            }
            insBar.appendChild(stGrp);

            inspectTargetSel = document.createElement('select');
            inspectTargetSel.className = 'play-select play-select-sm';
            inspectTargetSel.setAttribute('aria-label', 'Inspection target and architecture');
            var tgtOpts = [
              ['linux:x86_64', 'Linux (x86_64)'],
              ['linux:aarch64', 'Linux (ARM64)'],
              ['macos:aarch64', 'macOS (ARM64)'],
              ['windows:x86_64', 'Windows (x86_64)'],
              ['wasm:wasm32', 'WASI (Wasm32)']
            ];
            for (var ti = 0; ti < tgtOpts.length; ti++) {
              var op = document.createElement('option');
              op.value = tgtOpts[ti][0];
              op.textContent = tgtOpts[ti][1];
              inspectTargetSel.appendChild(op);
            }
            var det = detectHostTarget();
            var detVal = det.target + ':' + det.arch;
            for (var dj = 0; dj < inspectTargetSel.options.length; dj++) {
              if (inspectTargetSel.options[dj].value === detVal) {
                inspectTargetSel.value = detVal;
                break;
              }
            }
            insBar.appendChild(inspectTargetSel);

            inspectProfileSel = document.createElement('select');
            inspectProfileSel.className = 'play-select play-select-sm';
            inspectProfileSel.setAttribute('aria-label', 'Build profile');
            var profOpts = [
              ['release', 'Release'],
              ['debug', 'Debug'],
              ['bench', 'Bench'],
              ['test', 'Test'],
              ['custom', 'Custom flags']
            ];
            for (var pi = 0; pi < profOpts.length; pi++) {
              var pop = document.createElement('option');
              pop.value = profOpts[pi][0];
              pop.textContent = profOpts[pi][1];
              if (pi === 0) pop.selected = true;
              inspectProfileSel.appendChild(pop);
            }
            insBar.appendChild(inspectProfileSel);

            inspectFlagsInp = document.createElement('input');
            inspectFlagsInp.type = 'text';
            inspectFlagsInp.className = 'play-flags-input';
            inspectFlagsInp.value = '-O2';
            inspectFlagsInp.spellcheck = false;
            inspectFlagsInp.autocomplete = 'off';
            inspectFlagsInp.placeholder = '-O2 -march=x86-64-v3 -fno-vectorize';
            inspectFlagsInp.setAttribute('aria-label', 'Inspect compiler flags');
            inspectFlagsInp.hidden = true;
            insBar.appendChild(inspectFlagsInp);

            inspectBody = document.createElement('div');
            inspectBody.className = 'play-inspect code-inspect-body';
            inspectBody.addEventListener('mousemove', function (ev) {
              var row = ev.target && ev.target.closest ? ev.target.closest('.ins-line[data-src-line]') : null;
              setSnippetGbHover(row ? (parseInt(row.getAttribute('data-src-line'), 10) || 0) : 0);
            });
            inspectBody.addEventListener('mouseleave', function () { setSnippetGbHover(0); });
            hl.addEventListener('mousemove', function (ev) {
              if (!inspectPanel || inspectPanel.hidden || !inspectData) return;
              var elLine = ev.target && ev.target.closest ? ev.target.closest('.ed-line') : null;
              var gln = elLine ? (parseInt(elLine.getAttribute('data-gb-line'), 10) || 0) : 0;
              setSnippetGbHover(gln);
            });
            hl.addEventListener('mouseleave', function () {
              if (inspectPanel && !inspectPanel.hidden) setSnippetGbHover(0);
            });

            inspectPanel.appendChild(insBar);
            inspectPanel.appendChild(inspectBody);
            outBox.appendChild(inspectPanel);
          }

          outClose.addEventListener('click', function () {
            outBox.hidden = true;
            wrap.classList.remove('has-output');
            clearSnippetGbBands();
          });
          wrap.appendChild(outBox);

          var actionBtns = [];
          var runBtn = null;
          var testBtn = null;
          var benchBtn = null;
          var hotspotBtn = null;
          var inspectBtn = null;
          var lintBtn = document.createElement('button');
          lintBtn.type = 'button';
          lintBtn.className = 'code-tool-btn code-tool-lint';
          lintBtn.textContent = 'Lint';
          lintBtn.__scDefaultLabel = 'Lint';

          function setSnippetBusy(busy, activeBtn, busyLabel) {
            for (var bi = 0; bi < actionBtns.length; bi++) {
              var ab = actionBtns[bi];
              ab.disabled = busy;
              ab.textContent = (busy && activeBtn === ab) ? busyLabel : ab.__scDefaultLabel;
            }
          }

          function execSnippet(mode, activeBtn, busyLabel) {
            if (activeBtn && activeBtn.disabled) return;
            var src = prepareSnippetSource(pre, displayText, mode);
            setSnippetBusy(true, activeBtn, busyLabel);
            snippetExecActive += 1;
            outBox.hidden = false;
            wrap.classList.add('has-output');
            outStatus.className = 'code-output-status busy';
            outStatus.textContent = snippetReady ? busyLabel : 'Loading WebAssembly compiler...';
            if (mode === 'inspect' && inspectPanel) {
              outBody.hidden = true;
              inspectPanel.hidden = false;
              inspectBody.innerHTML = '<div class="play-inspect-empty">' + escHtml(outStatus.textContent) + '</div>';
            } else {
              clearSnippetGbBands();
              if (inspectPanel) inspectPanel.hidden = true;
              outBody.hidden = false;
              outBody.classList.toggle('play-hotspot', mode === 'hotspot');
              outBody.textContent = '';
            }

            function showError(msg) {
              setSnippetBusy(false, null, '');
              snippetExecActive = Math.max(0, snippetExecActive - 1);
              setTimeout(pumpLspQueue, 0);
              clearSnippetGbBands();
              if (inspectPanel) inspectPanel.hidden = true;
              outBody.hidden = false;
              outStatus.className = 'code-output-status err';
              outStatus.textContent = 'Unavailable';
              outBody.textContent = '';
              var sp = document.createElement('span');
              sp.className = 'code-output-stderr';
              sp.textContent = msg;
              outBody.appendChild(sp);
            }

            ensureSnippetRunner(function (st) {
              outStatus.textContent = st;
              if (mode === 'inspect' && inspectBody) {
                inspectBody.innerHTML = '<div class="play-inspect-empty">' + escHtml(st) + '</div>';
              }
            }).then(function (port) {
              outStatus.textContent = busyLabel;
              var id = 's_' + (snippetNextId++);
              snippetPending[id] = {
                onResult: function (res) {
                  setSnippetBusy(false, null, '');
                  snippetExecActive = Math.max(0, snippetExecActive - 1);
                  setTimeout(pumpLspQueue, 0);
                  var totalMs = (res.compileMs || 0) + (res.runMs || 0);
                  var exitCode = typeof res.exitCode === 'number' ? res.exitCode : 0;
                  if (mode === 'inspect' && inspectPanel && exitCode === 0 && res.inspect) {
                    inspectData = res.inspect;
                    outBody.hidden = true;
                    inspectPanel.hidden = false;
                    renderSnippetInspectStage();
                    outStatus.className = 'code-output-status ok';
                    outStatus.textContent = res.cached ? 'Inspect ready \u00b7 cached (0 ms)' : ('Inspect ready \u00b7 ' + totalMs + ' ms');
                    return;
                  }
                  if (mode === 'inspect' && inspectPanel) {
                    clearSnippetGbBands();
                    inspectPanel.hidden = true;
                    outBody.hidden = false;
                  }
                  if (mode === 'lint') {
                    if (exitCode === 0) {
                      outStatus.className = 'code-output-status ok';
                      outStatus.textContent = 'Lint clean \u00b7 ' + totalMs + ' ms';
                    } else {
                      outStatus.className = 'code-output-status warn';
                      outStatus.textContent = 'Lint warnings (exit ' + exitCode + ' \u00b7 ' + totalMs + ' ms)';
                    }
                  } else if (mode === 'test') {
                    if (exitCode === 0) {
                      outStatus.className = 'code-output-status ok';
                      outStatus.textContent = 'Tests passed \u00b7 ' + totalMs + ' ms';
                    } else {
                      outStatus.className = 'code-output-status err';
                      outStatus.textContent = 'Tests failed (exit ' + exitCode + ' \u00b7 ' + totalMs + ' ms)';
                    }
                  } else if (mode === 'bench') {
                    if (exitCode === 0) {
                      outStatus.className = 'code-output-status ok';
                      outStatus.textContent = 'Bench finished \u00b7 ' + totalMs + ' ms';
                    } else {
                      outStatus.className = 'code-output-status err';
                      outStatus.textContent = 'Bench failed (exit ' + exitCode + ' \u00b7 ' + totalMs + ' ms)';
                    }
                  } else if (mode === 'hotspot') {
                    if (exitCode === 0) {
                      outStatus.className = 'code-output-status ok';
                      outStatus.textContent = 'Hotspot ready \u00b7 ' + totalMs + ' ms';
                    } else {
                      outStatus.className = 'code-output-status err';
                      outStatus.textContent = 'Hotspot failed (exit ' + exitCode + ' \u00b7 ' + totalMs + ' ms)';
                    }
                  } else if (mode === 'inspect') {
                    outStatus.className = 'code-output-status err';
                    outStatus.textContent = 'Inspect failed (exit ' + exitCode + ' \u00b7 ' + totalMs + ' ms)';
                  } else if (fence === 'compile_fail') {
                    var errText = res.stderr || '';
                    var isCrash = errText.indexOf('panic:') >= 0 || errText.indexOf('assertion failed:') >= 0 || errText.indexOf('Runtime trap:') >= 0;
                    if (isCrash) {
                      outStatus.className = 'code-output-status err';
                      outStatus.textContent = 'Compiler crash (exit ' + exitCode + ' \u00b7 ' + totalMs + ' ms)';
                    } else if (exitCode !== 0) {
                      outStatus.className = 'code-output-status ok';
                      outStatus.textContent = 'Expected compile error (exit ' + exitCode + ' \u00b7 ' + totalMs + ' ms)';
                    } else {
                      outStatus.className = 'code-output-status warn';
                      outStatus.textContent = 'Compiled without error (exit 0 \u00b7 ' + totalMs + ' ms)';
                    }
                  } else if (exitCode === 0) {
                    outStatus.className = 'code-output-status ok';
                    outStatus.textContent = 'Exit 0 \u00b7 ' + totalMs + ' ms';
                  } else {
                    outStatus.className = 'code-output-status err';
                    outStatus.textContent = 'Exit ' + exitCode + ' \u00b7 ' + totalMs + ' ms';
                  }
                  outBody.textContent = '';
                  var hasOut = !!(res.stdout && res.stdout.length);
                  var hasErr = !!(res.stderr && res.stderr.length);
                  if (hasOut) {
                    outBody.appendChild(document.createTextNode(res.stdout));
                  }
                  if (hasErr) {
                    if (hasOut && res.stdout.charAt(res.stdout.length - 1) !== '\n') {
                      outBody.appendChild(document.createTextNode('\n'));
                    }
                    var errSpan = document.createElement('span');
                    errSpan.className = 'code-output-stderr';
                    errSpan.textContent = res.stderr;
                    outBody.appendChild(errSpan);
                  }
                  if (!hasOut && !hasErr) {
                    var emptySpan = document.createElement('span');
                    emptySpan.className = 'code-output-empty';
                    emptySpan.textContent = mode === 'lint' ? 'No lint warnings.' : '(no output)';
                    outBody.appendChild(emptySpan);
                  }
                },
                onError: function (err) {
                  showError(err && err.message ? err.message : String(err));
                }
              };
              var execOpts = mode === 'inspect' ? getSnippetInspectOpts() : {};
              port.postMessage({ type: 'exec', id: id, mode: mode, code: src, opts: execOpts });
            }).catch(function (err) {
              var m = err && err.message ? err.message : String(err);
              if (m === 'file-protocol') {
                showError('Inline execution requires serving docs over HTTP (for example: python3 -m http.server -d build/doc). Click Edit to open the Playground.');
              } else if (m === 'not-bundled') {
                showError('WebAssembly compiler bundle is not staged in this docs build. Click Edit to open the Playground.');
              } else {
                showError(m);
              }
            });
          }

          if (fence !== 'no_run') {
            runBtn = document.createElement('button');
            runBtn.type = 'button';
            runBtn.className = 'code-tool-btn code-tool-run';
            runBtn.textContent = 'Run';
            runBtn.__scDefaultLabel = 'Run';
            runBtn.addEventListener('click', function () {
              execSnippet('run', runBtn, 'Running...');
            });
            actionBtns.push(runBtn);
            tools.appendChild(runBtn);
          }

          if (hasTest) {
            testBtn = document.createElement('button');
            testBtn.type = 'button';
            testBtn.className = 'code-tool-btn ' + (runBtn ? 'code-tool-test' : 'code-tool-run');
            testBtn.textContent = 'Test';
            testBtn.__scDefaultLabel = 'Test';
            testBtn.addEventListener('click', function () {
              execSnippet('test', testBtn, 'Testing...');
            });
            actionBtns.push(testBtn);
            tools.appendChild(testBtn);
          }

          if (hasBench) {
            benchBtn = document.createElement('button');
            benchBtn.type = 'button';
            benchBtn.className = 'code-tool-btn ' + (runBtn || testBtn ? 'code-tool-bench' : 'code-tool-run');
            benchBtn.textContent = 'Bench';
            benchBtn.__scDefaultLabel = 'Bench';
            benchBtn.addEventListener('click', function () {
              execSnippet('bench', benchBtn, 'Benchmaxxing...');
            });
            actionBtns.push(benchBtn);
            tools.appendChild(benchBtn);
          }

          if (hasHotspot) {
            hotspotBtn = document.createElement('button');
            hotspotBtn.type = 'button';
            hotspotBtn.className = 'code-tool-btn code-tool-hotspot';
            hotspotBtn.textContent = 'Hotspot';
            hotspotBtn.__scDefaultLabel = 'Hotspot';
            hotspotBtn.addEventListener('click', function () {
              execSnippet('hotspot', hotspotBtn, 'Analyzing...');
            });
            actionBtns.push(hotspotBtn);
            tools.appendChild(hotspotBtn);
          }

          if (hasInspect) {
            inspectBtn = document.createElement('button');
            inspectBtn.type = 'button';
            inspectBtn.className = 'code-tool-btn code-tool-inspect';
            inspectBtn.textContent = 'Inspect';
            inspectBtn.__scDefaultLabel = 'Inspect';
            inspectBtn.addEventListener('click', function () {
              execSnippet('inspect', inspectBtn, 'Inspecting...');
            });
            actionBtns.push(inspectBtn);
            tools.appendChild(inspectBtn);
            inspectTargetSel.addEventListener('change', function () {
              if (!inspectPanel.hidden) execSnippet('inspect', inspectBtn, 'Inspecting...');
            });
            inspectProfileSel.addEventListener('change', function () {
              inspectFlagsInp.hidden = inspectProfileSel.value !== 'custom';
              if (inspectProfileSel.value === 'custom') {
                if (!inspectFlagsInp.value.trim()) inspectFlagsInp.value = '-O2';
                inspectFlagsInp.focus();
              }
              if (!inspectPanel.hidden) execSnippet('inspect', inspectBtn, 'Inspecting...');
            });
            inspectFlagsInp.addEventListener('keydown', function (ev) {
              if (ev.key === 'Enter') {
                ev.preventDefault();
                if (!inspectPanel.hidden) execSnippet('inspect', inspectBtn, 'Inspecting...');
              }
            });
            inspectFlagsInp.addEventListener('change', function () {
              if (!inspectPanel.hidden) execSnippet('inspect', inspectBtn, 'Inspecting...');
            });
          }

          lintBtn.addEventListener('click', function () {
            execSnippet('lint', lintBtn, 'Linting...');
          });
          actionBtns.push(lintBtn);
          tools.appendChild(lintBtn);
        }

        var editBtn = document.createElement('button');
        editBtn.type = 'button';
        editBtn.className = 'code-tool-btn code-tool-edit';
        editBtn.textContent = 'Edit';
        editBtn.addEventListener('click', function () {
          var src = prepareSnippetSource(pre, displayText, 'edit');
          try { sessionStorage.setItem('sc_play_snippet', src); } catch (_) {}
          navigateTo(root + 'play.html');
        });
        tools.appendChild(editBtn);
      }
      tools.appendChild(makeCopyBtn(displayText));
    })(blocks[b]);
  }

  // Home page Index Drawer controller.
  var drawer = document.getElementById('index-drawer');
  var drawerBackdrop = document.getElementById('index-drawer-backdrop');
  activeDrawer = drawer;
  activeDrawerBackdrop = drawerBackdrop;
  var drawerOpenBtn = document.getElementById('index-drawer-open');
  var drawerCloseBtn = document.getElementById('index-drawer-close');
  function setDrawerOpen(open) {
    if (!drawer || !drawerBackdrop) return;
    drawer.classList.toggle('open', open);
    drawerBackdrop.hidden = !open;
  }
  if (drawerOpenBtn) drawerOpenBtn.addEventListener('click', function () { setDrawerOpen(true); });
  if (drawerCloseBtn) drawerCloseBtn.addEventListener('click', function () { setDrawerOpen(false); });
  if (drawerBackdrop) drawerBackdrop.addEventListener('click', function () { setDrawerOpen(false); });

  // Home page interactive compiler pipeline diagram.
  var homePipe = document.getElementById('home-pipeline');
  if (homePipe) {
    var PIPE_SRC = [
      'pub fn clamp_percent(x: i32, lo: i32, hi: i32) i32',
      '    requires lo <= hi',
      '    ensures |r| r >= lo && r <= hi',
      '{',
      '    if x < lo { return lo; }',
      '    if x > hi { return hi; }',
      '    return x;',
      '}',
      '',
      'pub fn main() i32 {',
      '    return clamp_percent(140, 0, 100) - 100;',
      '}'
    ].join('\n');

    var PIPE_STAGES = [
      {
        step: 'STAGE 01 / 05',
        badge: 'Parallel AST & HIR',
        trace: '12 lines .spc',
        title: 'Parse, Resolve & Type Freeze',
        desc: 'Reads user modules in parallel while loading the cached std prelude image, desugars language sugar into HIR per module, runs component-scheduled type inference, and freezes the package type table.',
        facts: [
          ['Input', 'Source modules + cached std prelude image'],
          ['Passes', '@platform filter, resolve + HIR desugar, typecheck, freeze'],
          ['Invariant', 'Semantic tables are immutable after typecheck']
        ],
        linkHref: 'guides/book-16-for-the-compiler-nerds-01-pipeline-and-ir.html',
        linkLabel: 'Read Ch. 16.1: Compiler Pipeline & IR \u2192',
        artName: 'clamp_percent.spc',
        artTag: 'Super-C Source',
        kind: 'source',
        text: PIPE_SRC
      },
      {
        step: 'STAGE 02 / 05',
        badge: '0 runtime checks',
        trace: '0 checks',
        title: 'Borrow Check, Drops & Proofs',
        desc: 'Lowers function bodies to Core IR in parallel 64-item chunks, replays the loan event tape, elaborates deterministic Free destructors, verifies bounded recursion, and proves contracts statically.',
        facts: [
          ['Ownership', 'Single-owner moves, region loans, deterministic Free drops'],
          ['Contracts', 'requires / ensures / invariant discharged at compile time'],
          ['IR Export', 'Proven relation facts (rel, total) flow directly into LIR']
        ],
        linkHref: 'guides/book-11-contracts-and-proofs-01-contracts-and-invariants.html',
        linkLabel: 'Read Ch. 11.1: Contracts & Static Proofs \u2192',
        artName: 'clamp_percent',
        artTag: 'Borrow & Proof Ledger',
        kind: 'proof',
        proofs: [
          { tag: 'PASS', cls: '', body: 'Loans & Drops: 0 active borrows, 0 heap drops', sub: 'All parameters and locals are Copy i32 scalars; no destructor calls emitted.' },
          { tag: 'PROVED', cls: '', body: 'Call precondition: lo <= hi  (0 <= 100)', sub: 'Discharged statically at clamp_percent(140, 0, 100) in main.' },
          { tag: 'PROVED', cls: '', body: 'Postcondition: r >= lo && r <= hi', sub: 'Verified across all three return paths using path-sensitive constraints.' },
          { tag: 'IR FACT', cls: 'accent', body: 'rel p1 p2 s 3  \u00b7  rel p1 ret s 3  \u00b7  rel ret p2 s 3  \u00b7  total', sub: 'Carried into LIR so callers can eliminate downstream range and overflow checks.' },
          { tag: 'ELIDED', cls: 'accent', body: '0 contract guard branches emitted into machine code', sub: 'Contracts cost zero bytes and zero cycles in release binaries.' }
        ]
      },
      {
        step: 'STAGE 03 / 05',
        badge: 'SSA LIR lowered',
        trace: '15 LIR ops',
        title: 'Specialize, Elide & Lower',
        desc: 'Collects reachable generic instances via InstGraph, runs Core IR inlining, eliminates proved bounds checks, promotes non-escaping heap allocations to stack slots, and lowers each function to SSA LIR.',
        facts: [
          ['Specialize', 'Reachable InstGraph monomorphization + Core IR inliner'],
          ['Eliminate', 'Bounds-check elimination (BCE) + heap-to-stack (H2S)'],
          ['Memory', 'Front-end AST arenas are freed before backend codegen']
        ],
        linkHref: 'guides/book-16-for-the-compiler-nerds-01-pipeline-and-ir.html',
        linkLabel: 'Read Ch. 16.1: Core IR to SSA LIR \u2192',
        artName: 'clamp_percent',
        artTag: 'Unoptimized LIR',
        kind: 'lir',
        text: [
          'fn @clamp_percent',
          '  sig (i32, i32, i32) -> i32',
          '  rel p1 p2 s 3',
          '  rel p1 ret s 3',
          '  rel ret p2 s 3',
          '  total',
          'b0(v0: i32, v1: i32, v2: i32):',
          '  v3 = icmp.slt v0, v1',
          '  br v3, b4, b1',
          'b1:',
          '  v4 = icmp.sgt v0, v2',
          '  br v4, b3, b2',
          'b2:',
          '  ret v0',
          'b3:',
          '  ret v2',
          'b4:',
          '  ret v1'
        ].join('\n')
      },
      {
        step: 'STAGE 04 / 05',
        badge: '5 blocks \u2192 1 block',
        trace: '5 Opt-LIR ops',
        title: 'SSA Optimizer & Constant-Time',
        desc: 'Optimizes SSA LIR with content-addressed per-TU caching: collapses branches via if-conversion into select ops, folds constants and overflow panics, vectorizes loops, and checks @constant_time code.',
        facts: [
          ['Opt Passes', 'GVN, LICM, SROA, if-conversion, constant folding, SLP'],
          ['Security', 'Secret-taint @constant_time verification before mark strip'],
          ['Result', 'clamp_percent becomes branchless; main folds to 0']
        ],
        linkHref: 'guides/book-16-for-the-compiler-nerds-02-lir-optimizer.html',
        linkLabel: 'Read Ch. 16.2: The LIR Optimizer \u2192',
        artName: 'clamp_percent + main',
        artTag: 'Optimized LIR (Release)',
        kind: 'lir',
        text: [
          'fn @clamp_percent',
          '  sig (i32, i32, i32) -> i32',
          '  rel p1 p2 s 3',
          '  rel p1 ret s 3',
          '  rel ret p2 s 3',
          '  total',
          'b0(v0: i32, v1: i32, v2: i32):',
          '  v3 = icmp.slt v0, v1',
          '  v4 = icmp.sgt v0, v2',
          '  v5 = select.i32 v4, v2, v0',
          '  v6 = select.i32 v3, v1, v5',
          '  ret v6',
          '',
          'fn @main',
          '  sig () -> i32',
          'b0:',
          '  v0 = iconst.i32 0',
          '  ret v0'
        ].join('\n')
      },
      {
        step: 'STAGE 05 / 05',
        badge: '5 insns \u00b7 0 branches',
        trace: '5 ARM64 insns',
        title: 'Direct Native Codegen & Linker',
        desc: 'Emits native ARM64, x86-64, or WebAssembly machine code in parallel with zero LLVM dependency, or writes readable strict C11 with --emit-c. Links binaries directly with Super-C\u2019s own linker.',
        facts: [
          ['Backends', 'a64gen (ARM64), x64gen (x86-64), wasmgen (Wasm32), C11'],
          ['Linker', 'Built-in Mach-O, ELF, PE, and Wasm linker (libc only)'],
          ['Determinism', '--jobs=N matches --jobs=1; byte-identical 2x fixpoint']
        ],
        linkHref: 'guides/book-16-for-the-compiler-nerds-03-native-codegen-and-linker.html',
        linkLabel: 'Read Ch. 16.3: Native Codegen & Linker \u2192',
        artName: 'clamp_percent + main',
        artTag: 'ARM64 Release',
        kind: 'asm',
        arm64: [
          'clamp_percent:',
          '  0000:  cmp w0, w2',
          '  0004:  csel w3, w2, w0, gt',
          '  0008:  cmp w0, w1',
          '  000c:  csel w0, w1, w3, lt',
          '  0010:  ret',
          '',
          'main:',
          '  0000:  mov w0, #0',
          '  0004:  ret'
        ].join('\n'),
        x64: [
          'clamp_percent:',
          '  0000:  cmpl %edx, %edi',
          '  0002:  movq %rdi, %rax',
          '  0005:  cmovgl %edx, %eax',
          '  0008:  cmpl %esi, %edi',
          '  000a:  cmovll %esi, %eax',
          '  000d:  retq',
          '',
          'main:',
          '  0000:  xorl %eax, %eax',
          '  0002:  retq'
        ].join('\n')
      }
    ];

    var pipeNodes = homePipe.querySelectorAll('.pipe-node');
    var pipeFill = document.getElementById('sc-pipe-fill');
    var pipeStep = document.getElementById('sc-pipe-step');
    var pipeBadge = document.getElementById('sc-pipe-badge');
    var pipeTitle = document.getElementById('sc-pipe-title');
    var pipeDesc = document.getElementById('sc-pipe-desc');
    var pipeFacts = document.getElementById('sc-pipe-facts');
    var pipeLink = document.getElementById('sc-pipe-link');
    var pipeArtName = document.getElementById('sc-pipe-art-name');
    var pipeArtTag = document.getElementById('sc-pipe-art-tag');
    var pipeArchBox = document.getElementById('sc-pipe-arch');
    var pipeArchBtns = homePipe.querySelectorAll('.pipe-arch-btn');
    var pipeView = document.getElementById('sc-pipe-view');
    var pipeTrace = document.getElementById('sc-pipe-trace');
    var pipePrev = document.getElementById('sc-pipe-prev');
    var pipeNext = document.getElementById('sc-pipe-next');
    var pipePlay = document.getElementById('sc-pipe-play');
    var curStage = 0;
    var curArch = 'arm64';

    function renderInspectLines(text, kind) {
      var lines = String(text || '').split('\n');
      if (lines.length > 0 && lines[lines.length - 1] === '') lines.pop();
      var html = [];
      for (var i = 0; i < lines.length; i++) {
        html.push('<div class="ins-line"><span class="ins-ln">' + (i + 1) + '</span><span class="ins-code">' + highlightInspectLine(lines[i], kind) + '</span></div>');
      }
      return html.join('');
    }

    function renderPipeTrace() {
      if (!pipeTrace) return;
      var parts = [];
      for (var i = 0; i < PIPE_STAGES.length; i++) {
        if (i > 0) parts.push('<span class="pipe-trace-arrow" aria-hidden="true">\u2192</span>');
        var cls = 'pipe-trace-step' + (i === curStage ? ' active' : (i < curStage ? ' passed' : ''));
        var lbl = (i === 4 && curArch === 'x64') ? '6 x86-64 insns' : PIPE_STAGES[i].trace;
        parts.push('<button type="button" class="' + cls + '" data-stage="' + i + '">' + escHtml(lbl) + '</button>');
      }
      pipeTrace.innerHTML = parts.join('');
      var btns = pipeTrace.querySelectorAll('.pipe-trace-step');
      for (var b = 0; b < btns.length; b++) {
        btns[b].addEventListener('click', function () {
          selectStage(parseInt(this.getAttribute('data-stage'), 10));
        });
      }
    }

    function selectStage(idx) {
      if (idx < 0 || idx >= PIPE_STAGES.length) return;
      curStage = idx;
      var st = PIPE_STAGES[idx];
      for (var i = 0; i < pipeNodes.length; i++) {
        var isAct = i === idx;
        var isPass = i < idx;
        pipeNodes[i].classList.toggle('active', isAct);
        pipeNodes[i].classList.toggle('passed', isPass);
        pipeNodes[i].setAttribute('aria-selected', isAct ? 'true' : 'false');
      }
      if (pipeFill) {
        var pct = (idx / (PIPE_STAGES.length - 1)) * 100;
        pipeFill.style.width = pct + '%';
      }
      if (pipeStep) pipeStep.textContent = st.step;
      if (pipeBadge) {
        pipeBadge.textContent = (st.kind === 'asm' && curArch === 'x64') ? '6 insns \u00b7 0 branches' : st.badge;
      }
      if (pipeTitle) pipeTitle.textContent = st.title;
      if (pipeDesc) pipeDesc.textContent = st.desc;
      if (pipeFacts) {
        var fHtml = [];
        for (var fi = 0; fi < st.facts.length; fi++) {
          fHtml.push('<div class="pipe-fact-row"><dt>' + escHtml(st.facts[fi][0]) + '</dt><dd>' + escHtml(st.facts[fi][1]) + '</dd></div>');
        }
        pipeFacts.innerHTML = fHtml.join('');
      }
      if (pipeLink) {
        pipeLink.setAttribute('href', root + st.linkHref);
        pipeLink.textContent = st.linkLabel;
      }
      if (pipeArtName) pipeArtName.textContent = st.artName;
      if (pipeArtTag) {
        pipeArtTag.textContent = st.kind === 'asm'
          ? (curArch === 'x64' ? 'x86-64 Release (x64gen)' : 'ARM64 Release (a64gen)')
          : st.artTag;
      }
      if (pipeArchBox) pipeArchBox.hidden = st.kind !== 'asm';
      for (var ai = 0; ai < pipeArchBtns.length; ai++) {
        pipeArchBtns[ai].classList.toggle('active', pipeArchBtns[ai].getAttribute('data-arch') === curArch);
      }
      if (pipeView) {
        if (st.kind === 'source') {
          var rendered = renderCodeLines(st.text, null);
          pipeView.innerHTML = '<div class="pipe-src-grid"><div class="pipe-src-gutter" aria-hidden="true">' + rendered.gutterHtml + '</div><div class="pipe-src-code">' + rendered.highlightHtml + '</div></div>';
        } else if (st.kind === 'proof') {
          var pHtml = ['<div class="pipe-proof-list">'];
          for (var pi = 0; pi < st.proofs.length; pi++) {
            var pf = st.proofs[pi];
            pHtml.push('<div class="pipe-proof-item"><span class="pipe-proof-tag' + (pf.cls ? ' ' + pf.cls : '') + '">' + escHtml(pf.tag) + '</span><div class="pipe-proof-body">' + escHtml(pf.body) + '<span class="pipe-proof-sub">' + escHtml(pf.sub) + '</span></div></div>');
          }
          pHtml.push('</div>');
          pipeView.innerHTML = pHtml.join('');
        } else if (st.kind === 'lir') {
          pipeView.innerHTML = renderInspectLines(st.text, 'lir');
        } else if (st.kind === 'asm') {
          pipeView.innerHTML = renderInspectLines(curArch === 'x64' ? st.x64 : st.arm64, 'asm');
        }
        pipeView.scrollTop = 0;
      }
      if (pipePrev) pipePrev.disabled = idx === 0;
      if (pipeNext) pipeNext.disabled = idx === PIPE_STAGES.length - 1;
      renderPipeTrace();
    }

    for (var ni = 0; ni < pipeNodes.length; ni++) {
      pipeNodes[ni].addEventListener('click', function () {
        selectStage(parseInt(this.getAttribute('data-stage'), 10));
      });
      pipeNodes[ni].addEventListener('keydown', function (ev) {
        var cur = parseInt(this.getAttribute('data-stage'), 10);
        if (ev.key === 'ArrowRight' && cur < PIPE_STAGES.length - 1) {
          ev.preventDefault();
          selectStage(cur + 1);
          pipeNodes[cur + 1].focus();
        } else if (ev.key === 'ArrowLeft' && cur > 0) {
          ev.preventDefault();
          selectStage(cur - 1);
          pipeNodes[cur - 1].focus();
        }
      });
    }
    for (var bi = 0; bi < pipeArchBtns.length; bi++) {
      pipeArchBtns[bi].addEventListener('click', function () {
        curArch = this.getAttribute('data-arch') || 'arm64';
        selectStage(curStage);
      });
    }
    if (pipePrev) pipePrev.addEventListener('click', function () { selectStage(curStage - 1); });
    if (pipeNext) pipeNext.addEventListener('click', function () { selectStage(curStage + 1); });
    if (pipePlay) {
      pipePlay.addEventListener('click', function () {
        try { sessionStorage.setItem('sc_play_snippet', PIPE_SRC); } catch (_) {}
      });
    }
    selectStage(0);
  }

  // Compare page column spotlight filter.
  var cmpTable = document.getElementById('sc-cmp-table');
  if (cmpTable) {
    var cmpBtns = document.querySelectorAll('[data-cmp-focus]');
    var cmpCells = cmpTable.querySelectorAll('[data-cmp-col]');
    for (var ci = 0; ci < cmpBtns.length; ci++) {
      cmpBtns[ci].addEventListener('click', function () {
        var target = this.getAttribute('data-cmp-focus') || 'all';
        for (var j = 0; j < cmpBtns.length; j++) cmpBtns[j].classList.toggle('active', cmpBtns[j] === this);
        for (var k = 0; k < cmpCells.length; k++) {
          var col = cmpCells[k].getAttribute('data-cmp-col');
          cmpCells[k].classList.toggle('cmp-dim', target !== 'all' && col !== target);
          cmpCells[k].classList.toggle('cmp-focus', target !== 'all' && col === target);
        }
      });
    }
  }

  // Host target + architecture detection for main hero and install page.
  var heroInstall = document.getElementById('sc-hero-install');
  var instQuickH = document.getElementById('inst-quick-h');
  if (heroInstall || instQuickH) {
    var HOST_TARGETS = {
      'macos-arm64': {
        shortLabel: 'macOS ARM64',
        pill: 'Detected: macOS ARM64',
        cmdLabel: 'macOS (Apple Silicon \u00b7 arm64) \u00b7 Shell installer',
        cmd: 'curl -fsSL https://antoinebastide47.github.io/super-c/install.sh | sh\nexport PATH="$HOME/.super-c/bin:$PATH"\nsuper-c new hello && cd hello && super-c run',
        note: 'Installs the latest macOS ARM64 release binary plus std/, ffi/, and prebuilt std proof caches into ~/.super-c, updates PATH, and runs your first project.',
        archive: 'super-c-macos-arm64.tar.gz',
        url: 'https://github.com/AntoineBastide47/super-c/releases/latest/download/super-c-macos-arm64.tar.gz'
      },
      'linux-x86_64': {
        shortLabel: 'Linux x86-64',
        pill: 'Detected: Linux x86-64',
        cmdLabel: 'Linux (x86_64) \u00b7 Shell installer',
        cmd: 'curl -fsSL https://antoinebastide47.github.io/super-c/install.sh | sh\nexport PATH="$HOME/.super-c/bin:$PATH"\nsuper-c new hello && cd hello && super-c run',
        note: 'Installs the latest Linux x86-64 release binary plus std/, ffi/, and prebuilt std proof caches into ~/.super-c, updates PATH, and runs your first project.',
        archive: 'super-c-linux-x86_64.tar.gz',
        url: 'https://github.com/AntoineBastide47/super-c/releases/latest/download/super-c-linux-x86_64.tar.gz'
      },
      'linux-aarch64': {
        shortLabel: 'Linux ARM64',
        pill: 'Detected: Linux ARM64',
        cmdLabel: 'Linux (aarch64) \u00b7 Shell installer',
        cmd: 'curl -fsSL https://antoinebastide47.github.io/super-c/install.sh | sh\nexport PATH="$HOME/.super-c/bin:$PATH"\nsuper-c new hello && cd hello && super-c run',
        note: 'Installs the latest Linux ARM64 release binary plus std/, ffi/, and prebuilt std proof caches into ~/.super-c, updates PATH, and runs your first project.',
        archive: 'super-c-linux-aarch64.tar.gz',
        url: 'https://github.com/AntoineBastide47/super-c/releases/latest/download/super-c-linux-aarch64.tar.gz'
      },
      'windows-x86_64': {
        shortLabel: 'Windows x86-64',
        pill: 'Detected: Windows x86-64',
        cmdLabel: 'Windows (x86_64) \u00b7 PowerShell download & unpack',
        cmd: 'irm https://github.com/AntoineBastide47/super-c/releases/latest/download/super-c-windows-x86_64.zip -OutFile super-c.zip; Expand-Archive super-c.zip -DestinationPath "$HOME\\.super-c" -Force\n$env:PATH = "$HOME\\.super-c\\super-c-windows-x86_64;$env:PATH"\nsuper-c new hello; cd hello; super-c run',
        note: 'Downloads and unpacks the Windows x86-64 release archive into %USERPROFILE%\\.super-c, adds it to PATH for the current shell, and runs your first project.',
        archive: 'super-c-windows-x86_64.zip',
        url: 'https://github.com/AntoineBastide47/super-c/releases/latest/download/super-c-windows-x86_64.zip'
      }
    };

    function detectMacGpuArch() {
      try {
        var c = document.createElement('canvas');
        var gl = c.getContext('webgl') || c.getContext('experimental-webgl');
        if (!gl) return '';
        var ext = gl.getExtension('WEBGL_debug_renderer_info');
        var r = ext ? String(gl.getParameter(ext.UNMASKED_RENDERER_WEBGL) || '') : String(gl.getParameter(gl.RENDERER) || '');
        if (/apple\s*(m\d|gpu)/i.test(r)) return 'arm';
        if (/intel|amd|radeon|nvidia/i.test(r)) return 'x86';
      } catch (_) {}
      return '';
    }

    function resolveHostKey(osRaw, archRaw, uaRaw, allowWebgl) {
      var ua = String(uaRaw || '');
      var osS = String(osRaw || '');
      var archS = String(archRaw || '');
      if (/android|iphone|ipad|ipod/i.test(ua)) return '';
      var isIpadDesktop = /mac/i.test(osS || ua) && typeof navigator !== 'undefined' && navigator.maxTouchPoints > 1;
      if (isIpadDesktop) return '';
      var os = '';
      if (/mac/i.test(osS) || /macintosh|mac os x/i.test(ua)) os = 'macos';
      else if (/win/i.test(osS) || /windows/i.test(ua)) os = 'windows';
      else if (/linux/i.test(osS) || /linux/i.test(ua)) os = 'linux';
      if (!os) return '';

      var arch = '';
      if (/arm|aarch64/i.test(archS)) arch = 'arm';
      else if (/x86|x64|amd64|win64|wow64/i.test(archS)) arch = 'x86';
      if (!arch) {
        if (/aarch64|arm64/i.test(ua)) arch = 'arm';
        else if (/x86_64|x64|amd64|win64|wow64/i.test(ua)) arch = 'x86';
      }
      if (os === 'macos' && !arch && allowWebgl) arch = detectMacGpuArch();
      if (os === 'macos') return arch === 'arm' ? 'macos-arm64' : '';
      if (os === 'linux') return arch === 'arm' ? 'linux-aarch64' : (arch === 'x86' ? 'linux-x86_64' : '');
      if (os === 'windows') return arch === 'x86' ? 'windows-x86_64' : '';
      return '';
    }

    function applyHostTarget(key) {
      var info = key ? HOST_TARGETS[key] : null;
      if (!info) return;
      if (heroInstall) heroInstall.textContent = 'Install for ' + info.shortLabel;
      if (instQuickH) instQuickH.textContent = 'Install for ' + info.shortLabel;
      var pill = document.getElementById('inst-detected-pill');
      if (pill) {
        pill.textContent = info.pill;
        pill.hidden = false;
      }
      var direct = document.getElementById('inst-direct-link');
      if (direct) {
        direct.setAttribute('href', info.url);
        direct.textContent = 'Download ' + info.archive + ' \u2193';
        direct.hidden = false;
      }
      var note = document.getElementById('inst-quick-note');
      if (note) note.textContent = info.note;
      var lbl = document.getElementById('inst-cmd-label');
      if (lbl) lbl.textContent = info.cmdLabel;
      var codeEl = document.getElementById('inst-cmd-code');
      if (codeEl) codeEl.textContent = info.cmd;
      var copyBtn = document.getElementById('inst-cmd-copy');
      if (copyBtn) copyBtn.setAttribute('data-copy-text', info.cmd);
      var rows = document.querySelectorAll('tr[data-target-id]');
      for (var ri = 0; ri < rows.length; ri++) {
        var isMatch = rows[ri].getAttribute('data-target-id') === key;
        rows[ri].classList.toggle('inst-row-match', isMatch);
        var oldBadge = rows[ri].querySelector('.inst-host-badge');
        if (oldBadge && !isMatch) oldBadge.parentNode.removeChild(oldBadge);
        if (isMatch && !oldBadge) {
          var th = rows[ri].querySelector('th');
          if (th) {
            var b = document.createElement('span');
            b.className = 'status-pill ok inst-host-badge';
            b.textContent = 'Detected';
            th.appendChild(b);
          }
        }
      }
    }

    if (hostKeyResolved) {
      if (cachedHostKey) applyHostTarget(cachedHostKey);
    } else {
      var navUa = (typeof navigator !== 'undefined' && navigator.userAgent) ? navigator.userAgent : '';
      var navPlat = (typeof navigator !== 'undefined' && navigator.platform) ? navigator.platform : '';
      var uadPlat = (typeof navigator !== 'undefined' && navigator.userAgentData && navigator.userAgentData.platform) ? navigator.userAgentData.platform : '';
      var syncKey = resolveHostKey(uadPlat || navPlat, navPlat, navUa, false);
      if (syncKey) {
        cachedHostKey = syncKey;
        hostKeyResolved = true;
        applyHostTarget(syncKey);
      } else if (typeof navigator !== 'undefined' && navigator.userAgentData && navigator.userAgentData.getHighEntropyValues) {
        navigator.userAgentData.getHighEntropyValues(['architecture', 'platform']).then(function (vals) {
          var hiKey = resolveHostKey(vals.platform || uadPlat || navPlat, vals.architecture || '', navUa, false);
          if (!hiKey) hiKey = resolveHostKey(vals.platform || uadPlat || navPlat, vals.architecture || '', navUa, true);
          cachedHostKey = hiKey;
          hostKeyResolved = true;
          if (hiKey) applyHostTarget(hiKey);
        }, function () {
          setTimeout(function () {
            cachedHostKey = resolveHostKey(uadPlat || navPlat, navPlat, navUa, true);
            hostKeyResolved = true;
            if (cachedHostKey) applyHostTarget(cachedHostKey);
          }, 0);
        });
      } else {
        setTimeout(function () {
          cachedHostKey = resolveHostKey(uadPlat || navPlat, navPlat, navUa, true);
          hostKeyResolved = true;
          if (cachedHostKey) applyHostTarget(cachedHostKey);
        }, 0);
      }
    }
  }

  // Install / Benchmarks one-click copy buttons.
  var instCopyBtns = document.querySelectorAll('.inst-copy-btn[data-copy-text]');
  for (var ic = 0; ic < instCopyBtns.length; ic++) {
    instCopyBtns[ic].addEventListener('click', function () {
      var btn = this;
      var txt = btn.getAttribute('data-copy-text') || '';
      if (!txt) return;
      var finish = function () {
        btn.textContent = 'Copied';
        setTimeout(function () { btn.textContent = 'Copy'; }, 1400);
      };
      if (navigator && navigator.clipboard && navigator.clipboard.writeText) {
        navigator.clipboard.writeText(txt).then(finish, function () {});
      } else {
        try {
          var ta = document.createElement('textarea');
          ta.value = txt;
          ta.style.position = 'fixed';
          ta.style.opacity = '0';
          document.body.appendChild(ta);
          ta.select();
          document.execCommand('copy');
          document.body.removeChild(ta);
          finish();
        } catch (_) {}
      }
    });
  }

  // Pre-warm the WebAssembly playground once per tab session. With soft navigation keeping
  // this window alive, the SharedWorker (or fallback Worker) stays warm across every page.
  if (window.location.protocol !== 'file:' && !isPlayPage && !snippetReady && (!prewarmTriggered || snippetCount > 0)) {
    prewarmTriggered = true;
    var hasSnippetsToColor = snippetCount > 0;
    var scheduleWarm = hasSnippetsToColor
      ? function (fn) {
          if (window.requestAnimationFrame) {
            window.requestAnimationFrame(function () { setTimeout(fn, 0); });
          } else {
            setTimeout(fn, 0);
          }
        }
      : (window.requestIdleCallback
          ? function (fn) { window.requestIdleCallback(fn, { timeout: 2500 }); }
          : function (fn) { setTimeout(fn, 1200); });
    scheduleWarm(function () {
      fetchPlayManifest().then(function (man) {
        if (!man || !man.bundled || !man.worker) return;
        var wurl = root + man.worker;
        var pUa = (navigator && navigator.userAgent) ? String(navigator.userAgent).toLowerCase() : '';
        var pPlat = (navigator && navigator.userAgentData && navigator.userAgentData.platform)
          ? String(navigator.userAgentData.platform).toLowerCase()
          : ((navigator && navigator.platform) ? String(navigator.platform).toLowerCase() : '');
        var pTarget = (pPlat.indexOf('mac') >= 0 || /macintosh|mac os x|iphone|ipad|ipod/.test(pUa)) ? 'macos'
          : ((pPlat.indexOf('win') >= 0 || /windows/.test(pUa)) ? 'windows' : 'linux');
        var pArch = pTarget === 'macos' ? 'aarch64'
          : (pTarget === 'windows' ? 'x86_64'
            : ((/aarch64|arm64|armv8|armv9/.test(pUa) || /aarch64|arm64|arm/.test(pPlat)) ? 'aarch64' : 'x86_64'));
        var msg = { type: 'prewarm', baseUrl: '', target: pTarget, arch: pArch };
        try {
          var port = connectSnippetPort(wurl);
          port.postMessage(msg);
        } catch (_) {}
      }).catch(function () {});
    });
  }
  }

  function initPage() {
    root = document.body.getAttribute('data-root') || '';
    isPlayPage = !!document.querySelector('.play-shell');
    initChromeAndSearch();
    initPageContent();
  }

  // Same-origin soft navigation: keeps this window, SharedWorker/Worker, search index,
  // and page cache alive across bench -> book -> play -> search -> mod navigations.
  var pageCache = new Map();
  var inflightPages = {};
  var PAGE_CACHE_MAX = 32;
  var navSeq = 0;
  var playScriptPromise = null;
  var currentNavKey = window.location.pathname + window.location.search;

  function canSoftNav(url) {
    if (window.location.protocol !== 'http:' && window.location.protocol !== 'https:') return false;
    if (url.origin !== window.location.origin) return false;
    var p = url.pathname || '';
    return p.slice(-5) === '.html' || p.slice(-1) === '/';
  }

  function pageCacheKey(url) {
    return url.pathname + url.search;
  }

  function fetchPageHtml(url) {
    var key = pageCacheKey(url);
    if (pageCache.has(key)) return Promise.resolve(pageCache.get(key));
    if (inflightPages[key]) return inflightPages[key];
    var p = fetch(url.href, { credentials: 'same-origin' }).then(function (r) {
      if (!r.ok) throw new Error('HTTP ' + r.status);
      return r.text();
    }).then(function (html) {
      delete inflightPages[key];
      if (pageCache.size >= PAGE_CACHE_MAX) {
        var firstKey = pageCache.keys().next().value;
        if (firstKey !== undefined) pageCache.delete(firstKey);
      }
      pageCache.set(key, html);
      return html;
    }, function (err) {
      delete inflightPages[key];
      throw err;
    });
    inflightPages[key] = p;
    return p;
  }

  function ensurePlayScript(parsedDoc, baseUrl) {
    if (typeof window.__scMountPlay === 'function') return Promise.resolve();
    if (playScriptPromise) return playScriptPromise;
    var sc = parsedDoc.querySelector('script[src*="play.js"]');
    var rawSrc = sc ? sc.getAttribute('src') : 'play.js';
    var absSrc = new URL(rawSrc, baseUrl.href).href;
    playScriptPromise = new Promise(function (resolve, reject) {
      var el = document.createElement('script');
      el.src = absSrc;
      el.onload = function () { resolve(); };
      el.onerror = function (err) { playScriptPromise = null; reject(err); };
      document.body.appendChild(el);
    });
    return playScriptPromise;
  }

  function teardownPage() {
    closeCmd();
    if (activeDrawer) {
      activeDrawer.classList.remove('open');
      if (activeDrawerBackdrop) activeDrawerBackdrop.hidden = true;
    }
    if (activeLspObserver) {
      try { activeLspObserver.disconnect(); } catch (_) {}
      activeLspObserver = null;
    }
    snippetLspQueue = [];
    snippetLspPending = {};
    snippetLspBusy = false;
    snippetPending = {};
    snippetExecActive = 0;
    if (typeof window.__scUnmountPlay === 'function') {
      try { window.__scUnmountPlay(); } catch (_) {}
    }
  }

  function instantScrollTo(y) {
    try {
      window.scrollTo({ top: y, left: 0, behavior: 'instant' });
    } catch (_) {
      window.scrollTo(0, y);
    }
  }

  function scrollToHashOrTop(hash, mode, restoreY) {
    if (hash && hash.length > 1) {
      var id = hash.slice(1);
      try { id = decodeURIComponent(id); } catch (_) {}
      var tgt = document.getElementById(id);
      if (tgt && tgt.scrollIntoView) {
        tgt.scrollIntoView({ behavior: 'instant' });
        return;
      }
    }
    if (mode === 'pop' && typeof restoreY === 'number') {
      instantScrollTo(restoreY);
    } else {
      instantScrollTo(0);
    }
  }

  function softNavigate(rawHref, mode, restoreScrollY) {
    var targetUrl;
    try { targetUrl = new URL(rawHref, window.location.href); } catch (_) {
      window.location.href = rawHref;
      return;
    }
    if (!canSoftNav(targetUrl)) {
      window.location.href = targetUrl.href;
      return;
    }
    var nextKey = pageCacheKey(targetUrl);
    if (nextKey === currentNavKey) {
      if (mode === 'push' && targetUrl.hash !== window.location.hash) {
        history.pushState({ scSoftNav: true, scrollY: window.scrollY || 0 }, '', targetUrl.href);
      }
      if (targetUrl.hash) scrollToHashOrTop(targetUrl.hash, mode, restoreScrollY);
      return;
    }
    if (mode === 'push') {
      try {
        history.replaceState({ scSoftNav: true, scrollY: window.scrollY || 0 }, '');
      } catch (_) {}
    }
    var seq = ++navSeq;
    fetchPageHtml(targetUrl).then(function (html) {
      if (seq !== navSeq) return;
      var parsed = new DOMParser().parseFromString(html, 'text/html');
      if (!parsed || !parsed.body || !parsed.body.querySelector('header.mast')) {
        window.location.href = targetUrl.href;
        return;
      }
      teardownPage();
      if (mode === 'push') {
        history.pushState({ scSoftNav: true, scrollY: 0 }, '', targetUrl.href);
      }
      currentNavKey = nextKey;
      document.title = parsed.title || document.title;
      var nextRoot = parsed.body.getAttribute('data-root') || '';
      document.body.setAttribute('data-root', nextRoot);

      var cur = document.body.firstChild;
      while (cur) {
        var nxt = cur.nextSibling;
        if (cur !== cmdBackdrop && cur.nodeName !== 'SCRIPT') {
          document.body.removeChild(cur);
        }
        cur = nxt;
      }
      var incoming = parsed.body.firstChild;
      while (incoming) {
        var incNext = incoming.nextSibling;
        if (incoming.nodeName !== 'SCRIPT') {
          document.body.insertBefore(document.importNode(incoming, true), cmdBackdrop);
        }
        incoming = incNext;
      }

      initPage();
      if (isPlayPage) {
        if (typeof window.__scMountPlay === 'function') {
          window.__scMountPlay();
        } else {
          ensurePlayScript(parsed, targetUrl).then(function () {
            if (seq === navSeq && typeof window.__scMountPlay === 'function' && !window.__scPlayMounted) {
              window.__scMountPlay();
            }
          }).catch(function () {
            if (seq === navSeq) window.location.href = targetUrl.href;
          });
        }
      }
      scrollToHashOrTop(targetUrl.hash, mode, restoreScrollY);
    }).catch(function () {
      if (seq === navSeq) window.location.href = targetUrl.href;
    });
  }

  function navigateTo(rawHref) {
    softNavigate(rawHref, 'push', 0);
  }

  if (window.location.protocol === 'http:' || window.location.protocol === 'https:') {
    try {
      history.replaceState({ scSoftNav: true, scrollY: window.scrollY || 0 }, '');
    } catch (_) {}

    document.addEventListener('pointerdown', function (ev) {
      if (ev.button !== 0 || ev.metaKey || ev.ctrlKey || ev.shiftKey || ev.altKey) return;
      var a = ev.target && ev.target.closest ? ev.target.closest('a[href]') : null;
      if (!a || a.target && a.target !== '_self' || a.hasAttribute('download')) return;
      try {
        var u = new URL(a.href, window.location.href);
        if (canSoftNav(u) && pageCacheKey(u) !== currentNavKey) {
          fetchPageHtml(u).catch(function () {});
        }
      } catch (_) {}
    }, { passive: true });

    document.addEventListener('click', function (ev) {
      if (ev.defaultPrevented || ev.button !== 0 || ev.metaKey || ev.ctrlKey || ev.shiftKey || ev.altKey) return;
      var a = ev.target && ev.target.closest ? ev.target.closest('a[href]') : null;
      if (!a || (a.target && a.target !== '_self') || a.hasAttribute('download')) return;
      var raw = a.getAttribute('href') || '';
      if (!raw || raw.charAt(0) === '#' || raw.indexOf('javascript:') === 0 || raw.indexOf('mailto:') === 0) return;
      var u;
      try { u = new URL(a.href, window.location.href); } catch (_) { return; }
      if (!canSoftNav(u)) return;
      if (pageCacheKey(u) === currentNavKey) return;
      ev.preventDefault();
      softNavigate(u.href, 'push', 0);
    });

    window.addEventListener('popstate', function (ev) {
      var nextKey = window.location.pathname + window.location.search;
      if (nextKey === currentNavKey) return;
      var y = ev.state && typeof ev.state.scrollY === 'number' ? ev.state.scrollY : 0;
      softNavigate(window.location.href, 'pop', y);
    });
  }

  initPage();
})();
)";
}

fn render_doc_body_md(out: &mut String, doc: &ext::DocComment) {
    let raw = doc.raw.as_str();
    if raw.len() == 0 {
        return;
    }
    let mut i: usize = 0;
    let mut in_fence = false;
    let mut fence_ticks: usize = 0;
    let mut fence_idx: usize = 0;
    while i < raw.len() {
        let ls = i;
        while i < raw.len() && !is_eol(raw[i]) {
            i += 1;
        }
        let line = raw.slice(ls, i);
        let trimmed = line.trim();
        let ni = next_line(raw, i);
        if in_fence {
            if ext::is_fence_close(trimmed, fence_ticks) {
                in_fence = false;
                fence_ticks = 0;
            }
            i = ni;
            continue;
        }
        let open_ticks = ext::fence_open_ticks(trimmed);
        if open_ticks >= 3 {
            in_fence = true;
            fence_ticks = open_ticks;
            if fence_idx < doc.fences.len() {
                let fc = doc.fences.at(fence_idx);
                out.push_str("```");
                out.push_string(&fc.lang);
                out.push_byte(b'\n');
                out.push_string(&fc.display_code);
                out.push_str("```\n");
                fence_idx += 1;
            }
            i = ni;
            continue;
        }
        out.push_str(line);
        out.push_byte(b'\n');
        i = ni;
    }
    out.push_byte(b'\n');
}

fn render_contracts_md(out: &mut String, reqs: &Vector<String>, enss: &Vector<String>, invs: &Vector<String>) {
    for i in 0..reqs.len() {
        out.push_str("- **requires** `");
        out.push_string(reqs.at(i));
        out.push_str("`\n");
    }
    for i in 0..enss.len() {
        out.push_str("- **ensures** `");
        out.push_string(enss.at(i));
        out.push_str("`\n");
    }
    for i in 0..invs.len() {
        out.push_str("- **invariant** `");
        out.push_string(invs.at(i));
        out.push_str("`\n");
    }
    if reqs.len() != 0 || enss.len() != 0 || invs.len() != 0 {
        out.push_byte(b'\n');
    }
}

fn render_module_md(m: &model::DocModule) String {
    let mut out = String::with_capacity(4096);
    out.push_str("# Module `");
    if m.path.len() != 0 {
        out.push_string(&m.path);
    } else {
        out.push_str("root");
    }
    out.push_str("`\n\n");
    render_doc_body_md(&mut out, &m.doc);

    let titles = ["Structs", "Unions", "Enums", "Interfaces", "Functions", "Methods", "Type Aliases", "Constants"];
    let ka = [
        model::ITEM_STRUCT,
        model::ITEM_UNION,
        model::ITEM_ENUM,
        model::ITEM_INTERFACE,
        model::ITEM_FN,
        model::ITEM_METHOD,
        model::ITEM_TYPE,
        model::ITEM_CONST,
    ];
    let kb = [
        model::ITEM_STRUCT,
        model::ITEM_UNION,
        model::ITEM_ENUM,
        model::ITEM_INTERFACE,
        model::ITEM_FN,
        model::ITEM_METHOD,
        model::ITEM_TYPE,
        model::ITEM_STATIC,
    ];
    for g in 0..8usize {
        let mut any = false;
        for ii in 0..m.items.len() {
            let k = m.items.at(ii).kind;
            if k == ka[g] || k == kb[g] {
                any = true;
                break;
            }
        }
        if !any {
            continue;
        }
        out.push_str("## ");
        out.push_str(titles[g]);
        out.push_str("\n\n");
        for ii in 0..m.items.len() {
            let it = m.items.at(ii);
            if it.kind != ka[g] && it.kind != kb[g] {
                continue;
            }
            out.push_str("### `");
            out.push_string(&it.name);
            out.push_str("`\n\n```superc\n");
            out.push_string(&it.signature);
            out.push_str("\n```\n\n");
            render_contracts_md(&mut out, &it.requires, &it.ensures, &it.invariants);
            render_doc_body_md(&mut out, &it.doc);
            if it.fields.len() != 0 {
                out.push_str("**Fields:**\n\n");
                for fi in 0..it.fields.len() {
                    let f = it.fields.at(fi);
                    out.push_str("- `");
                    if f.vis.len() != 0 {
                        out.push_string(&f.vis);
                        out.push_byte(b' ');
                    }
                    out.push_string(&f.name);
                    out.push_str(": ");
                    out.push_string(&f.ty);
                    out.push_byte(b'`');
                    if f.doc.summary.len() != 0 {
                        out.push_str(" - ");
                        out.push_string(&f.doc.summary);
                    }
                    out.push_byte(b'\n');
                }
                out.push_byte(b'\n');
            }
            if it.variants.len() != 0 {
                out.push_str("**Variants:**\n\n");
                for vi in 0..it.variants.len() {
                    let v = it.variants.at(vi);
                    out.push_str("- `");
                    out.push_string(&v.name);
                    if v.payload.len() != 0 {
                        if v.struct_payload {
                            out.push_str(" { ");
                            out.push_string(&v.payload);
                            out.push_str(" }");
                        } else {
                            out.push_byte(b'(');
                            out.push_string(&v.payload);
                            out.push_byte(b')');
                        }
                    }
                    out.push_byte(b'`');
                    if v.doc.summary.len() != 0 {
                        out.push_str(" - ");
                        out.push_string(&v.doc.summary);
                    }
                    out.push_byte(b'\n');
                }
                out.push_byte(b'\n');
            }
            if it.methods.len() != 0 {
                out.push_str("**Methods:**\n\n");
                for j in 0..it.methods.len() {
                    let dm = it.methods.at(j);
                    out.push_str("#### `");
                    out.push_string(&dm.name);
                    out.push_str("`\n\n```superc\n");
                    out.push_string(&dm.signature);
                    out.push_str("\n```\n\n");
                    let no_inv = Vector::<String>::new();
                    render_contracts_md(&mut out, &dm.requires, &dm.ensures, &no_inv);
                    render_doc_body_md(&mut out, &dm.doc);
                }
            }
            if it.conformances.len() != 0 {
                out.push_str("**Conformances:**\n\n");
                for ci in 0..it.conformances.len() {
                    let cf = it.conformances.at(ci);
                    out.push_str("- `");
                    if cf.is_unsafe {
                        out.push_str("unsafe ");
                    }
                    out.push_str("extend ");
                    out.push_string(&cf.target);
                    out.push_str(" as ");
                    out.push_string(&cf.interface_name);
                    out.push_str("`\n");
                }
                out.push_byte(b'\n');
            }
        }
    }
    return out;
}

pub(package) fn render_markdown(site: &model::DocSite, out_dir: str) i32 {
    if pfs::mkdir_all(out_dir).is_err() {
        eprintln("doc: failed to create output directory '{}'", out_dir);
        return 1;
    }
    let mut idx = String::with_capacity(2048);
    idx.push_str("# ");
    idx.push_string(&site.name);
    if site.guides.len() != 0 {
        idx.push_str("\n\n## Guides\n\n");
        for gi in 0..site.guides.len() {
            let g = site.guides.at(gi);
            idx.push_str("- [");
            idx.push_string(&g.title);
            idx.push_str("](guides/");
            idx.push_string(&g.slug);
            idx.push_str(".md)");
            if g.summary.len() != 0 {
                idx.push_str(": ");
                idx.push_string(&g.summary);
            }
            idx.push_byte(b'\n');
        }
    }
    idx.push_str("\n\n## Modules\n\n");
    for mi in 0..site.modules.len() {
        let m = site.modules.at(mi);
        let mname = if m.path.len() != 0 {
            m.path.as_str()
        } else {
            "root"
        };
        idx.push_str("- [`");
        idx.push_str(mname);
        idx.push_str("`](mod/");
        idx.push_string(&m.slug);
        idx.push_str(".md)");
        if m.doc.summary.len() != 0 {
            idx.push_str(": ");
            idx.push_string(&m.doc.summary);
        }
        idx.push_byte(b'\n');
    }
    let idx_path = join_path(out_dir, "index.md");
    if !write_out(&idx_path, &idx) {
        return 1;
    }
    if site.guides.len() != 0 {
        let gdir = join_path(out_dir, "guides");
        if pfs::mkdir_all(&gdir).is_err() {
            eprintln("doc: failed to create output directory '{}'", &gdir);
            return 1;
        }
        for gi in 0..site.guides.len() {
            let g = site.guides.at(gi);
            let mut rel = String::from_str("guides/");
            rel.push_string(&g.slug);
            rel.push_str(".md");
            let p = join_path(out_dir, &rel);
            if !write_out(&p, &g.raw) {
                return 1;
            }
        }
    }
    for mi in 0..site.modules.len() {
        let m = site.modules.at(mi);
        let md = render_module_md(m);
        let mut rel = String::from_str("mod/");
        rel.push_string(&m.slug);
        rel.push_str(".md");
        let p = join_path(out_dir, &rel);
        if !write_out(&p, &md) {
            return 1;
        }
    }
    return 0;
}

pub(package) fn render_llms_txt(site: &model::DocSite, out_dir: str) i32 {
    if pfs::mkdir_all(out_dir).is_err() {
        eprintln("doc: failed to create output directory '{}'", out_dir);
        return 1;
    }
    let mut out = String::with_capacity(4096);
    out.push_str("# ");
    out.push_string(&site.name);
    out.push_str("\n\n> API documentation index (");
    if site.guides.len() != 0 {
        out.push_u64(site.guides.len() as u64);
        out.push_str(" guides, ");
    }
    out.push_u64(site.modules.len() as u64);
    out.push_str(" modules, ");
    out.push_u64(site.symbols.len() as u64);
    out.push_str(" symbols).\n");

    if site.guides.len() != 0 {
        out.push_str("\n## Guides\n\n");
        for gi in 0..site.guides.len() {
            let g = site.guides.at(gi);
            out.push_str("- [");
            out.push_string(&g.title);
            out.push_str("](");
            out.push_string(&g.page);
            out.push_byte(b')');
            if g.summary.len() != 0 {
                out.push_str(": ");
                out.push_string(&g.summary);
            }
            out.push_byte(b'\n');
        }
    }

    out.push_str("\n## Modules\n\n");

    for mi in 0..site.modules.len() {
        let m = site.modules.at(mi);
        let mname = if m.path.len() != 0 {
            m.path.as_str()
        } else {
            "root"
        };
        out.push_str("- [");
        out.push_str(mname);
        out.push_str("](");
        out.push_string(&m.page);
        out.push_byte(b')');
        if m.doc.summary.len() != 0 {
            out.push_str(": ");
            out.push_string(&m.doc.summary);
        }
        out.push_byte(b'\n');
    }

    for mi in 0..site.modules.len() {
        let m = site.modules.at(mi);
        let mname = if m.path.len() != 0 {
            m.path.as_str()
        } else {
            "root"
        };
        out.push_str("\n## ");
        out.push_str(mname);
        out.push_byte(b'\n');
        if m.doc.summary.len() != 0 {
            out.push_byte(b'\n');
            out.push_string(&m.doc.summary);
            out.push_byte(b'\n');
        }
        for ii in 0..m.items.len() {
            let it = m.items.at(ii);
            out.push_str("\n- `");
            out.push_string(&it.signature);
            out.push_byte(b'`');
            if it.doc.summary.len() != 0 {
                out.push_str(" - ");
                out.push_string(&it.doc.summary);
            }
            out.push_byte(b'\n');
            for r in 0..it.requires.len() {
                out.push_str("  - requires: `");
                out.push_string(it.requires.at(r));
                out.push_str("`\n");
            }
            for e in 0..it.ensures.len() {
                out.push_str("  - ensures: `");
                out.push_string(it.ensures.at(e));
                out.push_str("`\n");
            }
            for iv in 0..it.invariants.len() {
                out.push_str("  - invariant: `");
                out.push_string(it.invariants.at(iv));
                out.push_str("`\n");
            }
            for j in 0..it.methods.len() {
                let dm = it.methods.at(j);
                out.push_str("  - `");
                out.push_string(&dm.signature);
                out.push_byte(b'`');
                if dm.doc.summary.len() != 0 {
                    out.push_str(" - ");
                    out.push_string(&dm.doc.summary);
                }
                out.push_byte(b'\n');
            }
            for ci in 0..it.conformances.len() {
                let cf = it.conformances.at(ci);
                out.push_str("  - conformance: `");
                if cf.is_unsafe {
                    out.push_str("unsafe ");
                }
                out.push_str("extend ");
                out.push_string(&cf.target);
                out.push_str(" as ");
                out.push_string(&cf.interface_name);
                out.push_str("`\n");
            }
        }
    }

    let p = join_path(out_dir, "llms.txt");
    if !write_out(&p, &out) {
        return 1;
    }
    return 0;
}

/// Write the static HTML site (and optional Markdown / `llms.txt`) into `out_dir`.
/// Errors: returns 1 on directory or file write error, 0 on success.
pub(package) fn write_site(site: &model::DocSite, out_dir: str, emit_markdown: bool, emit_llms: bool) i32 {
    return write_site_with_opts(site, out_dir, emit_markdown, emit_llms, "", "", 1);
}

/// Write the static HTML site, search page, Wasm playground, optional Markdown /
/// `llms.txt`, and optional staged `super-c.wasm` + `std-bundle.json` into `out_dir`.
/// Errors: returns 1 on directory, bundle, or file write error, 0 on success.
pub(package) fn write_site_with_opts(
    site: &model::DocSite,
    out_dir: str,
    emit_markdown: bool,
    emit_llms: bool,
    wasm_path: str,
    std_dir: str,
    jobs: u32,
) i32 {
    if pfs::mkdir_all(out_dir).is_err() {
        eprintln("doc: failed to create output directory '{}'", out_dir);
        return 1;
    }
    let has_wasm = wasm_path.len() != 0;
    let is_superc = site.name.as_str() == "Super-C";
    let trees = build_mod_trees(site);
    let idx_html = render_index_html(site, &trees);
    let idx_path = join_path(out_dir, "index.html");
    if !write_out(&idx_path, &idx_html) {
        return 1;
    }
    if is_superc {
        let cmp_html = render_compare_page_html(site);
        let cmp_path = join_path(out_dir, "compare.html");
        if !write_out(&cmp_path, &cmp_html) {
            return 1;
        }
        let inst_html = render_install_page_html(site);
        let inst_path = join_path(out_dir, "install.html");
        if !write_out(&inst_path, &inst_html) {
            return 1;
        }
        let bench_html = render_benchmarks_page_html(site);
        let bench_path = join_path(out_dir, "benchmarks.html");
        if !write_out(&bench_path, &bench_html) {
            return 1;
        }
        let stat_html = render_status_page_html(site);
        let stat_path = join_path(out_dir, "status.html");
        if !write_out(&stat_path, &stat_html) {
            return 1;
        }
        let sm_xml = render_sitemap_xml(site);
        let sm_path = join_path(out_dir, "sitemap.xml");
        if !write_out(&sm_path, &sm_xml) {
            return 1;
        }
        let rb_path = join_path(out_dir, "robots.txt");
        if !write_out(&rb_path, render_robots_txt()) {
            return 1;
        }
        if let Some(inst_sh) = loader::read_file("install.sh") {
            let inst_sh_path = join_path(out_dir, "install.sh");
            if !write_out(&inst_sh_path, &inst_sh) {
                return 1;
            }
        }
    }
    let search_html = render_search_page_html(site);
    let search_path = join_path(out_dir, "search.html");
    if !write_out(&search_path, &search_html) {
        return 1;
    }
    let mut worker_url = String::new();
    if has_wasm {
        let (rc, wurl) = play::stage_wasm_bundle(out_dir, wasm_path, std_dir, jobs);
        if rc != 0 {
            return 1;
        }
        worker_url = wurl;
    }
    let play_html = render_play_page_html(site, has_wasm, &worker_url);
    let play_path = join_path(out_dir, "play.html");
    if !write_out(&play_path, &play_html) {
        return 1;
    }
    let play_js_path = join_path(out_dir, "play.js");
    if !write_out(&play_js_path, play::play_js()) {
        return 1;
    }
    let worker_js_path = join_path(out_dir, "play-worker.js");
    if !write_out(&worker_js_path, play::play_worker_js()) {
        return 1;
    }
    let css_path = join_path(out_dir, "style.css");
    if !write_out(&css_path, style_css()) {
        return 1;
    }
    let js_path = join_path(out_dir, "search.js");
    if !write_out(&js_path, search_js()) {
        return 1;
    }
    let sjson = render_search_index_json(site);
    let sjson_path = join_path(out_dir, "search-index.json");
    if !write_out(&sjson_path, &sjson) {
        return 1;
    }
    let mut sjs = String::with_capacity(sjson.len() + 32);
    sjs.push_str("window.__SC_SEARCH_INDEX__=");
    sjs.push_string(&sjson);
    sjs.push_str(";\n");
    let sjs_path = join_path(out_dir, "search-index.js");
    if !write_out(&sjs_path, &sjs) {
        return 1;
    }
    if site.guides.len() != 0 {
        let gdir = join_path(out_dir, "guides");
        if pfs::mkdir_all(&gdir).is_err() {
            eprintln("doc: failed to create output directory '{}'", &gdir);
            return 1;
        }
        for gi in 0..site.guides.len() {
            let ghtml = render_guide_html(site, &trees, gi, emit_markdown);
            let gp = join_path(out_dir, &site.guides.at(gi).page);
            if !write_out(&gp, &ghtml) {
                return 1;
            }
        }
    }
    for mi in 0..site.modules.len() {
        let mhtml = render_module_html(site, &trees, mi);
        let mp = join_path(out_dir, &site.modules.at(mi).page);
        if !write_out(&mp, &mhtml) {
            return 1;
        }
    }
    if emit_markdown && render_markdown(site, out_dir) != 0 {
        return 1;
    }
    if emit_llms && render_llms_txt(site, out_dir) != 0 {
        return 1;
    }
    return 0;
}
