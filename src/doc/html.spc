// Static documentation renderer for `DocSite`: emits deterministic HTML/CSS/JS/JSON with strict
// HTML escaping, client-side fuzzy symbol search, resolved intra-doc links, and contract badges,
// plus optional plain Markdown and `llms.txt` exports.
import ast::ast as ast;
import doc::extract as ext;
import doc::html_assets as *;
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
