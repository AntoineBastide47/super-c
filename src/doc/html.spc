// Static documentation renderer for `DocSite`: emits deterministic HTML/CSS/JS/JSON with strict
// HTML escaping, client-side fuzzy symbol search, resolved intra-doc links, and contract badges,
// plus optional plain Markdown and `llms.txt` exports.
import ast::ast as ast;
import doc::extract as ext;
import doc::model as model;
import std::platform::fs as pfs;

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
                out.push_str("<pre class=\"code-block\"");
                if fc.lang.len() != 0 {
                    out.push_str(" data-lang=\"");
                    push_html_esc(out, &fc.lang);
                    out.push_byte(b'"');
                }
                out.push_str("><code>");
                push_html_esc(out, &fc.display_code);
                out.push_str("</code></pre>\n");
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

fn render_html_head(out: &mut String, title: str, root_rel: str) {
    out.push_str("<!DOCTYPE html>\n<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\">\n");
    out.push_str("<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">\n");
    out.push_str("<title>");
    push_html_esc(out, title);
    out.push_str("</title>\n<link rel=\"stylesheet\" href=\"");
    out.push_str(root_rel);
    out.push_str("style.css\">\n</head>\n<body data-root=\"");
    out.push_str(root_rel);
    out.push_str("\">\n");
}

fn render_sidebar(
    out: &mut String,
    site: &model::DocSite,
    active_mod: str,
    active_guide: str,
    root_rel: str,
    m_opt: i64,
) {
    out.push_str("<aside class=\"sidebar\">\n<div class=\"brand\"><a href=\"");
    out.push_str(root_rel);
    out.push_str("index.html\">");
    push_html_esc(out, &site.name);
    out.push_str("</a></div>\n");
    out.push_str(
        "<div class=\"search-box\"><input id=\"doc-search\" type=\"search\" placeholder=\"Search symbols (/)\" autocomplete=\"off\" aria-label=\"Search documentation\"></div>\n",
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

    if site.guides.len() != 0 {
        out.push_str("<nav class=\"guide-tree\"><h4>Guides</h4><ul>\n");
        for gi in 0..site.guides.len() {
            let g = site.guides.at(gi);
            let active = active_guide.len() != 0 && g.slug.as_str() == active_guide;
            out.push_str("<li");
            if active {
                out.push_str(" class=\"active\"");
            }
            out.push_str("><a href=\"");
            out.push_str(root_rel);
            push_html_esc(out, &g.page);
            out.push_str("\">");
            push_html_esc(out, &g.title);
            out.push_str("</a></li>\n");
        }
        out.push_str("</ul></nav>\n");
    }

    out.push_str("<nav class=\"mod-tree\"><h4>Modules</h4><ul>\n");
    for mi in 0..site.modules.len() {
        let m = site.modules.at(mi);
        let active = active_mod.len() != 0 && m.path.as_str() == active_mod;
        out.push_str("<li");
        if active {
            out.push_str(" class=\"active\"");
        }
        out.push_str("><a href=\"");
        out.push_str(root_rel);
        push_html_esc(out, &m.page);
        out.push_str("\">");
        if m.path.len() != 0 {
            push_html_esc(out, &m.path);
        } else {
            out.push_str("root");
        }
        out.push_str("</a></li>\n");
    }
    out.push_str("</ul></nav>\n</aside>\n");
}

fn render_index_html(site: &model::DocSite) String {
    let mut out = String::with_capacity(4096);
    render_html_head(&mut out, &site.name, "");
    out.push_str("<div class=\"layout\">\n");
    render_sidebar(&mut out, site, "", "", "", -1);
    out.push_str("<main class=\"content\" id=\"top\">\n<header class=\"page-header\">\n<h1>");
    push_html_esc(&mut out, &site.name);
    out.push_str("</h1>\n<p class=\"subtitle\">");
    if site.guides.len() != 0 {
        out.push_u64(site.guides.len() as u64);
        out.push_str(" guides &middot; ");
    }
    out.push_u64(site.modules.len() as u64);
    out.push_str(" modules &middot; ");
    out.push_u64(site.symbols.len() as u64);
    out.push_str(" documented symbols</p>\n</header>\n");

    if site.guides.len() != 0 {
        out.push_str("<section class=\"guide-list\">\n<h2>Guides</h2>\n");
        out.push_str("<table class=\"dir-table\"><thead><tr><th>Guide</th><th>Summary</th></tr></thead><tbody>\n");
        for gi in 0..site.guides.len() {
            let g = site.guides.at(gi);
            out.push_str("<tr><td><a href=\"");
            push_html_esc(&mut out, &g.page);
            out.push_str("\">");
            push_html_esc(&mut out, &g.title);
            out.push_str("</a></td><td>");
            push_inline_md(&mut out, &g.summary, site, "");
            out.push_str("</td></tr>\n");
        }
        out.push_str("</tbody></table>\n</section>\n");
    }

    out.push_str("<section class=\"mod-list\">\n<h2>Modules</h2>\n");
    if site.modules.len() == 0 {
        out.push_str("<p class=\"muted\">No documented modules found.</p>\n");
    } else {
        out.push_str(
            "<table class=\"dir-table\"><thead><tr><th>Module</th><th>Items</th><th>Summary</th></tr></thead><tbody>\n",
        );
        for mi in 0..site.modules.len() {
            let m = site.modules.at(mi);
            out.push_str("<tr><td><a href=\"");
            push_html_esc(&mut out, &m.page);
            out.push_str("\"><code>");
            if m.path.len() != 0 {
                push_html_esc(&mut out, &m.path);
            } else {
                out.push_str("root");
            }
            out.push_str("</code></a></td><td>");
            out.push_u64(m.items.len() as u64);
            out.push_str("</td><td>");
            push_inline_md(&mut out, &m.doc.summary, site, "");
            out.push_str("</td></tr>\n");
        }
        out.push_str("</tbody></table>\n");
    }
    out.push_str("</section>\n</main>\n</div>\n<script src=\"search.js\"></script>\n</body>\n</html>\n");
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

fn render_module_html(site: &model::DocSite, mi: usize) String {
    let m = site.modules.at(mi);
    let mut title = String::from_str(
        if m.path.len() != 0 {
            m.path.as_str()
        } else {
            "root"
        },
    );
    title.push_str(" - ");
    title.push_string(&site.name);

    let mut out = String::with_capacity(8192);
    render_html_head(&mut out, &title, "../");
    out.push_str("<div class=\"layout\">\n");
    render_sidebar(&mut out, site, &m.path, "", "../", mi as i64);
    out.push_str("<main class=\"content\" id=\"top\">\n<header class=\"page-header\">\n");
    out.push_str("<div class=\"breadcrumb\"><a href=\"../index.html\">");
    push_html_esc(&mut out, &site.name);
    out.push_str("</a> / <span>");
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

    out.push_str("</main>\n</div>\n<script src=\"../search.js\"></script>\n</body>\n</html>\n");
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
                out.push_str("</code></pre>\n");
                in_fence = false;
                fence_ticks = 0;
            } else {
                push_html_esc(out, line);
                out.push_byte(b'\n');
            }
            i = ni;
            continue;
        }

        let open_ticks = ext::fence_open_ticks(trimmed);
        if open_ticks >= 3 {
            flush_guide_blocks(out, &mut in_p, &mut in_ul, &mut in_ol, &mut in_bq);
            let lang = fence_lang(trimmed.slice(open_ticks, trimmed.len()));
            out.push_str("<pre class=\"code-block\"");
            if lang.len() != 0 {
                out.push_str(" data-lang=\"");
                push_html_esc(out, lang);
                out.push_byte(b'"');
            }
            out.push_str("><code>");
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
                out.push_str("<table class=\"dir-table\"><thead><tr>");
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
                out.push_str("</tbody></table>\n");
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
        out.push_str("</code></pre>\n");
    }
    flush_guide_blocks(out, &mut in_p, &mut in_ul, &mut in_ol, &mut in_bq);
    out.push_str("</article>\n");
}

fn render_guide_html(site: &model::DocSite, gi: usize) String {
    let g = site.guides.at(gi);
    let mut title = g.title.clone();
    title.push_str(" - ");
    title.push_string(&site.name);

    let mut out = String::with_capacity(8192);
    render_html_head(&mut out, &title, "../");
    out.push_str("<div class=\"layout\">\n");
    render_sidebar(&mut out, site, "", &g.slug, "../", -1);
    out.push_str("<main class=\"content\" id=\"top\">\n<header class=\"page-header\">\n");
    out.push_str("<div class=\"breadcrumb\"><a href=\"../index.html\">");
    push_html_esc(&mut out, &site.name);
    out.push_str("</a> / <span>Guides</span> / <span>");
    push_html_esc(&mut out, &g.title);
    out.push_str("</span></div>\n<h1>");
    push_html_esc(&mut out, &g.title);
    out.push_str("</h1>\n<div class=\"src-loc\">");
    push_html_esc(&mut out, &g.rel_path);
    out.push_str("</div>\n</header>\n");

    render_guide_markdown_html(&mut out, g, site);

    out.push_str("</main>\n</div>\n<script src=\"../search.js\"></script>\n</body>\n</html>\n");
    return out;
}

fn render_search_index_json(site: &model::DocSite) String {
    let mut out = String::with_capacity(4096);
    out.push_byte(b'[');
    for i in 0..site.symbols.len() {
        if i != 0 {
            out.push_byte(b',');
        }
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
    out.push_str("]\n");
    return out;
}

const fn style_css() str<'static> {
    return M"(:root {
  --bg: #ffffff;
  --bg-alt: #f6f8fa;
  --bg-code: #f3f4f6;
  --fg: #1f2328;
  --fg-muted: #59636e;
  --border: #d1d9e0;
  --accent: #0969da;
  --req: #1a7f37;
  --ens: #0969da;
  --inv: #8250df;
  --warn: #9a6700;
  --danger: #cf222e;
  --radius: 6px;
  --font-sans: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, Helvetica, Arial, sans-serif;
  --font-mono: ui-monospace, SFMono-Regular, "SF Mono", Menlo, Consolas, monospace;
}
@media (prefers-color-scheme: dark) {
  :root {
    --bg: #0d1117;
    --bg-alt: #161b22;
    --bg-code: #1f242c;
    --fg: #e6edf3;
    --fg-muted: #8b949e;
    --border: #30363d;
    --accent: #58a6ff;
    --req: #3fb950;
    --ens: #58a6ff;
    --inv: #bc8cff;
    --warn: #d29922;
    --danger: #f85149;
  }
}
* { box-sizing: border-box; }
body { margin: 0; font-family: var(--font-sans); background: var(--bg); color: var(--fg); line-height: 1.6; }
a { color: var(--accent); text-decoration: none; }
a:hover { text-decoration: underline; }
code, pre { font-family: var(--font-mono); font-size: 0.9em; }
code { background: var(--bg-code); padding: 0.1em 0.35em; border-radius: 4px; }
pre { background: var(--bg-code); border: 1px solid var(--border); border-radius: var(--radius); padding: 0.75rem 1rem; overflow-x: auto; }
pre code { background: none; padding: 0; }
.layout { display: grid; grid-template-columns: 270px minmax(0, 1fr); min-height: 100vh; }
.sidebar { background: var(--bg-alt); border-right: 1px solid var(--border); padding: 1.25rem 1rem; position: sticky; top: 0; height: 100vh; overflow-y: auto; }
.brand { font-size: 1.15rem; font-weight: 700; margin-bottom: 0.85rem; }
.brand a { color: var(--fg); }
.search-box input { width: 100%; padding: 0.45rem 0.65rem; border: 1px solid var(--border); border-radius: var(--radius); background: var(--bg); color: var(--fg); font-size: 0.9rem; }
.search-results { margin-top: 0.5rem; border: 1px solid var(--border); border-radius: var(--radius); background: var(--bg); max-height: 50vh; overflow-y: auto; }
.search-hit { display: block; padding: 0.45rem 0.6rem; border-bottom: 1px solid var(--border); color: var(--fg); }
.search-hit:last-child { border-bottom: none; }
.search-hit:hover { background: var(--bg-alt); text-decoration: none; }
.search-hit-meta { font-size: 0.78rem; color: var(--fg-muted); }
.sidebar h4 { margin: 1.2rem 0 0.4rem; font-size: 0.78rem; text-transform: uppercase; letter-spacing: 0.04em; color: var(--fg-muted); }
.sidebar ul { list-style: none; padding: 0; margin: 0; }
.sidebar li { margin: 0.15rem 0; }
.sidebar li a { display: block; padding: 0.2rem 0.45rem; border-radius: 4px; color: var(--fg); font-size: 0.88rem; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
.sidebar li.active a, .sidebar li a:hover { background: var(--bg-code); color: var(--accent); text-decoration: none; }
.toc-kind { font-size: 0.72rem; color: var(--fg-muted); margin-right: 0.25rem; }
.content { padding: 2rem 2.5rem; max-width: 960px; width: 100%; }
.page-header { border-bottom: 1px solid var(--border); padding-bottom: 1rem; margin-bottom: 1.5rem; }
.page-header h1 { margin: 0.2rem 0 0.4rem; font-size: 1.85rem; }
.breadcrumb, .subtitle, .src-loc, .muted { color: var(--fg-muted); font-size: 0.85rem; }
.dir-table { width: 100%; border-collapse: collapse; }
.dir-table th, .dir-table td { text-align: left; padding: 0.6rem 0.75rem; border-bottom: 1px solid var(--border); vertical-align: top; }
.dir-table th { font-size: 0.8rem; text-transform: uppercase; color: var(--fg-muted); }
.item-group { margin: 2rem 0; }
.item-group > h2 { border-bottom: 1px solid var(--border); padding-bottom: 0.35rem; font-size: 1.3rem; }
.doc-item { border: 1px solid var(--border); border-radius: var(--radius); padding: 1rem 1.2rem; margin: 1rem 0; background: var(--bg); }
.item-header { display: flex; justify-content: space-between; align-items: baseline; gap: 0.75rem; flex-wrap: wrap; }
.item-title { display: flex; align-items: baseline; gap: 0.45rem; flex-wrap: wrap; }
.item-name { margin: 0; font-size: 1.12rem; font-family: var(--font-mono); }
.anchor-link { color: var(--fg-muted); font-weight: 600; }
.sig { margin: 0.65rem 0; }
.badge { display: inline-block; font-size: 0.72rem; font-weight: 600; padding: 0.1rem 0.45rem; border-radius: 999px; border: 1px solid var(--border); font-family: var(--font-mono); }
.badge-kind { background: var(--bg-alt); color: var(--fg); }
.badge-req { color: var(--req); border-color: var(--req); }
.badge-ens { color: var(--ens); border-color: var(--ens); }
.badge-inv { color: var(--inv); border-color: var(--inv); }
.badge-unsafe { color: var(--danger); border-color: var(--danger); }
.badge-const, .badge-sealed, .badge-default { color: var(--warn); border-color: var(--warn); }
.contracts { margin: 0.5rem 0 0.75rem; display: flex; flex-direction: column; gap: 0.3rem; }
.contract { display: flex; align-items: baseline; gap: 0.45rem; flex-wrap: wrap; }
.callout { border-left: 3px solid var(--accent); background: var(--bg-alt); padding: 0.5rem 0.8rem; border-radius: 0 var(--radius) var(--radius) 0; margin: 0.65rem 0; }
.callout-panics, .callout-safety { border-left-color: var(--danger); }
.callout-errors, .callout-ownership { border-left-color: var(--warn); }
.callout-complexity { border-left-color: var(--inv); }
.callout-label { font-weight: 700; margin-right: 0.25rem; }
.sub-section { margin-top: 1rem; }
.sub-section h4 { margin: 0.5rem 0; font-size: 0.92rem; text-transform: uppercase; letter-spacing: 0.03em; color: var(--fg-muted); }
.member-list { list-style: none; padding: 0; margin: 0; }
.member-list li { padding: 0.4rem 0; border-top: 1px solid var(--border); }
.method-item { border-top: 1px solid var(--border); padding: 0.7rem 0; }
.method-head { display: flex; align-items: baseline; gap: 0.5rem; flex-wrap: wrap; }
.method-head .sig { flex: 1; margin: 0; }
.conformance-item { border-top: 1px solid var(--border); padding: 0.65rem 0; }
.guide-list { margin-bottom: 2rem; }
.guide-body h2 { border-bottom: 1px solid var(--border); padding-bottom: 0.3rem; margin-top: 1.75rem; }
.guide-body h3, .guide-body h4 { margin-top: 1.35rem; }
.guide-body blockquote { border-left: 3px solid var(--border); margin: 0.85rem 0; padding: 0.25rem 0.9rem; color: var(--fg-muted); }
.guide-body hr { border: 0; border-top: 1px solid var(--border); margin: 1.5rem 0; }
.guide-body table { margin: 1rem 0; }
@media (max-width: 820px) {
  .layout { grid-template-columns: 1fr; }
  .sidebar { position: static; height: auto; border-right: none; border-bottom: 1px solid var(--border); }
  .content { padding: 1.25rem; }
}
)";
}

const fn search_js() str<'static> {
    return M"((function () {
  var input = document.getElementById('doc-search');
  var panel = document.getElementById('search-results');
  if (!input || !panel) return;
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
  function render(items) {
    panel.textContent = '';
    if (items.length === 0) { panel.hidden = true; return; }
    for (var i = 0; i < items.length; i++) {
      var e = items[i];
      var a = document.createElement('a');
      a.className = 'search-hit';
      a.href = root + e.url;
      var top = document.createElement('div');
      var code = document.createElement('code');
      code.textContent = e.name;
      top.appendChild(code);
      var meta = document.createElement('div');
      meta.className = 'search-hit-meta';
      meta.textContent = e.kind + (e.summary ? ' - ' + e.summary : '');
      a.appendChild(top);
      a.appendChild(meta);
      panel.appendChild(a);
    }
    panel.hidden = false;
  }
  input.addEventListener('input', function () {
    var q = input.value.trim().toLowerCase();
    if (!q) { panel.hidden = true; panel.textContent = ''; return; }
    loadIndex(function (data) {
      var hits = [];
      for (var i = 0; i < data.length; i++) {
        var sc = score(data[i], q);
        if (sc > 0) hits.push({ sc: sc, e: data[i] });
      }
      hits.sort(function (a, b) { return b.sc - a.sc || (a.e.name < b.e.name ? -1 : 1); });
      var out = [];
      for (var k = 0; k < hits.length && k < 25; k++) out.push(hits[k].e);
      render(out);
    });
  });
  document.addEventListener('keydown', function (ev) {
    if (ev.key === '/' && document.activeElement !== input && document.activeElement.tagName !== 'INPUT') {
      ev.preventDefault();
      input.focus();
    } else if (ev.key === 'Escape' && document.activeElement === input) {
      panel.hidden = true;
      input.blur();
    }
  });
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
    if pfs::mkdir_all(out_dir).is_err() {
        eprintln("doc: failed to create output directory '{}'", out_dir);
        return 1;
    }
    let idx_html = render_index_html(site);
    let idx_path = join_path(out_dir, "index.html");
    if !write_out(&idx_path, &idx_html) {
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
            let ghtml = render_guide_html(site, gi);
            let gp = join_path(out_dir, &site.guides.at(gi).page);
            if !write_out(&gp, &ghtml) {
                return 1;
            }
        }
    }
    for mi in 0..site.modules.len() {
        let mhtml = render_module_html(site, mi);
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
