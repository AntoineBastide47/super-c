// Static documentation renderer for `DocSite`: emits deterministic HTML/CSS/JS/JSON with strict
// HTML escaping, client-side fuzzy symbol search, resolved intra-doc links, and contract badges,
// plus optional plain Markdown and `llms.txt` exports.
import ast::ast as ast;
import doc::extract as ext;
import doc::model as model;
import doc::playground as play;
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
    out.push_str("<script src=\"");
    push_asset_url(out, root_rel, "search.js", ast::fnv(search_js()));
    out.push_str("\"></script>\n");
}

fn render_html_head(out: &mut String, title: str, root_rel: str) {
    out.push_str("<!DOCTYPE html>\n<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\">\n");
    out.push_str("<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">\n");
    out.push_str("<title>");
    push_html_esc(out, title);
    out.push_str("</title>\n<link rel=\"stylesheet\" href=\"");
    push_asset_url(out, root_rel, "style.css", ast::fnv(style_css()));
    out.push_str(
        "\">\n<script>(function(){try{var t=localStorage.getItem('sc_theme');if(t==='dark'||t==='light'){document.documentElement.setAttribute('data-theme',t);}}catch(_){}})();</script>\n</head>\n<body data-root=\"",
    );
    out.push_str(root_rel);
    out.push_str("\">\n");
}

fn render_masthead(out: &mut String, site: &model::DocSite, root_rel: str, active_nav: str) {
    out.push_str("<header class=\"mast\">\n<div class=\"mast-inner\">\n<a class=\"mast-brand\" href=\"");
    out.push_str(root_rel);
    out.push_str("index.html\">");
    push_html_esc(out, &site.name);
    out.push_str("</a>\n<nav class=\"mast-nav\" aria-label=\"Primary\">\n");
    if site.guides.len() != 0 {
        out.push_str("<a href=\"");
        out.push_str(root_rel);
        push_html_esc(out, &site.guides.at(0).page);
        out.push_str("\"");
        if active_nav == "guides" {
            out.push_str(" class=\"active\"");
        }
        out.push_str(">Guides</a>\n");
    }
    out.push_str("<a href=\"");
    out.push_str(root_rel);
    out.push_str("code.html\"");
    if active_nav == "code" {
        out.push_str(" class=\"active\"");
    }
    out.push_str(">Code</a>\n");
    out.push_str("<a href=\"");
    out.push_str(root_rel);
    out.push_str("play.html\"");
    if active_nav == "play" {
        out.push_str(" class=\"active\"");
    }
    out.push_str(">Play</a>\n");
    out.push_str("<a href=\"");
    out.push_str(root_rel);
    out.push_str("search.html\"");
    if active_nav == "search" {
        out.push_str(" class=\"active\"");
    }
    out.push_str(">Search</a>\n</nav>\n<div class=\"mast-actions\">\n");
    out.push_str(
        "<button id=\"cmd-open\" class=\"cmd-trigger\" type=\"button\" aria-label=\"Quick search\"><span>Search</span><kbd>&#8984;K</kbd></button>\n",
    );
    out.push_str(
        "<button id=\"theme-toggle\" class=\"theme-btn\" type=\"button\" title=\"Toggle theme\" aria-label=\"Toggle light or dark theme\">&#9680;</button>\n",
    );
    out.push_str("</div>\n</div>\n</header>\n");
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

fn render_sidebar(
    out: &mut String,
    site: &model::DocSite,
    tree: &Vector<ModTreeNode>,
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
            out.push_str("\"><span class=\"chap-num\">");
            push_chapter_num(out, gi);
            out.push_str("</span>");
            push_html_esc(out, &g.title);
            out.push_str("</a></li>\n");
        }
        out.push_str("</ul></nav>\n");
    }

    out.push_str("<nav class=\"mod-tree\"><div class=\"sidebar-head\"><h4>Modules</h4>");
    if tree_has_folders(tree, 0) {
        out.push_str(
            "<div class=\"tree-actions\"><button type=\"button\" class=\"tree-act-btn\" data-tree-toggle=\"open\" data-tree-target=\".mod-tree\" title=\"Expand all\" aria-label=\"Expand all modules\">+</button><button type=\"button\" class=\"tree-act-btn\" data-tree-toggle=\"close\" data-tree-target=\".mod-tree\" title=\"Collapse all\" aria-label=\"Collapse all modules\">&minus;</button></div>",
        );
    }
    out.push_str("</div><ul class=\"tree-list\">\n");
    render_sidebar_tree_nodes(out, site, tree, 0, active_mod, root_rel, site.modules.len() <= 12, 0);
    out.push_str("</ul></nav>\n</aside>\n");
}

fn render_index_html(site: &model::DocSite, tree: &Vector<ModTreeNode>) String {
    let mut out = String::with_capacity(6144);
    render_html_head(&mut out, &site.name, "");
    render_masthead(&mut out, site, "", "home");
    out.push_str("<div class=\"layout\">\n");
    render_sidebar(&mut out, site, tree, "", "", "", -1);
    out.push_str("<main class=\"content landing\" id=\"top\">\n<section class=\"hero\">\n<div class=\"hero-eyebrow\">");
    if site.guides.len() != 0 {
        out.push_u64(site.guides.len() as u64);
        out.push_str(" guides &middot; ");
    }
    out.push_u64(site.modules.len() as u64);
    out.push_str(" modules &middot; ");
    out.push_u64(site.symbols.len() as u64);
    out.push_str(" documented symbols</div>\n<h1>");
    push_html_esc(&mut out, &site.name);
    out.push_str(
        "</h1>\n<p class=\"hero-lead\">Guides, API reference, and a zero-server WebAssembly playground generated directly from source.</p>\n<div class=\"hero-actions\">\n",
    );
    if site.guides.len() != 0 {
        out.push_str("<a class=\"btn btn-primary\" href=\"");
        push_html_esc(&mut out, &site.guides.at(0).page);
        out.push_str("\">Read the Guides &rarr;</a>\n");
    }
    out.push_str("<a class=\"btn\" href=\"code.html\">Browse Code</a>\n");
    out.push_str("<a class=\"btn\" href=\"play.html\">Try in Browser</a>\n");
    out.push_str("</div>\n</section>\n");

    if site.guides.len() != 0 {
        out.push_str("<section class=\"guide-list\">\n<div class=\"section-head\"><h2>Guides</h2></div>\n");
        out.push_str("<div class=\"chapter-grid\">\n");
        for gi in 0..site.guides.len() {
            let g = site.guides.at(gi);
            out.push_str("<a class=\"chapter-card\" href=\"");
            push_html_esc(&mut out, &g.page);
            out.push_str("\"><div class=\"chapter-card-num\">");
            push_chapter_num(&mut out, gi);
            out.push_str("</div><div class=\"chapter-card-title\">");
            push_html_esc(&mut out, &g.title);
            out.push_str("</div>");
            if g.summary.len() != 0 {
                out.push_str("<div class=\"chapter-card-sum\">");
                push_html_esc(&mut out, &g.summary);
                out.push_str("</div>");
            }
            out.push_str("</a>\n");
        }
        out.push_str("</div>\n</section>\n");
    }

    out.push_str(
        "<section class=\"mod-list\">\n<div class=\"section-head\"><h2>Modules</h2><div class=\"section-actions\">",
    );
    if tree_has_folders(tree, 0) {
        out.push_str(
            "<div class=\"tree-actions\"><button type=\"button\" class=\"tree-act-btn\" data-tree-toggle=\"open\" data-tree-target=\".mod-list\" title=\"Expand all\">Expand all</button><button type=\"button\" class=\"tree-act-btn\" data-tree-toggle=\"close\" data-tree-target=\".mod-list\" title=\"Collapse all\">Collapse all</button></div>",
        );
    }
    out.push_str("<a class=\"section-more\" href=\"code.html\">Full code index &rarr;</a></div></div>\n");
    if site.modules.len() == 0 {
        out.push_str("<p class=\"muted\">No documented modules found.</p>\n");
    } else {
        out.push_str("<div class=\"code-tree\">\n");
        render_code_tree_nodes(&mut out, site, tree, 0, false, site.modules.len() <= 12, 0);
        out.push_str("</div>\n");
    }
    out.push_str("</section>\n</main>\n</div>\n");
    push_search_script(&mut out, "");
    out.push_str("</body>\n</html>\n");
    return out;
}

fn push_code_group(out: &mut String, site: &model::DocSite, heading: str, want_std: i32) {
    let nodes = build_mod_tree(site, want_std);
    let count = nodes.at(0).sub_mods;
    if count == 0 {
        return;
    }
    out.push_str("<section class=\"code-group\">\n<h2>");
    push_html_esc(out, heading);
    out.push_str(" <span class=\"group-count\">(");
    out.push_u64(count as u64);
    out.push_str(
        if count == 1 {
            " module)</span></h2>\n<div class=\"code-tree\">\n"
        } else {
            " modules)</span></h2>\n<div class=\"code-tree\">\n"
        },
    );
    let open_top = want_std == 1 && nodes.at(0).children.len() == 1;
    render_code_tree_nodes(out, site, &nodes, 0, open_top, count <= 12, 0);
    out.push_str("</div>\n</section>\n");
}

fn render_code_index_html(site: &model::DocSite, tree: &Vector<ModTreeNode>) String {
    let mut out = String::with_capacity(6144);
    let mut title = String::from_str("Code - ");
    title.push_string(&site.name);
    render_html_head(&mut out, &title, "");
    render_masthead(&mut out, site, "", "code");
    out.push_str(
        "<main class=\"content narrow\" id=\"top\">\n<header class=\"page-header\">\n<div class=\"breadcrumb\"><a href=\"index.html\">",
    );
    push_html_esc(&mut out, &site.name);
    out.push_str("</a> / <span>Code</span></div>\n<h1>Code Reference</h1>\n<p class=\"subtitle\">");
    out.push_u64(site.modules.len() as u64);
    out.push_str(" modules &middot; ");
    out.push_u64(site.symbols.len() as u64);
    out.push_str(
        " documented symbols</p>\n<div class=\"filter-bar\"><input id=\"code-filter\" type=\"search\" placeholder=\"Filter modules by name or summary...\" autocomplete=\"off\" aria-label=\"Filter modules\">",
    );
    if tree_has_folders(tree, 0) {
        out.push_str(
            "<div class=\"tree-actions\"><button type=\"button\" class=\"tree-act-btn\" data-tree-toggle=\"open\" data-tree-target=\".code-trees\" title=\"Expand all\">Expand all</button><button type=\"button\" class=\"tree-act-btn\" data-tree-toggle=\"close\" data-tree-target=\".code-trees\" title=\"Collapse all\">Collapse all</button></div>",
        );
    }
    out.push_str("</div>\n</header>\n<div class=\"code-trees\">\n");

    let mut has_std = false;
    let mut has_proj = false;
    for mi in 0..site.modules.len() {
        if is_std_mod(site.modules.at(mi)) {
            has_std = true;
        } else {
            has_proj = true;
        }
    }
    if site.modules.len() == 0 {
        out.push_str("<p class=\"muted\">No documented modules found.</p>\n");
    } else if has_std && has_proj {
        push_code_group(&mut out, site, "Standard Library", 1);
        push_code_group(&mut out, site, "Project Modules", 2);
    } else {
        push_code_group(&mut out, site, "Modules", 0);
    }
    out.push_str("</div>\n</main>\n");
    push_search_script(&mut out, "");
    out.push_str("</body>\n</html>\n");
    return out;
}

fn render_search_page_html(site: &model::DocSite) String {
    let mut out = String::with_capacity(4096);
    let mut title = String::from_str("Search - ");
    title.push_string(&site.name);
    render_html_head(&mut out, &title, "");
    render_masthead(&mut out, site, "", "search");
    out.push_str(
        "<main class=\"content narrow\" id=\"top\">\n<header class=\"page-header\">\n<div class=\"breadcrumb\"><a href=\"index.html\">",
    );
    push_html_esc(&mut out, &site.name);
    out.push_str(
        "</a> / <span>Search</span></div>\n<h1>Search</h1>\n<p class=\"subtitle\">Instant client-side search across ",
    );
    out.push_u64(site.symbols.len() as u64);
    out.push_str(" guides and API symbols.</p>\n</header>\n");
    out.push_str(
        M"(<div class="search-page-box">
  <input id="page-search-input" type="search" placeholder="Type a module, function, struct, method, or guide..." autocomplete="off" autofocus aria-label="Search documentation">
  <div id="page-search-kinds" class="kind-pills" role="group" aria-label="Filter by kind">
    <button type="button" class="kind-pill active" data-kind="">All</button>
    <button type="button" class="kind-pill" data-kind="guide">Guides</button>
    <button type="button" class="kind-pill" data-kind="struct">Structs</button>
    <button type="button" class="kind-pill" data-kind="enum">Enums</button>
    <button type="button" class="kind-pill" data-kind="interface">Interfaces</button>
    <button type="button" class="kind-pill" data-kind="fn">Functions</button>
    <button type="button" class="kind-pill" data-kind="method">Methods</button>
    <button type="button" class="kind-pill" data-kind="const">Constants</button>
  </div>
</div>
<div id="page-search-meta" class="muted search-page-meta"></div>
<div id="page-search-results" class="search-page-results"></div>
</main>
)",
    );
    push_search_script(&mut out, "");
    out.push_str("</body>\n</html>\n");
    return out;
}

fn render_play_page_html(site: &model::DocSite, has_wasm: bool) String {
    let mut out = String::with_capacity(6144);
    let mut title = String::from_str("Playground - ");
    title.push_string(&site.name);
    render_html_head(&mut out, &title, "");
    render_masthead(&mut out, site, "", "play");
    let body = play::play_main_html(has_wasm);
    out.push_string(&body);
    push_search_script(&mut out, "");
    out.push_str("<script src=\"");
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

fn render_module_html(site: &model::DocSite, tree: &Vector<ModTreeNode>, mi: usize) String {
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
    render_masthead(&mut out, site, "../", "code");
    out.push_str("<div class=\"layout\">\n");
    render_sidebar(&mut out, site, tree, &m.path, "", "../", mi as i64);
    out.push_str("<main class=\"content\" id=\"top\">\n<header class=\"page-header\">\n");
    out.push_str("<div class=\"breadcrumb\"><a href=\"../index.html\">");
    push_html_esc(&mut out, &site.name);
    out.push_str("</a> / <a href=\"../code.html\">Code</a> / <span>");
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

fn render_guide_html(site: &model::DocSite, tree: &Vector<ModTreeNode>, gi: usize, emit_markdown: bool) String {
    let g = site.guides.at(gi);
    let mut title = g.title.clone();
    title.push_str(" - ");
    title.push_string(&site.name);

    let mut out = String::with_capacity(8192);
    render_html_head(&mut out, &title, "../");
    render_masthead(&mut out, site, "../", "guides");
    out.push_str("<div class=\"layout\">\n");
    render_sidebar(&mut out, site, tree, "", &g.slug, "../", -1);
    out.push_str("<main class=\"content guide-page\" id=\"top\">\n<header class=\"page-header\">\n");
    out.push_str("<div class=\"page-meta-row\"><div class=\"breadcrumb\"><a href=\"../index.html\">");
    push_html_esc(&mut out, &site.name);
    out.push_str("</a> / <span>Guides</span> / <span>");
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

    if site.guides.len() > 1 {
        out.push_str("<nav class=\"chapter-pager\" aria-label=\"Chapter navigation\">\n");
        if gi > 0 {
            let prev = site.guides.at(gi - 1);
            out.push_str("<a class=\"pager-link pager-prev\" href=\"../");
            push_html_esc(&mut out, &prev.page);
            out.push_str("\"><span class=\"pager-dir\">&larr; Previous</span><span class=\"pager-title\">");
            push_html_esc(&mut out, &prev.title);
            out.push_str("</span></a>\n");
        } else {
            out.push_str("<span></span>\n");
        }
        if gi + 1 < site.guides.len() {
            let next = site.guides.at(gi + 1);
            out.push_str("<a class=\"pager-link pager-next\" href=\"../");
            push_html_esc(&mut out, &next.page);
            out.push_str("\"><span class=\"pager-dir\">Next &rarr;</span><span class=\"pager-title\">");
            push_html_esc(&mut out, &next.title);
            out.push_str("</span></a>\n");
        } else {
            out.push_str("<span></span>\n");
        }
        out.push_str("</nav>\n");
    }

    out.push_str("</main>\n</div>\n");
    push_search_script(&mut out, "../");
    out.push_str("</body>\n</html>\n");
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
  --bg: #faf9f6;
  --bg-card: #ffffff;
  --bg-alt: #f3f2ee;
  --bg-code: #f0efe9;
  --fg: #18181b;
  --fg-muted: #52525b;
  --border: #e4e4e7;
  --accent: #0f5bd8;
  --accent-soft: #eaf1fd;
  --req: #15803d;
  --ens: #0f5bd8;
  --inv: #7e22ce;
  --warn: #a16207;
  --danger: #b91c1c;
  --tok-kw: #a626a4;
  --tok-builtin-type: #a626a4;
  --tok-fn: #4078f2;
  --tok-type: #c18401;
  --tok-str: #50a14f;
  --tok-num: #986801;
  --tok-cmt: #7e838c;
  --tok-attr: #c18401;
  --tok-var: #e45649;
  --tok-param: #e45649;
  --tok-prop: #e45649;
  --tok-brk-0: #c18401;
  --tok-brk-1: #a626a4;
  --tok-brk-2: #4078f2;
  --ed-bg: var(--bg-card);
  --hover-bg: #f3f3f3;
  --hover-border: #c8c8c8;
  --hover-sep: rgba(0, 0, 0, 0.12);
  --hover-code-bg: rgba(0, 0, 0, 0.045);
  --hover-shadow: 0 4px 16px rgba(0, 0, 0, 0.16);
  --suggest-sel-bg: #0060c0;
  --suggest-sel-fg: #ffffff;
  --suggest-match: #0066bf;
  --inlay-bg: rgba(196, 196, 196, 0.32);
  --inlay-fg: #6b6b6b;
  --ed-active-line: rgba(0, 0, 0, 0.035);
  --ed-active-line-border: rgba(0, 0, 0, 0.07);
  --ed-sel-bg: #add6ff;
  --ed-sel-bg-blur: #e5ebf1;
  --ed-caret: #000000;
  --gut-active-fg: #237893;
  --diag-err: #e51400;
  --diag-warn: #bf8803;
  --diag-info: #1a85ff;
  --radius: 8px;
  --mast-h: 56px;
  --font-sans: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, Helvetica, Arial, sans-serif;
  --font-mono: ui-monospace, SFMono-Regular, "SF Mono", Menlo, Consolas, monospace;
}
@media (prefers-color-scheme: dark) {
  :root:not([data-theme="light"]) {
    --bg: #0d1117;
    --bg-card: #131820;
    --bg-alt: #161b22;
    --bg-code: #1b222c;
    --fg: #e6edf3;
    --fg-muted: #8b949e;
    --border: #2a313c;
    --accent: #58a6ff;
    --accent-soft: #14253d;
    --req: #3fb950;
    --ens: #58a6ff;
    --inv: #bc8cff;
    --warn: #d29922;
    --danger: #f85149;
    --tok-kw: #b87af8;
    --tok-builtin-type: #b87af8;
    --tok-fn: #7dbcfa;
    --tok-type: #f9d949;
    --tok-str: #7cbe74;
    --tok-num: #f2a26e;
    --tok-cmt: #676868;
    --tok-attr: #f9d949;
    --tok-var: #ed6a74;
    --tok-param: #ed6a74;
    --tok-prop: #ed6a74;
    --tok-brk-0: #f9d949;
    --tok-brk-1: #b87af8;
    --tok-brk-2: #7dbcfa;
    --ed-bg: #191b27;
    --hover-bg: #252526;
    --hover-border: #454545;
    --hover-sep: rgba(255, 255, 255, 0.12);
    --hover-code-bg: rgba(255, 255, 255, 0.05);
    --hover-shadow: 0 4px 18px rgba(0, 0, 0, 0.48);
    --suggest-sel-bg: #04395e;
    --suggest-sel-fg: #ffffff;
    --suggest-match: #2aaaff;
    --inlay-bg: rgba(110, 118, 129, 0.22);
    --inlay-fg: #969696;
    --ed-active-line: rgba(255, 255, 255, 0.04);
    --ed-active-line-border: rgba(255, 255, 255, 0.06);
    --ed-sel-bg: #264f78;
    --ed-sel-bg-blur: #3a3d41;
    --ed-caret: #aeafad;
    --gut-active-fg: #c6c6c6;
    --diag-err: #f14c4c;
    --diag-warn: #cca700;
    --diag-info: #3794ff;
  }
}
:root[data-theme="dark"] {
  --bg: #0d1117;
  --bg-card: #131820;
  --bg-alt: #161b22;
  --bg-code: #1b222c;
  --fg: #e6edf3;
  --fg-muted: #8b949e;
  --border: #2a313c;
  --accent: #58a6ff;
  --accent-soft: #14253d;
  --req: #3fb950;
  --ens: #58a6ff;
  --inv: #bc8cff;
  --warn: #d29922;
  --danger: #f85149;
  --tok-kw: #b87af8;
  --tok-builtin-type: #b87af8;
  --tok-fn: #7dbcfa;
  --tok-type: #f9d949;
  --tok-str: #7cbe74;
  --tok-num: #f2a26e;
  --tok-cmt: #676868;
  --tok-attr: #f9d949;
  --tok-var: #ed6a74;
  --tok-param: #ed6a74;
  --tok-prop: #ed6a74;
  --tok-brk-0: #f9d949;
  --tok-brk-1: #b87af8;
  --tok-brk-2: #7dbcfa;
  --ed-bg: #191b27;
  --hover-bg: #252526;
  --hover-border: #454545;
  --hover-sep: rgba(255, 255, 255, 0.12);
  --hover-code-bg: rgba(255, 255, 255, 0.05);
  --hover-shadow: 0 4px 18px rgba(0, 0, 0, 0.48);
  --suggest-sel-bg: #04395e;
  --suggest-sel-fg: #ffffff;
  --suggest-match: #2aaaff;
  --inlay-bg: rgba(110, 118, 129, 0.22);
  --inlay-fg: #969696;
  --ed-active-line: rgba(255, 255, 255, 0.04);
  --ed-active-line-border: rgba(255, 255, 255, 0.06);
  --ed-sel-bg: #264f78;
  --ed-sel-bg-blur: #3a3d41;
  --ed-caret: #aeafad;
  --gut-active-fg: #c6c6c6;
  --diag-err: #f14c4c;
  --diag-warn: #cca700;
  --diag-info: #3794ff;
}
* { box-sizing: border-box; }
body { margin: 0; font-family: var(--font-sans); background: var(--bg); color: var(--fg); line-height: 1.65; -webkit-font-smoothing: antialiased; }
a { color: var(--accent); text-decoration: none; }
a:hover { text-decoration: underline; }
code, pre { font-family: var(--font-mono); font-size: 0.89em; }
code { background: var(--bg-code); padding: 0.12em 0.36em; border-radius: 4px; }
pre { background: var(--bg-code); border: 1px solid var(--border); border-radius: var(--radius); padding: 0.85rem 1rem; overflow-x: auto; position: relative; }
pre code { background: none; padding: 0; }
.mast { position: sticky; top: 0; z-index: 40; height: var(--mast-h); background: var(--bg); border-bottom: 1px solid var(--border); }
.mast-inner { max-width: 1320px; margin: 0 auto; height: 100%; padding: 0 1.25rem; display: flex; align-items: center; justify-content: space-between; gap: 1rem; }
.mast-brand { font-weight: 700; font-size: 1.02rem; letter-spacing: -0.015em; color: var(--fg); white-space: nowrap; }
.mast-brand:hover { text-decoration: none; color: var(--accent); }
.mast-nav { display: flex; align-items: center; gap: 0.25rem; }
.mast-nav a { color: var(--fg-muted); font-size: 0.9rem; font-weight: 500; padding: 0.35rem 0.65rem; border-radius: 6px; }
.mast-nav a:hover, .mast-nav a.active { color: var(--fg); background: var(--bg-alt); text-decoration: none; }
.mast-nav a.active { font-weight: 600; }
.mast-actions { display: flex; align-items: center; gap: 0.5rem; }
.cmd-trigger { display: inline-flex; align-items: center; gap: 0.55rem; padding: 0.32rem 0.65rem; border: 1px solid var(--border); border-radius: 6px; background: var(--bg-card); color: var(--fg-muted); font-size: 0.84rem; cursor: pointer; font-family: var(--font-sans); }
.cmd-trigger:hover { border-color: var(--accent); color: var(--fg); }
.cmd-trigger kbd { font-family: var(--font-mono); font-size: 0.74rem; padding: 0.05rem 0.3rem; border: 1px solid var(--border); border-radius: 4px; background: var(--bg-alt); }
.theme-btn { width: 32px; height: 32px; border: 1px solid var(--border); border-radius: 6px; background: var(--bg-card); color: var(--fg-muted); cursor: pointer; font-size: 1rem; display: inline-flex; align-items: center; justify-content: center; }
.theme-btn:hover { color: var(--fg); border-color: var(--accent); }
.layout { display: grid; grid-template-columns: 268px minmax(0, 1fr); min-height: calc(100vh - var(--mast-h)); max-width: 1320px; margin: 0 auto; }
.sidebar { border-right: 1px solid var(--border); padding: 1.25rem 1rem 2rem; position: sticky; top: var(--mast-h); height: calc(100vh - var(--mast-h)); overflow-y: auto; }
.search-box input { width: 100%; padding: 0.45rem 0.65rem; border: 1px solid var(--border); border-radius: 6px; background: var(--bg-card); color: var(--fg); font-size: 0.88rem; }
.search-results { margin-top: 0.45rem; border: 1px solid var(--border); border-radius: 6px; background: var(--bg-card); max-height: 48vh; overflow-y: auto; }
.search-hit { display: block; padding: 0.45rem 0.6rem; border-bottom: 1px solid var(--border); color: var(--fg); }
.search-hit:last-child { border-bottom: none; }
.search-hit:hover, .search-hit.selected { background: var(--bg-alt); text-decoration: none; }
.search-hit-meta { font-size: 0.77rem; color: var(--fg-muted); }
.sidebar h4 { margin: 1.2rem 0 0.4rem; font-size: 0.74rem; text-transform: uppercase; letter-spacing: 0.06em; color: var(--fg-muted); }
.sidebar .sidebar-head { display: flex; align-items: center; justify-content: space-between; gap: 0.5rem; margin: 1.2rem 0 0.4rem; }
.sidebar .sidebar-head h4 { margin: 0; }
.tree-actions { display: inline-flex; align-items: center; gap: 0.2rem; flex-shrink: 0; }
.tree-act-btn { appearance: none; -webkit-appearance: none; font-family: var(--font-sans); font-size: 0.78rem; font-weight: 500; line-height: 1; padding: 0.28rem 0.55rem; border: 1px solid var(--border); border-radius: 5px; background: var(--bg-card); color: var(--fg-muted); cursor: pointer; transition: color 0.12s ease, border-color 0.12s ease, background 0.12s ease; }
.tree-act-btn:hover { color: var(--fg); border-color: var(--accent); background: var(--bg-alt); }
.sidebar .tree-act-btn { width: 22px; height: 22px; padding: 0; display: inline-flex; align-items: center; justify-content: center; border-color: transparent; background: transparent; font-size: 0.9rem; }
.sidebar .tree-act-btn:hover { background: var(--bg-alt); border-color: var(--border); color: var(--fg); }
.sidebar ul { list-style: none; padding: 0; margin: 0; }
.sidebar li { margin: 0.06rem 0; }
.sidebar li a { display: flex; align-items: baseline; gap: 0.45rem; padding: 0.24rem 0.5rem; border-radius: 5px; color: var(--fg-muted); font-size: 0.86rem; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
.sidebar li.active a, .sidebar li a:hover { background: var(--bg-alt); color: var(--fg); text-decoration: none; }
.sidebar li.active a { font-weight: 600; color: var(--accent); }
.sidebar ul.tree-children { list-style: none; margin: 0.1rem 0 0.25rem 0.65rem; padding: 0 0 0 0.55rem; border-left: 1px solid var(--border); }
.tree-dir { margin: 0; }
.tree-summary, .code-tree-summary { list-style: none; list-style-type: none; }
.tree-summary::-webkit-details-marker, .code-tree-summary::-webkit-details-marker { display: none; }
.tree-summary::marker, .code-tree-summary::marker { content: ""; display: none; }
.tree-summary { display: flex; align-items: center; gap: 0.42rem; padding: 0.24rem 0.45rem; border-radius: 5px; cursor: pointer; color: var(--fg); font-size: 0.84rem; line-height: 1.35; user-select: none; }
.tree-summary:hover { background: var(--bg-alt); }
.tree-summary.active { background: var(--accent-soft); font-weight: 600; color: var(--accent); }
.tree-chev { width: 0.75rem; height: 0.75rem; flex-shrink: 0; display: inline-flex; align-items: center; justify-content: center; color: var(--fg-muted); }
.tree-chev::before { content: ""; display: block; width: 0.34rem; height: 0.34rem; border-right: 1.5px solid currentColor; border-bottom: 1.5px solid currentColor; transform: rotate(-45deg) translate(-1px, -1px); transition: transform 0.12s ease; }
details[open] > summary .tree-chev::before { transform: rotate(45deg) translate(-1px, -1px); }
.tree-folder, .tree-link { flex: 1; min-width: 0; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; font-family: var(--font-mono); font-size: 0.81rem; }
.tree-folder { font-weight: 500; color: var(--fg); }
.sidebar .tree-summary a.tree-link { padding: 0; background: transparent; color: var(--fg); display: block; font-weight: 500; }
.sidebar .tree-summary a.tree-link:hover { color: var(--accent); background: transparent; text-decoration: none; }
.sidebar .tree-summary.active a.tree-link { color: var(--accent); font-weight: 600; }
.tree-count { font-family: var(--font-mono); font-size: 0.7rem; color: var(--fg-muted); opacity: 0.7; margin-left: auto; flex-shrink: 0; }
.sidebar ul.tree-list > li.tree-leaf > a { padding: 0.24rem 0.45rem 0.24rem 1.45rem; font-family: var(--font-mono); font-size: 0.81rem; line-height: 1.35; }
.sidebar ul.tree-children > li.tree-leaf > a { padding: 0.22rem 0.45rem; font-family: var(--font-mono); font-size: 0.81rem; line-height: 1.35; }
.sidebar ul li.tree-leaf.active > a { background: var(--accent-soft); color: var(--accent); font-weight: 600; }
.chap-num { font-family: var(--font-mono); font-size: 0.74rem; color: var(--fg-muted); flex-shrink: 0; }
.toc-kind { font-size: 0.72rem; color: var(--fg-muted); font-family: var(--font-mono); flex-shrink: 0; }
.content { padding: 2.25rem 2.75rem 4rem; max-width: 920px; width: 100%; }
.content.narrow { max-width: 920px; margin: 0 auto; }
.content.guide-page { max-width: 78ch; }
.hero { padding: 1.5rem 0 2.25rem; border-bottom: 1px solid var(--border); margin-bottom: 2.25rem; }
.hero-eyebrow { display: inline-block; font-size: 0.8rem; font-family: var(--font-mono); color: var(--fg-muted); background: var(--bg-alt); border: 1px solid var(--border); border-radius: 999px; padding: 0.2rem 0.7rem; margin-bottom: 0.9rem; }
.hero h1 { margin: 0 0 0.6rem; font-size: 2.4rem; letter-spacing: -0.03em; line-height: 1.15; }
.hero-lead { margin: 0 0 1.4rem; font-size: 1.06rem; color: var(--fg-muted); max-width: 58ch; }
.hero-actions { display: flex; flex-wrap: wrap; gap: 0.65rem; }
.btn { display: inline-flex; align-items: center; justify-content: center; gap: 0.35rem; padding: 0.48rem 0.95rem; border: 1px solid var(--border); border-radius: 6px; background: var(--bg-card); color: var(--fg); font-size: 0.88rem; font-weight: 500; cursor: pointer; font-family: var(--font-sans); line-height: 1.2; }
.btn:hover { border-color: var(--accent); text-decoration: none; }
.btn:disabled { opacity: 0.5; cursor: not-allowed; }
.btn-primary { background: var(--accent); border-color: var(--accent); color: #ffffff; }
.btn-primary:hover { filter: brightness(1.06); color: #ffffff; }
.section-head { display: flex; align-items: baseline; justify-content: space-between; gap: 1rem; margin-bottom: 0.9rem; }
.section-head h2 { margin: 0; font-size: 1.25rem; letter-spacing: -0.015em; }
.section-more { font-size: 0.86rem; font-weight: 500; }
.chapter-grid { display: grid; grid-template-columns: repeat(auto-fill, minmax(230px, 1fr)); gap: 0.85rem; }
.chapter-card { display: flex; flex-direction: column; gap: 0.35rem; padding: 1rem 1.1rem; border: 1px solid var(--border); border-radius: var(--radius); background: var(--bg-card); color: var(--fg); transition: border-color 0.12s ease; }
.chapter-card:hover { border-color: var(--accent); text-decoration: none; }
.chapter-card-num { font-family: var(--font-mono); font-size: 0.76rem; color: var(--fg-muted); }
.chapter-card-title { font-weight: 600; font-size: 0.98rem; }
.chapter-card-sum { font-size: 0.84rem; color: var(--fg-muted); line-height: 1.45; }
.page-header { border-bottom: 1px solid var(--border); padding-bottom: 1rem; margin-bottom: 1.65rem; }
.page-header h1 { margin: 0.25rem 0 0.4rem; font-size: 1.9rem; letter-spacing: -0.02em; }
.page-meta-row { display: flex; align-items: center; justify-content: space-between; gap: 1rem; flex-wrap: wrap; }
.raw-md-link { font-family: var(--font-mono); font-size: 0.78rem; color: var(--fg-muted); border: 1px solid var(--border); padding: 0.15rem 0.5rem; border-radius: 4px; background: var(--bg-card); }
.raw-md-link:hover { color: var(--accent); border-color: var(--accent); text-decoration: none; }
.breadcrumb, .subtitle, .src-loc, .muted { color: var(--fg-muted); font-size: 0.85rem; }
.dir-table { width: 100%; border-collapse: collapse; background: var(--bg-card); border: 1px solid var(--border); border-radius: var(--radius); overflow: hidden; }
.dir-table th, .dir-table td { text-align: left; padding: 0.65rem 0.85rem; border-bottom: 1px solid var(--border); vertical-align: top; }
.dir-table tr:last-child td { border-bottom: none; }
.dir-table th { font-size: 0.76rem; text-transform: uppercase; letter-spacing: 0.04em; color: var(--fg-muted); background: var(--bg-alt); }
.def-count { font-family: var(--font-mono); font-size: 0.84rem; color: var(--fg-muted); white-space: nowrap; }
.section-actions { display: inline-flex; align-items: center; gap: 0.65rem; flex-wrap: wrap; }
.filter-bar { margin-top: 1rem; display: flex; align-items: center; justify-content: space-between; gap: 0.75rem; flex-wrap: wrap; }
.filter-bar input { flex: 1; min-width: 220px; max-width: 440px; padding: 0.5rem 0.75rem; border: 1px solid var(--border); border-radius: 6px; background: var(--bg-card); color: var(--fg); font-size: 0.92rem; }
.code-group { margin: 1.75rem 0; }
.code-group h2 { font-size: 1.12rem; margin: 0 0 0.75rem; }
.group-count { font-weight: 400; color: var(--fg-muted); font-size: 0.9rem; }
.code-tree { border: 1px solid var(--border); border-radius: var(--radius); background: var(--bg-card); overflow: hidden; }
.code-tree-dir { border-bottom: 1px solid var(--border); }
.code-tree-dir:last-child { border-bottom: none; }
.code-tree-summary { display: block; padding: 0.65rem 0.95rem; cursor: pointer; user-select: none; background: var(--bg-card); }
.code-tree-summary:hover { background: var(--bg-alt); }
.code-tree-head { display: flex; align-items: center; gap: 0.55rem; }
.code-tree-name, .code-tree-link, .code-tree-link code { font-family: var(--font-mono); font-weight: 600; font-size: 0.9rem; color: var(--fg); background: none; padding: 0; }
.code-tree-link:hover, .code-tree-link:hover code { color: var(--accent); text-decoration: none; }
.code-tree-head .code-row-count { margin-left: auto; }
.code-tree-summary .code-row-sum { margin-left: 1.3rem; }
.code-tree-children { padding: 0 0 0 1.25rem; border-top: 1px solid var(--border); background: var(--bg-alt); }
.code-tree-children > .code-tree-dir, .code-tree-children > .code-row { border-left: 1px solid var(--border); }
.code-tree-children > .code-row:last-child, .code-tree-children > .code-tree-dir:last-child { border-bottom: none; }
.code-row { display: block; padding: 0.62rem 0.95rem; border-bottom: 1px solid var(--border); color: var(--fg); background: var(--bg-card); }
.code-row:last-child { border-bottom: none; }
.code-row:hover { background: var(--bg-alt); text-decoration: none; }
.code-row-head { display: flex; align-items: baseline; justify-content: space-between; gap: 1rem; }
.code-row-head code { background: none; padding: 0; font-weight: 600; font-size: 0.89rem; color: var(--accent); }
.code-row-count { font-family: var(--font-mono); font-size: 0.78rem; color: var(--fg-muted); white-space: nowrap; }
.code-row-sum { margin-top: 0.22rem; font-size: 0.85rem; color: var(--fg-muted); }
.item-group { margin: 2rem 0; }
.item-group > h2 { border-bottom: 1px solid var(--border); padding-bottom: 0.35rem; font-size: 1.28rem; }
.doc-item { border: 1px solid var(--border); border-radius: var(--radius); padding: 1rem 1.2rem; margin: 1rem 0; background: var(--bg-card); }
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
.callout { border-left: 3px solid var(--accent); background: var(--bg-alt); padding: 0.55rem 0.85rem; border-radius: 0 var(--radius) var(--radius) 0; margin: 0.7rem 0; }
.callout-panics, .callout-safety { border-left-color: var(--danger); }
.callout-errors, .callout-ownership { border-left-color: var(--warn); }
.callout-complexity { border-left-color: var(--inv); }
.callout-label { font-weight: 700; margin-right: 0.25rem; }
.sub-section { margin-top: 1rem; }
.sub-section h4 { margin: 0.5rem 0; font-size: 0.86rem; text-transform: uppercase; letter-spacing: 0.04em; color: var(--fg-muted); }
.member-list { list-style: none; padding: 0; margin: 0; }
.member-list li { padding: 0.4rem 0; border-top: 1px solid var(--border); }
.method-item { border-top: 1px solid var(--border); padding: 0.7rem 0; }
.method-head { display: flex; align-items: baseline; gap: 0.5rem; flex-wrap: wrap; }
.method-head .sig { flex: 1; margin: 0; }
.conformance-item { border-top: 1px solid var(--border); padding: 0.65rem 0; }
.guide-list { margin-bottom: 2.25rem; }
.guide-body h2 { border-bottom: 1px solid var(--border); padding-bottom: 0.3rem; margin-top: 2rem; }
.guide-body h3, .guide-body h4 { margin-top: 1.45rem; }
.guide-body blockquote { border-left: 3px solid var(--border); margin: 0.9rem 0; padding: 0.25rem 0.95rem; color: var(--fg-muted); }
.guide-body hr { border: 0; border-top: 1px solid var(--border); margin: 1.6rem 0; }
.guide-body table { margin: 1rem 0; }
.code-wrap { position: relative; margin: 1rem 0; }
.code-wrap > pre { margin: 0; }
.code-tools { position: absolute; top: 0.45rem; right: 0.45rem; display: flex; gap: 0.3rem; z-index: 2; }
.code-tool-btn { font-family: var(--font-sans); font-size: 0.74rem; padding: 0.2rem 0.5rem; border: 1px solid var(--border); border-radius: 5px; background: var(--bg-card); color: var(--fg-muted); cursor: pointer; }
.code-tool-btn:hover { color: var(--fg); border-color: var(--accent); }
.code-tool-play { color: var(--accent); border-color: var(--accent); background: var(--accent-soft); }
.chapter-pager { margin-top: 3rem; padding-top: 1.25rem; border-top: 1px solid var(--border); display: grid; grid-template-columns: 1fr 1fr; gap: 1rem; }
.pager-link { display: flex; flex-direction: column; gap: 0.2rem; padding: 0.85rem 1rem; border: 1px solid var(--border); border-radius: var(--radius); background: var(--bg-card); color: var(--fg); }
.pager-link:hover { border-color: var(--accent); text-decoration: none; }
.pager-next { text-align: right; }
.pager-dir { font-size: 0.78rem; color: var(--fg-muted); }
.pager-title { font-weight: 600; font-size: 0.94rem; }
.search-page-box input { width: 100%; padding: 0.7rem 0.9rem; font-size: 1rem; border: 1px solid var(--border); border-radius: var(--radius); background: var(--bg-card); color: var(--fg); }
.kind-pills { display: flex; flex-wrap: wrap; gap: 0.4rem; margin-top: 0.75rem; }
.kind-pill { padding: 0.28rem 0.7rem; border: 1px solid var(--border); border-radius: 999px; background: var(--bg-card); color: var(--fg-muted); font-size: 0.82rem; cursor: pointer; font-family: var(--font-sans); }
.kind-pill.active, .kind-pill:hover { border-color: var(--accent); color: var(--accent); background: var(--accent-soft); }
.search-page-meta { margin: 1rem 0 0.65rem; }
.search-page-results { border: 1px solid var(--border); border-radius: var(--radius); background: var(--bg-card); overflow: hidden; }
.search-page-results:empty { display: none; }
.cmd-backdrop { position: fixed; inset: 0; background: rgba(0, 0, 0, 0.48); z-index: 100; display: flex; align-items: flex-start; justify-content: center; padding: 10vh 1rem 1rem; }
.cmd-backdrop[hidden] { display: none; }
.cmd-modal { width: 100%; max-width: 620px; background: var(--bg-card); border: 1px solid var(--border); border-radius: 10px; box-shadow: 0 20px 50px rgba(0, 0, 0, 0.28); overflow: hidden; }
.cmd-input-row { display: flex; align-items: center; border-bottom: 1px solid var(--border); padding: 0.65rem 0.9rem; gap: 0.6rem; }
.cmd-input-row input { flex: 1; border: none; outline: none; background: transparent; color: var(--fg); font-size: 1rem; font-family: var(--font-sans); }
.cmd-list { max-height: 55vh; overflow-y: auto; }
.cmd-empty { padding: 1rem; color: var(--fg-muted); font-size: 0.9rem; text-align: center; }
.play-shell { max-width: 1480px; margin: 0 auto; padding: 1rem 1.25rem 1.5rem; display: flex; flex-direction: column; gap: 0.85rem; min-height: calc(100vh - var(--mast-h)); }
.play-toolbar { display: flex; align-items: center; justify-content: space-between; gap: 0.75rem; flex-wrap: wrap; }
.play-toolbar-left, .play-toolbar-actions { display: flex; align-items: center; gap: 0.5rem; flex-wrap: wrap; }
.play-title { margin: 0; font-size: 1.25rem; letter-spacing: -0.02em; }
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
@media (max-width: 900px) {
  .layout { grid-template-columns: 1fr; }
  .sidebar { position: static; height: auto; border-right: none; border-bottom: 1px solid var(--border); }
  .content { padding: 1.35rem 1.15rem 2.5rem; }
  .play-workspace { grid-template-columns: 1fr; }
  .chapter-pager { grid-template-columns: 1fr; }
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

  function queryIndex(data, q, kind, limit) {
    var hits = [];
    for (var i = 0; i < data.length; i++) {
      var e = data[i];
      if (kind && e.kind !== kind) continue;
      if (!q) {
        hits.push({ sc: 1, e: e });
      } else {
        var sc = score(e, q);
        if (sc > 0) hits.push({ sc: sc, e: e });
      }
    }
    hits.sort(function (a, b) { return b.sc - a.sc || (a.e.name < b.e.name ? -1 : 1); });
    var out = [];
    for (var k = 0; k < hits.length && k < limit; k++) out.push(hits[k].e);
    return out;
  }

  function makeHitLink(e) {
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
    return a;
  }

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
        for (var i = 0; i < items.length; i++) panel.appendChild(makeHitLink(items[i]));
        panel.hidden = false;
      });
    });
  }

  // Dedicated search.html controller.
  var pageInput = document.getElementById('page-search-input');
  var pageResults = document.getElementById('page-search-results');
  var pageMeta = document.getElementById('page-search-meta');
  var kindBox = document.getElementById('page-search-kinds');
  if (pageInput && pageResults) {
    var activeKind = '';
    function renderPageSearch() {
      var q = pageInput.value.trim().toLowerCase();
      loadIndex(function (data) {
        var items = queryIndex(data, q, activeKind, 100);
        pageResults.textContent = '';
        for (var i = 0; i < items.length; i++) pageResults.appendChild(makeHitLink(items[i]));
        if (pageMeta) {
          pageMeta.textContent = items.length + (items.length === 1 ? ' result' : ' results') + (q ? ' for "' + q + '"' : '');
        }
      });
    }
    pageInput.addEventListener('input', renderPageSearch);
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

  // Code index module tree filter (code.html).
  var codeFilter = document.getElementById('code-filter');
  if (codeFilter) {
    var rows = document.querySelectorAll('.code-row');
    var dirs = document.querySelectorAll('.code-tree-dir');
    var groups = document.querySelectorAll('.code-group');
    codeFilter.addEventListener('input', function () {
      var q = codeFilter.value.trim().toLowerCase();
      if (q.length === 0) {
        for (var i = 0; i < rows.length; i++) rows[i].hidden = false;
        for (var d = 0; d < dirs.length; d++) {
          dirs[d].hidden = false;
          dirs[d].open = dirs[d].getAttribute('data-default-open') === '1';
        }
        for (var g = 0; g < groups.length; g++) groups[g].hidden = false;
        return;
      }
      for (var i2 = 0; i2 < rows.length; i2++) {
        var modAttr = rows[i2].getAttribute('data-mod') || '';
        var txt = (modAttr + ' ' + (rows[i2].textContent || '')).toLowerCase();
        rows[i2].hidden = txt.indexOf(q) < 0;
      }
      for (var d2 = dirs.length - 1; d2 >= 0; d2--) {
        var dir = dirs[d2];
        var dmod = (dir.getAttribute('data-mod') || '').toLowerCase();
        var sumEl = dir.querySelector(':scope > summary');
        var sumTxt = (dmod + ' ' + (sumEl ? sumEl.textContent || '' : '')).toLowerCase();
        if (sumTxt.indexOf(q) >= 0) {
          var subRows = dir.querySelectorAll('.code-row');
          for (var sr = 0; sr < subRows.length; sr++) subRows[sr].hidden = false;
          var subDirs = dir.querySelectorAll('.code-tree-dir');
          for (var sd = 0; sd < subDirs.length; sd++) {
            subDirs[sd].hidden = false;
            subDirs[sd].open = true;
          }
          dir.hidden = false;
          dir.open = true;
          continue;
        }
        var childWrap = dir.querySelector(':scope > .code-tree-children');
        var anyVis = false;
        if (childWrap) {
          for (var c = 0; c < childWrap.children.length; c++) {
            if (!childWrap.children[c].hidden) {
              anyVis = true;
              break;
            }
          }
        }
        dir.hidden = !anyVis;
        if (anyVis) dir.open = true;
      }
      for (var g2 = 0; g2 < groups.length; g2++) {
        var gTree = groups[g2].querySelector('.code-tree');
        var gVis = false;
        if (gTree) {
          for (var gc = 0; gc < gTree.children.length; gc++) {
            if (!gTree.children[gc].hidden) {
              gVis = true;
              break;
            }
          }
        }
        groups[g2].hidden = !gVis;
      }
    });
  }

  // Global Command Palette (Cmd+K / Ctrl+K / /).
  var cmdBackdrop = document.createElement('div');
  cmdBackdrop.className = 'cmd-backdrop';
  cmdBackdrop.hidden = true;
  cmdBackdrop.innerHTML = '<div class="cmd-modal" role="dialog" aria-modal="true" aria-label="Search documentation"><div class="cmd-input-row"><input id="cmd-input" type="search" placeholder="Jump to guide, module, or symbol..." autocomplete="off"><kbd>Esc</kbd></div><div id="cmd-list" class="cmd-list"></div></div>';
  document.body.appendChild(cmdBackdrop);
  var cmdInput = document.getElementById('cmd-input');
  var cmdList = document.getElementById('cmd-list');
  var cmdSel = 0;

  function updateCmdSelection() {
    var links = cmdList.querySelectorAll('.search-hit');
    for (var i = 0; i < links.length; i++) links[i].classList.toggle('selected', i === cmdSel);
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
      for (var i = 0; i < items.length; i++) cmdList.appendChild(makeHitLink(items[i]));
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

  var cmdOpenBtn = document.getElementById('cmd-open');
  if (cmdOpenBtn) cmdOpenBtn.addEventListener('click', openCmd);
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
      window.location.href = links[cmdSel].getAttribute('href');
    }
  });

  document.addEventListener('keydown', function (ev) {
    var tag = document.activeElement ? document.activeElement.tagName : '';
    var typing = tag === 'INPUT' || tag === 'TEXTAREA' || tag === 'SELECT';
    if ((ev.metaKey || ev.ctrlKey) && ev.key.toLowerCase() === 'k') {
      ev.preventDefault();
      if (cmdBackdrop.hidden) openCmd(); else closeCmd();
      return;
    }
    if (ev.key === '/' && !typing && cmdBackdrop.hidden) {
      ev.preventDefault();
      openCmd();
      return;
    }
    if (ev.key === 'Escape' && !cmdBackdrop.hidden) {
      closeCmd();
    }
  });

  // Enhance code blocks with Copy and "Try in Playground" buttons.
  var blocks = document.querySelectorAll('pre.code-block');
  for (var b = 0; b < blocks.length; b++) {
    (function (pre) {
      if (pre.closest('.play-local-loader')) return;
      var code = pre.querySelector('code');
      if (!code) return;
      var wrap = document.createElement('div');
      wrap.className = 'code-wrap';
      pre.parentNode.insertBefore(wrap, pre);
      wrap.appendChild(pre);
      var tools = document.createElement('div');
      tools.className = 'code-tools';
      var lang = (pre.getAttribute('data-lang') || '').toLowerCase();
      if (lang === 'superc' || lang === 'spc') {
        var playBtn = document.createElement('button');
        playBtn.type = 'button';
        playBtn.className = 'code-tool-btn code-tool-play';
        playBtn.textContent = 'Play';
        playBtn.addEventListener('click', function () {
          var src = code.textContent || '';
          if (src.indexOf('fn main' + String.fromCharCode(40)) < 0) {
            src = 'pub fn main() i32 {\n    ' + src.trim().split('\n').join('\n    ') + '\n    return 0;\n}\n';
          }
          try { sessionStorage.setItem('sc_play_snippet', src); } catch (_) {}
          window.location.href = root + 'play.html';
        });
        tools.appendChild(playBtn);
      }
      var copyBtn = document.createElement('button');
      copyBtn.type = 'button';
      copyBtn.className = 'code-tool-btn';
      copyBtn.textContent = 'Copy';
      copyBtn.addEventListener('click', function () {
        var txt = code.textContent || '';
        if (navigator.clipboard && navigator.clipboard.writeText) {
          navigator.clipboard.writeText(txt).then(function () {
            copyBtn.textContent = 'Copied';
            setTimeout(function () { copyBtn.textContent = 'Copy'; }, 1200);
          });
        }
      });
      tools.appendChild(copyBtn);
      wrap.appendChild(tools);
    })(blocks[b]);
  }

  // Silently pre-warm the WebAssembly playground (HTTP cache, IndexedDB .prelude + compiled wasm,
  // and SharedWorker LSP RAM) when the user lands on any page of the site.
  if (window.location.protocol !== 'file:' && !document.querySelector('.play-shell')) {
    var scheduleWarm = window.requestIdleCallback
      ? function (fn) { window.requestIdleCallback(fn, { timeout: 1200 }); }
      : function (fn) { setTimeout(fn, 250); };
    scheduleWarm(function () {
      fetch(root + 'play/manifest.json').then(function (r) {
        return r.ok ? r.json() : null;
      }).then(function (man) {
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
        var msg = { type: 'prewarm', baseUrl: root, target: pTarget, arch: pArch };
        try {
          if (typeof SharedWorker === 'function') {
            var sw = new SharedWorker(wurl);
            sw.port.start();
            sw.port.postMessage(msg);
            return;
          }
        } catch (_) {}
        try {
          var wk = new Worker(wurl);
          wk.onmessage = function (ev) {
            if (ev.data && ev.data.type === 'prewarmed') wk.terminate();
          };
          wk.postMessage(msg);
        } catch (_) {}
      }).catch(function () {});
    });
  }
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
    return write_site_with_opts(site, out_dir, emit_markdown, emit_llms, "", "");
}

/// Write the static HTML site, code index, search page, Wasm playground, optional Markdown /
/// `llms.txt`, and optional staged `super-c.wasm` + `std-bundle.json` into `out_dir`.
/// Errors: returns 1 on directory, bundle, or file write error, 0 on success.
pub(package) fn write_site_with_opts(
    site: &model::DocSite,
    out_dir: str,
    emit_markdown: bool,
    emit_llms: bool,
    wasm_path: str,
    std_dir: str,
) i32 {
    if pfs::mkdir_all(out_dir).is_err() {
        eprintln("doc: failed to create output directory '{}'", out_dir);
        return 1;
    }
    let has_wasm = wasm_path.len() != 0;
    let tree = build_mod_tree(site, 0);
    let idx_html = render_index_html(site, &tree);
    let idx_path = join_path(out_dir, "index.html");
    if !write_out(&idx_path, &idx_html) {
        return 1;
    }
    let code_html = render_code_index_html(site, &tree);
    let code_path = join_path(out_dir, "code.html");
    if !write_out(&code_path, &code_html) {
        return 1;
    }
    let search_html = render_search_page_html(site);
    let search_path = join_path(out_dir, "search.html");
    if !write_out(&search_path, &search_html) {
        return 1;
    }
    let play_html = render_play_page_html(site, has_wasm);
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
            let ghtml = render_guide_html(site, &tree, gi, emit_markdown);
            let gp = join_path(out_dir, &site.guides.at(gi).page);
            if !write_out(&gp, &ghtml) {
                return 1;
            }
        }
    }
    for mi in 0..site.modules.len() {
        let mhtml = render_module_html(site, &tree, mi);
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
    if has_wasm && play::stage_wasm_bundle(out_dir, wasm_path, std_dir) != 0 {
        return 1;
    }
    return 0;
}
