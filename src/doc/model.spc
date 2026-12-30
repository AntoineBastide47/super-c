// Documentation IR (`DocSite`) built from a loaded `loader::Package` AST.
// Walks active modules and declarations in sorted order, attaches `extend` methods and interface
// conformances to owning types, parses `///` docs via `doc::extract`, and indexes symbols for O(1)
// intra-doc link resolution.
import ast::ast as ast;
import doc::extract as ext;
import module::loader as loader;
import std::platform::fs as pfs;

pub(package) const ITEM_STRUCT: u8 = 0;
pub(package) const ITEM_UNION: u8 = 1;
pub(package) const ITEM_ENUM: u8 = 2;
pub(package) const ITEM_INTERFACE: u8 = 3;
pub(package) const ITEM_FN: u8 = 4;
pub(package) const ITEM_METHOD: u8 = 5;
pub(package) const ITEM_TYPE: u8 = 6;
pub(package) const ITEM_CONST: u8 = 7;
pub(package) const ITEM_STATIC: u8 = 8;

pub(package) const fn item_kind_name(kind: u8) str<'static> {
    return if kind == ITEM_STRUCT {
        "struct"
    } else if kind == ITEM_UNION {
        "union"
    } else if kind == ITEM_ENUM {
        "enum"
    } else if kind == ITEM_INTERFACE {
        "interface"
    } else if kind == ITEM_FN {
        "fn"
    } else if kind == ITEM_METHOD {
        "method"
    } else if kind == ITEM_TYPE {
        "type"
    } else if kind == ITEM_CONST {
        "const"
    } else if kind == ITEM_STATIC {
        "static"
    } else {
        "item"
    };
}

/// Documented struct or union field extracted into the documentation model.
pub(package) struct DocField {
    pub(package) name: String,
    pub(package) vis: String,
    pub(package) ty: String,
    pub(package) default_val: String,
    pub(package) doc: ext::DocComment,
    pub(package) line: u32,
}

/// Documented enum variant with optional payload type, struct-variant flag, and explicit discriminant.
pub(package) struct DocVariant {
    pub(package) name: String,
    pub(package) payload: String,
    pub(package) struct_payload: bool,
    pub(package) discr: String,
    pub(package) doc: ext::DocComment,
    pub(package) line: u32,
}

/// Documented method belonging to an inherent `extend` block, interface declaration, or conformance.
pub(package) struct DocMethod {
    pub(package) name: String,
    pub(package) owner: String,
    pub(package) vis: String,
    pub(package) is_const: bool,
    pub(package) is_unsafe: bool,
    pub(package) is_variadic: bool,
    pub(package) has_default: bool,
    pub(package) generics: String,
    pub(package) params: String,
    pub(package) returns: String,
    pub(package) where_clause: String,
    pub(package) signature: String,
    pub(package) requires: Vector<String>,
    pub(package) ensures: Vector<String>,
    pub(package) doc: ext::DocComment,
    pub(package) file: String,
    pub(package) line: u32,
    pub(package) anchor: String,
}

/// Documented interface conformance (`extend T : Iface`) attached to both the implementing type and interface.
pub(package) struct DocConformance {
    pub(package) target: String,
    pub(package) interface_name: String,
    pub(package) generics: String,
    pub(package) is_unsafe: bool,
    pub(package) methods: Vector<DocMethod>,
    pub(package) file: String,
    pub(package) line: u32,
}

/// Normalized top-level documented declaration (function, struct, union, enum, interface, alias, or const).
pub(package) struct DocItem {
    pub(package) kind: u8,
    pub(package) name: String,
    pub(package) mod_path: String,
    pub(package) vis: String,
    pub(package) is_const: bool,
    pub(package) is_unsafe: bool,
    pub(package) is_sealed: bool,
    pub(package) is_variadic: bool,
    pub(package) has_private_fields: bool,
    pub(package) generics: String,
    pub(package) params: String,
    pub(package) returns: String,
    pub(package) where_clause: String,
    pub(package) bounds: String,
    pub(package) body_type: String,
    pub(package) signature: String,
    pub(package) requires: Vector<String>,
    pub(package) ensures: Vector<String>,
    pub(package) invariants: Vector<String>,
    pub(package) fields: Vector<DocField>,
    pub(package) variants: Vector<DocVariant>,
    pub(package) methods: Vector<DocMethod>,
    pub(package) conformances: Vector<DocConformance>,
    pub(package) doc: ext::DocComment,
    pub(package) file: String,
    pub(package) line: u32,
    pub(package) anchor: String,
}

/// Documented module page containing its header doc comment, slug/page paths, and extracted `DocItem`s.
pub(package) struct DocModule {
    pub(package) path: String,
    pub(package) file: String,
    pub(package) page: String,
    pub(package) slug: String,
    pub(package) is_std: bool,
    pub(package) doc: ext::DocComment,
    pub(package) items: Vector<DocItem>,
}

/// Flattened symbol search index row emitted into search JSON and used for intra-doc link resolution.
pub(package) struct DocSymbolEntry {
    pub(package) qual_name: String,
    pub(package) short_name: String,
    pub(package) mod_path: String,
    pub(package) kind: String,
    pub(package) page: String,
    pub(package) anchor: String,
    pub(package) signature: String,
    pub(package) summary: String,
}

/// Standalone Markdown guide ingested from included `.md` files or directories into the doc site.
pub(package) struct DocGuide {
    pub(package) title: String,
    pub(package) slug: String,
    pub(package) page: String,
    pub(package) rel_path: String,
    pub(package) summary: String,
    pub(package) raw: String,
}

/// Complete documentation site model holding all modules, guides, search symbols, and link-lookup indices.
pub(package) struct DocSite {
    pub(package) name: String,
    pub(package) modules: Vector<DocModule>,
    pub(package) guides: Vector<DocGuide>,
    pub(package) symbols: Vector<DocSymbolEntry>,
    pub(package) exact_index: Map<String, usize>,
    pub(package) short_index: Map<String, usize>,
    pub(package) mod_index: Map<String, usize>,
}

// Deferred `extend` block collected during per-module extraction and attached to its target type after all modules load.
struct PendingExtend {
    mod_path: String,
    target_raw: String,
    target_base: String,
    is_conformance: bool,
    conf: DocConformance,
    methods: Vector<DocMethod>,
}

pub(package) fn empty_site(site_name: str) DocSite {
    let nm = if site_name.len() != 0 {
        site_name
    } else {
        "Documentation"
    };
    return DocSite {
        name: String::from_str(nm),
        modules: Vector::<DocModule>::new(),
        guides: Vector::<DocGuide>::new(),
        symbols: Vector::<DocSymbolEntry>::new(),
        exact_index: Map::<String, usize>::new(),
        short_index: Map::<String, usize>::new(),
        mod_index: Map::<String, usize>::new(),
    };
}

pub(package) fn mod_slug(mod_path: str) String {
    if mod_path.len() == 0 {
        return String::from_str("root");
    }
    let mut out = String::with_capacity(mod_path.len());
    let mut i: usize = 0;
    while i < mod_path.len() {
        let b = mod_path[i];
        if b == b':' && i + 1 < mod_path.len() && mod_path[i + 1] == b':' {
            out.push_byte(b'-');
            i += 2;
        } else if b >= b'a' && b <= b'z' || b >= b'A' && b <= b'Z' || b >= b'0' && b <= b'9' || b == b'_' {
            out.push_byte(b);
            i += 1;
        } else {
            out.push_byte(b'-');
            i += 1;
        }
    }
    if out.len() == 0 {
        return String::from_str("root");
    }
    return out;
}

pub(package) fn mod_page_path(mod_path: str) String {
    let sl = mod_slug(mod_path);
    let mut out = String::from_str("mod/");
    out.push_string(&sl);
    out.push_str(".html");
    return out;
}

fn empty_doc() ext::DocComment {
    return ext::DocComment {
        raw: String::new(),
        summary: String::new(),
        kind: ext::DOC_NONE,
        start: 0,
        end: 0,
        has_trailing: false,
        sections: Vector::<ext::DocSection>::new(),
        links: Vector::<ext::DocLink>::new(),
        fences: Vector::<ext::DocFence>::new(),
    };
}

fn sanitize_anchor_part(s: str) String {
    let mut out = String::with_capacity(s.len());
    for i in 0..s.len() {
        let b = s[i];
        if b >= b'a' && b <= b'z' || b >= b'A' && b <= b'Z' || b >= b'0' && b <= b'9' || b == b'_' || b == b'-' {
            out.push_byte(b);
        } else {
            out.push_byte(b'_');
        }
    }
    return out;
}

fn item_anchor(kind: u8, name: str) String {
    let mut out = String::from_str(item_kind_name(kind));
    out.push_byte(b'.');
    let sn = sanitize_anchor_part(name);
    out.push_string(&sn);
    return out;
}

fn method_anchor(owner: str, name: str) String {
    let mut out = String::from_str("method.");
    let so = sanitize_anchor_part(owner);
    let sn = sanitize_anchor_part(name);
    out.push_string(&so);
    out.push_byte(b'.');
    out.push_string(&sn);
    return out;
}

fn conf_method_anchor(owner: str, iface: str, name: str) String {
    let mut out = String::from_str("method.");
    let so = sanitize_anchor_part(owner);
    let si = sanitize_anchor_part(iface);
    let sn = sanitize_anchor_part(name);
    out.push_string(&so);
    out.push_byte(b'.');
    out.push_string(&si);
    out.push_byte(b'.');
    out.push_string(&sn);
    return out;
}

fn build_line_starts(src: str) Vector<u32> {
    let mut starts = Vector::<u32>::new();
    starts.push(0);
    for i in 0..src.len() {
        if src[i] == b'\n' {
            starts.push((i + 1) as u32);
        }
    }
    return starts;
}

const fn offset_to_line(starts: &Vector<u32>, off: u32) u32 {
    if starts.len() == 0 {
        return 1;
    }
    let mut lo: usize = 0;
    let mut hi = starts.len();
    while lo + 1 < hi {
        let mid = lo + (hi - lo) / 2;
        if *starts.at(mid) <= off {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    return (lo + 1) as u32;
}

fn norm_span(src: str, start: u32, end: u32) String {
    let mut out = String::new();
    let s = start as usize;
    let e = if end as usize > src.len() {
        src.len()
    } else {
        end as usize
    };
    if s >= e {
        return out;
    }
    let mut i = s;
    let mut prev_ws = true;
    while i < e {
        let b = src[i];
        let is_ws = b == b' ' || b == b'\t' || b == b'\n' || b == b'\r';
        if is_ws {
            if !prev_ws {
                out.push_byte(b' ');
                prev_ws = true;
            }
        } else {
            out.push_byte(b);
            prev_ws = false;
        }
        i += 1;
    }
    while out.len() != 0 && out.as_str()[out.len() - 1] == b' ' {
        out.pop_byte();
    }
    return out;
}

fn node_text(a: &ast::Ast, src: str, id: ast::NodeId) String {
    if id == ast::NODE_NONE {
        return String::new();
    }
    let sp = a.at_const(id).span;
    return norm_span(src, sp.start, sp.end);
}

fn list_text(a: &ast::Ast, src: str, nl: ast::NodeList) String {
    let mut out = String::new();
    for i in 0..nl.len {
        if i != 0 {
            out.push_str(", ");
        }
        let nid = a.list(nl)[i as usize];
        let nt = node_text(a, src, nid);
        out.push_string(&nt);
    }
    return out;
}

fn qual_name(mod_path: str, name: str) String {
    if mod_path.len() == 0 {
        return String::from_str(name);
    }
    let mut out = String::from_str(mod_path);
    out.push_str("::");
    out.push_str(name);
    return out;
}

const fn vis_label(vis: u8) str<'static> {
    return if vis == ast::VIS_PUB {
        "pub"
    } else if vis == ast::VIS_PUB_READ {
        "pub(read)"
    } else if vis == ast::VIS_PACKAGE {
        "pub(package)"
    } else if vis == ast::VIS_MODULE {
        "pub(module)"
    } else {
        ""
    };
}

const fn vis_visible(vis: u8, include_private: bool) bool {
    if include_private {
        return true;
    }
    return vis == ast::VIS_PUB || vis == ast::VIS_PUB_READ;
}

fn format_generics(a: &ast::Ast, src: str, owner: ast::NodeId, generics: ast::NodeList) String {
    let lts = a.lifetimes_of(owner);
    let mut out = list_text(a, src, lts);
    let gs = list_text(a, src, generics);
    if gs.len() != 0 {
        if out.len() != 0 {
            out.push_str(", ");
        }
        out.push_string(&gs);
    }
    return out;
}

fn extract_contracts(a: &ast::Ast, src: str, owner: ast::NodeId, kind: u32) Vector<String> {
    let mut out = Vector::<String>::new();
    let (cs, ce) = a.contracts_of(owner);
    for ci in cs..ce {
        let c = a.contracts.at(ci as usize);
        let matches = c.kind == kind || kind == ast::CT_TYPE_INVARIANT && c.kind == ast::CT_INVARIANT;
        if matches && c.expr != ast::NODE_NONE {
            let expr_txt = node_text(a, src, c.expr);
            if c.kind == ast::CT_ENSURES && c.binder != ast::NODE_NONE {
                let mut full = String::from_str("|");
                let btxt = node_text(a, src, c.binder);
                full.push_string(&btxt);
                full.push_str("| ");
                full.push_string(&expr_txt);
                out.push(full);
            } else {
                out.push(expr_txt);
            }
        }
    }
    return out;
}

fn format_params(a: &ast::Ast, src: str, params: ast::NodeList, is_variadic: bool) String {
    let mut out = String::new();
    for i in 0..params.len {
        if i != 0 {
            out.push_str(", ");
        }
        let pid = a.list(params)[i as usize];
        let pd = a.at_const(pid).as_parameter();
        if pd.is_mutable {
            out.push_str("mut ");
        }
        let nm = node_text(a, src, pd.name);
        let ty = node_text(a, src, pd.ty);
        if nm.len() != 0 && ty.len() != 0 {
            out.push_string(&nm);
            out.push_str(": ");
            out.push_string(&ty);
        } else if ty.len() != 0 {
            out.push_string(&ty);
        } else {
            out.push_string(&nm);
        }
    }
    if is_variadic {
        if out.len() != 0 {
            out.push_str(", ");
        }
        out.push_str("...");
    }
    return out;
}

fn format_returns(a: &ast::Ast, src: str, fd: ast::FunctionData) String {
    if fd.named_returns.len > 0 {
        let mut out = String::from_str("(");
        let p = format_params(a, src, fd.named_returns, false);
        out.push_string(&p);
        out.push_byte(b')');
        return out;
    }
    if fd.returns.len == 0 {
        return String::new();
    }
    if fd.returns.len == 1 {
        return node_text(a, src, a.list(fd.returns)[0]);
    }
    let mut out = String::from_str("(");
    let r = list_text(a, src, fd.returns);
    out.push_string(&r);
    out.push_byte(b')');
    return out;
}

fn build_fn_sig(vis: str, fd: ast::FunctionData, name: str, generics: str, params: str, returns: str, where_clause: str) String {
    let mut sig = String::new();
    if vis.len() != 0 {
        sig.push_str(vis);
        sig.push_byte(b' ');
    }
    if fd.is_extern() {
        sig.push_str("extern ");
    }
    if fd.is_unsafe() {
        sig.push_str("unsafe ");
    }
    if fd.is_const() {
        sig.push_str("const ");
    }
    if fd.is_spec() {
        sig.push_str("spec ");
    }
    if fd.is_lemma() {
        sig.push_str("lemma ");
    } else {
        sig.push_str("fn ");
    }
    sig.push_str(name);
    if generics.len() != 0 {
        sig.push_byte(b'<');
        sig.push_str(generics);
        sig.push_byte(b'>');
    }
    sig.push_byte(b'(');
    sig.push_str(params);
    sig.push_byte(b')');
    if returns.len() != 0 {
        sig.push_byte(b' ');
        sig.push_str(returns);
    }
    if where_clause.len() != 0 {
        sig.push_str(" where ");
        sig.push_str(where_clause);
    }
    return sig;
}

fn extract_method(
    a: &ast::Ast,
    src: str,
    starts: &Vector<u32>,
    file: str,
    owner: str,
    id: ast::NodeId,
    include_private: bool,
) DocMethod {
    let fd = a.ext(id).function;
    let sp = a.at_const(id).span;
    let nm = node_text(a, src, fd.name);
    let vis = vis_label(fd.vis);
    let generics = format_generics(a, src, id, fd.generics);
    let params = format_params(a, src, fd.params, fd.is_variadic());
    let returns = format_returns(a, src, fd);
    let wc = list_text(a, src, fd.where_clause);
    let sig = build_fn_sig(vis, fd, &nm, &generics, &params, &returns, &wc);
    let anc = method_anchor(owner, &nm);
    return DocMethod {
        name: nm,
        owner: String::from_str(owner),
        vis: String::from_str(vis),
        is_const: fd.is_const(),
        is_unsafe: fd.is_unsafe(),
        is_variadic: fd.is_variadic(),
        has_default: fd.body != ast::NODE_NONE,
        generics: generics,
        params: params,
        returns: returns,
        where_clause: wc,
        signature: sig,
        requires: extract_contracts(a, src, id, ast::CT_REQUIRES),
        ensures: extract_contracts(a, src, id, ast::CT_ENSURES),
        doc: ext::extract_decl_doc(src, sp.start, sp.end, !include_private),
        file: String::from_str(file),
        line: offset_to_line(starts, sp.start),
        anchor: anc,
    };
}

fn base_type_name(ty_text: str) String {
    let mut end = ty_text.len();
    for i in 0..ty_text.len() {
        let b = ty_text[i];
        if b == b'<' || b == b'(' || b == b'[' || b == b' ' {
            end = i;
            break;
        }
    }
    let head = ty_text.slice(0, end);
    let mut start: usize = 0;
    let mut i: usize = 0;
    while i + 1 < head.len() {
        if head[i] == b':' && head[i + 1] == b':' {
            start = i + 2;
            i += 2;
        } else {
            i += 1;
        }
    }
    return String::from_str(head.slice(start, head.len()));
}

fn type_mod_prefix(ty_text: str) String {
    let mut end = ty_text.len();
    for i in 0..ty_text.len() {
        let b = ty_text[i];
        if b == b'<' || b == b'(' || b == b'[' || b == b' ' {
            end = i;
            break;
        }
    }
    let head = ty_text.slice(0, end);
    let mut last_sep: i64 = -1;
    let mut i: usize = 0;
    while i + 1 < head.len() {
        if head[i] == b':' && head[i + 1] == b':' {
            last_sep = i as i64;
            i += 2;
        } else {
            i += 1;
        }
    }
    if last_sep < 0 {
        return String::new();
    }
    return String::from_str(head.slice(0, last_sep as usize));
}

fn method_cmp(a: &DocMethod, b: &DocMethod) i32 {
    let c = a.name.cmp(&b.name);
    if c != 0 {
        return c;
    }
    if a.line < b.line {
        return -1;
    }
    if a.line > b.line {
        return 1;
    }
    return 0;
}

fn conf_cmp(a: &DocConformance, b: &DocConformance) i32 {
    let c = a.interface_name.cmp(&b.interface_name);
    if c != 0 {
        return c;
    }
    if a.line < b.line {
        return -1;
    }
    if a.line > b.line {
        return 1;
    }
    return 0;
}

fn item_cmp(a: &DocItem, b: &DocItem) i32 {
    if a.kind < b.kind {
        return -1;
    }
    if a.kind > b.kind {
        return 1;
    }
    let c = a.name.cmp(&b.name);
    if c != 0 {
        return c;
    }
    if a.line < b.line {
        return -1;
    }
    if a.line > b.line {
        return 1;
    }
    return 0;
}

fn mod_cmp(a: &DocModule, b: &DocModule) i32 {
    return a.path.cmp(&b.path);
}

// Extract all visible declarations, fields, variants, contracts, and doc comments from module `m`
// into a `DocModule`, deferring `extend` blocks into `pending` for cross-module attachment and
// guarding against attributing the first item's doc comment as a module header.
fn extract_one_module(m: &loader::Module, include_private: bool, pending: &mut Vector<PendingExtend>) DocModule {
    let a = m.ast.get_ref();
    let src = m.orig_source();
    let starts = build_line_starts(src);
    let mut mod_doc = ext::extract_module_header(src);
    let mut items = Vector::<DocItem>::new();
    let mut first_item_doc_start: u32 = 0xFFFFFFFF;
    let mut first_item_doc_end: u32 = 0;

    if a.root != ast::NODE_NONE {
        let decls = a.at_const(a.root).as_data.program.items;
        for di in 0..decls.len {
            let id = a.list(decls)[di as usize];
            let n = a.at_const(id);
            if n.span.start as usize > src.len() {
                continue;
            }
            switch n.kind {
                ast::NodeKind::NODE_FUNCTION => {
                    let fd = a.ext(id).function;
                    if !vis_visible(fd.vis, include_private) || fd.is_ghost() && !include_private {
                        continue;
                    }
                    let nm = node_text(a, src, fd.name);
                    let vis = vis_label(fd.vis);
                    let generics = format_generics(a, src, id, fd.generics);
                    let params = format_params(a, src, fd.params, fd.is_variadic());
                    let returns = format_returns(a, src, fd);
                    let wc = list_text(a, src, fd.where_clause);
                    let sig = build_fn_sig(vis, fd, &nm, &generics, &params, &returns, &wc);
                    let doc = ext::extract_decl_doc(src, n.span.start, n.span.end, !include_private);
                    if doc.kind != ext::DOC_NONE && doc.start < first_item_doc_start {
                        first_item_doc_start = doc.start;
                        first_item_doc_end = doc.end;
                    }
                    let anc = item_anchor(ITEM_FN, &nm);
                    items.push(
                        DocItem {
                            kind: ITEM_FN,
                            name: nm,
                            mod_path: m.path.clone(),
                            vis: String::from_str(vis),
                            is_const: fd.is_const(),
                            is_unsafe: fd.is_unsafe(),
                            is_sealed: false,
                            is_variadic: fd.is_variadic(),
                            has_private_fields: false,
                            generics: generics,
                            params: params,
                            returns: returns,
                            where_clause: wc,
                            bounds: String::new(),
                            body_type: String::new(),
                            signature: sig,
                            requires: extract_contracts(a, src, id, ast::CT_REQUIRES),
                            ensures: extract_contracts(a, src, id, ast::CT_ENSURES),
                            invariants: Vector::<String>::new(),
                            fields: Vector::<DocField>::new(),
                            variants: Vector::<DocVariant>::new(),
                            methods: Vector::<DocMethod>::new(),
                            conformances: Vector::<DocConformance>::new(),
                            doc: doc,
                            file: m.file.clone(),
                            line: offset_to_line(&starts, n.span.start),
                            anchor: anc,
                        },
                    );
                },
                ast::NodeKind::NODE_STRUCT => {
                    let agg = a.ext_agg(id);
                    if !vis_visible(agg.vis, include_private) {
                        continue;
                    }
                    let nm = node_text(a, src, agg.name);
                    let vis = vis_label(agg.vis);
                    let generics = format_generics(a, src, id, agg.generics);
                    let kind = if agg.is_union {
                        ITEM_UNION
                    } else {
                        ITEM_STRUCT
                    };
                    let mut fields = Vector::<DocField>::new();
                    let mut non_pub = false;
                    for fi in 0..agg.members.len {
                        let fid = a.list(agg.members)[fi as usize];
                        let fn2 = a.at_const(fid);
                        if fn2.kind != ast::NodeKind::NODE_FIELD || fn2.span.start as usize > src.len() {
                            continue;
                        }
                        let fd = fn2.as_data.field;
                        if fd.vis != ast::VIS_PUB {
                            non_pub = true;
                        }
                        if vis_visible(fd.vis, include_private) {
                            fields.push(
                                DocField {
                                    name: node_text(a, src, fd.name),
                                    vis: String::from_str(vis_label(fd.vis)),
                                    ty: node_text(a, src, fd.ty),
                                    default_val: node_text(a, src, fd.value),
                                    doc: ext::extract_decl_doc(src, fn2.span.start, fn2.span.end, !include_private),
                                    line: offset_to_line(&starts, fn2.span.start),
                                },
                            );
                        }
                    }
                    let mut sig = String::new();
                    if vis.len() != 0 {
                        sig.push_str(vis);
                        sig.push_byte(b' ');
                    }
                    sig.push_str(item_kind_name(kind));
                    sig.push_byte(b' ');
                    sig.push_string(&nm);
                    if generics.len() != 0 {
                        sig.push_byte(b'<');
                        sig.push_string(&generics);
                        sig.push_byte(b'>');
                    }
                    let doc = ext::extract_decl_doc(src, n.span.start, n.span.end, !include_private);
                    if doc.kind != ext::DOC_NONE && doc.start < first_item_doc_start {
                        first_item_doc_start = doc.start;
                        first_item_doc_end = doc.end;
                    }
                    let anc = item_anchor(kind, &nm);
                    items.push(
                        DocItem {
                            kind: kind,
                            name: nm,
                            mod_path: m.path.clone(),
                            vis: String::from_str(vis),
                            is_const: false,
                            is_unsafe: false,
                            is_sealed: false,
                            is_variadic: false,
                            has_private_fields: non_pub,
                            generics: generics,
                            params: String::new(),
                            returns: String::new(),
                            where_clause: String::new(),
                            bounds: String::new(),
                            body_type: String::new(),
                            signature: sig,
                            requires: Vector::<String>::new(),
                            ensures: Vector::<String>::new(),
                            invariants: extract_contracts(a, src, id, ast::CT_TYPE_INVARIANT),
                            fields: fields,
                            variants: Vector::<DocVariant>::new(),
                            methods: Vector::<DocMethod>::new(),
                            conformances: Vector::<DocConformance>::new(),
                            doc: doc,
                            file: m.file.clone(),
                            line: offset_to_line(&starts, n.span.start),
                            anchor: anc,
                        },
                    );
                },
                ast::NodeKind::NODE_ENUM => {
                    let agg = a.ext_agg(id);
                    if !vis_visible(agg.vis, include_private) {
                        continue;
                    }
                    let nm = node_text(a, src, agg.name);
                    let vis = vis_label(agg.vis);
                    let generics = format_generics(a, src, id, agg.generics);
                    let mut vars = Vector::<DocVariant>::new();
                    for vi in 0..agg.members.len {
                        let vid = a.list(agg.members)[vi as usize];
                        let vn = a.at_const(vid);
                        if vn.kind != ast::NodeKind::NODE_VARIANT || vn.span.start as usize > src.len() {
                            continue;
                        }
                        let vd = vn.as_variant();
                        vars.push(
                            DocVariant {
                                name: node_text(a, src, vd.name),
                                payload: list_text(a, src, vd.payload),
                                struct_payload: vd.struct_payload,
                                discr: node_text(a, src, vd.value),
                                doc: ext::extract_decl_doc(src, vn.span.start, vn.span.end, !include_private),
                                line: offset_to_line(&starts, vn.span.start),
                            },
                        );
                    }
                    let mut sig = String::new();
                    if vis.len() != 0 {
                        sig.push_str(vis);
                        sig.push_byte(b' ');
                    }
                    sig.push_str("enum ");
                    sig.push_string(&nm);
                    if generics.len() != 0 {
                        sig.push_byte(b'<');
                        sig.push_string(&generics);
                        sig.push_byte(b'>');
                    }
                    let doc = ext::extract_decl_doc(src, n.span.start, n.span.end, !include_private);
                    if doc.kind != ext::DOC_NONE && doc.start < first_item_doc_start {
                        first_item_doc_start = doc.start;
                        first_item_doc_end = doc.end;
                    }
                    let anc = item_anchor(ITEM_ENUM, &nm);
                    items.push(
                        DocItem {
                            kind: ITEM_ENUM,
                            name: nm,
                            mod_path: m.path.clone(),
                            vis: String::from_str(vis),
                            is_const: false,
                            is_unsafe: false,
                            is_sealed: false,
                            is_variadic: false,
                            has_private_fields: false,
                            generics: generics,
                            params: String::new(),
                            returns: String::new(),
                            where_clause: String::new(),
                            bounds: String::new(),
                            body_type: String::new(),
                            signature: sig,
                            requires: Vector::<String>::new(),
                            ensures: Vector::<String>::new(),
                            invariants: extract_contracts(a, src, id, ast::CT_TYPE_INVARIANT),
                            fields: Vector::<DocField>::new(),
                            variants: vars,
                            methods: Vector::<DocMethod>::new(),
                            conformances: Vector::<DocConformance>::new(),
                            doc: doc,
                            file: m.file.clone(),
                            line: offset_to_line(&starts, n.span.start),
                            anchor: anc,
                        },
                    );
                },
                ast::NodeKind::NODE_INTERFACE => {
                    let itf = a.ext(id).interface_def;
                    if !vis_visible(itf.vis, include_private) {
                        continue;
                    }
                    let nm = node_text(a, src, itf.name);
                    let vis = vis_label(itf.vis);
                    let generics = format_generics(a, src, id, itf.generics);
                    let bounds = list_text(a, src, itf.bounds);
                    let sealed = itf.is_sealed != 0;
                    let mut meths = Vector::<DocMethod>::new();
                    for ii in 0..itf.items.len {
                        let iid = a.list(itf.items)[ii as usize];
                        let in2 = a.at_const(iid);
                        if in2.kind == ast::NodeKind::NODE_FUNCTION && in2.span.start as usize <= src.len() {
                            meths.push(extract_method(a, src, &starts, &m.file, &nm, iid, include_private));
                        }
                    }
                    let mut sig = String::new();
                    if vis.len() != 0 {
                        sig.push_str(vis);
                        sig.push_byte(b' ');
                    }
                    if sealed {
                        sig.push_str("sealed ");
                    }
                    sig.push_str("interface ");
                    sig.push_string(&nm);
                    if generics.len() != 0 {
                        sig.push_byte(b'<');
                        sig.push_string(&generics);
                        sig.push_byte(b'>');
                    }
                    if bounds.len() != 0 {
                        sig.push_str(": ");
                        sig.push_string(&bounds);
                    }
                    let doc = ext::extract_decl_doc(src, n.span.start, n.span.end, !include_private);
                    if doc.kind != ext::DOC_NONE && doc.start < first_item_doc_start {
                        first_item_doc_start = doc.start;
                        first_item_doc_end = doc.end;
                    }
                    let anc = item_anchor(ITEM_INTERFACE, &nm);
                    items.push(
                        DocItem {
                            kind: ITEM_INTERFACE,
                            name: nm,
                            mod_path: m.path.clone(),
                            vis: String::from_str(vis),
                            is_const: false,
                            is_unsafe: false,
                            is_sealed: sealed,
                            is_variadic: false,
                            has_private_fields: false,
                            generics: generics,
                            params: String::new(),
                            returns: String::new(),
                            where_clause: String::new(),
                            bounds: bounds,
                            body_type: String::new(),
                            signature: sig,
                            requires: Vector::<String>::new(),
                            ensures: Vector::<String>::new(),
                            invariants: Vector::<String>::new(),
                            fields: Vector::<DocField>::new(),
                            variants: Vector::<DocVariant>::new(),
                            methods: meths,
                            conformances: Vector::<DocConformance>::new(),
                            doc: doc,
                            file: m.file.clone(),
                            line: offset_to_line(&starts, n.span.start),
                            anchor: anc,
                        },
                    );
                },
                ast::NodeKind::NODE_TYPE_ALIAS => {
                    let td = n.as_data.type_alias;
                    if !vis_visible(td.vis, include_private) {
                        continue;
                    }
                    let nm = node_text(a, src, td.name);
                    let vis = vis_label(td.vis);
                    let generics = format_generics(a, src, id, td.generics);
                    let bty = node_text(a, src, td.ty);
                    let mut sig = String::new();
                    if vis.len() != 0 {
                        sig.push_str(vis);
                        sig.push_byte(b' ');
                    }
                    sig.push_str("type ");
                    sig.push_string(&nm);
                    if generics.len() != 0 {
                        sig.push_byte(b'<');
                        sig.push_string(&generics);
                        sig.push_byte(b'>');
                    }
                    sig.push_str(" = ");
                    sig.push_string(&bty);
                    let doc = ext::extract_decl_doc(src, n.span.start, n.span.end, !include_private);
                    if doc.kind != ext::DOC_NONE && doc.start < first_item_doc_start {
                        first_item_doc_start = doc.start;
                        first_item_doc_end = doc.end;
                    }
                    let anc = item_anchor(ITEM_TYPE, &nm);
                    items.push(
                        DocItem {
                            kind: ITEM_TYPE,
                            name: nm,
                            mod_path: m.path.clone(),
                            vis: String::from_str(vis),
                            is_const: false,
                            is_unsafe: false,
                            is_sealed: false,
                            is_variadic: false,
                            has_private_fields: false,
                            generics: generics,
                            params: String::new(),
                            returns: String::new(),
                            where_clause: String::new(),
                            bounds: String::new(),
                            body_type: bty,
                            signature: sig,
                            requires: Vector::<String>::new(),
                            ensures: Vector::<String>::new(),
                            invariants: Vector::<String>::new(),
                            fields: Vector::<DocField>::new(),
                            variants: Vector::<DocVariant>::new(),
                            methods: Vector::<DocMethod>::new(),
                            conformances: Vector::<DocConformance>::new(),
                            doc: doc,
                            file: m.file.clone(),
                            line: offset_to_line(&starts, n.span.start),
                            anchor: anc,
                        },
                    );
                },
                ast::NodeKind::NODE_CONST => {
                    let cd = n.as_const_def();
                    if cd.is_local || !vis_visible(cd.vis, include_private) {
                        continue;
                    }
                    let nm = node_text(a, src, cd.name);
                    let vis = vis_label(cd.vis);
                    let ty = node_text(a, src, cd.ty);
                    let val = node_text(a, src, cd.value);
                    let kind = if cd.is_static_mut {
                        ITEM_STATIC
                    } else {
                        ITEM_CONST
                    };
                    let mut sig = String::new();
                    if vis.len() != 0 {
                        sig.push_str(vis);
                        sig.push_byte(b' ');
                    }
                    if cd.is_extern {
                        sig.push_str("extern ");
                    }
                    if cd.is_static_mut {
                        sig.push_str("static mut ");
                    } else {
                        sig.push_str("const ");
                    }
                    sig.push_string(&nm);
                    if ty.len() != 0 {
                        sig.push_str(": ");
                        sig.push_string(&ty);
                    }
                    if val.len() != 0 {
                        sig.push_str(" = ");
                        sig.push_string(&val);
                    }
                    let doc = ext::extract_decl_doc(src, n.span.start, n.span.end, !include_private);
                    if doc.kind != ext::DOC_NONE && doc.start < first_item_doc_start {
                        first_item_doc_start = doc.start;
                        first_item_doc_end = doc.end;
                    }
                    let anc = item_anchor(kind, &nm);
                    items.push(
                        DocItem {
                            kind: kind,
                            name: nm,
                            mod_path: m.path.clone(),
                            vis: String::from_str(vis),
                            is_const: !cd.is_static_mut,
                            is_unsafe: cd.is_static_mut,
                            is_sealed: false,
                            is_variadic: false,
                            has_private_fields: false,
                            generics: String::new(),
                            params: String::new(),
                            returns: String::new(),
                            where_clause: String::new(),
                            bounds: String::new(),
                            body_type: ty,
                            signature: sig,
                            requires: Vector::<String>::new(),
                            ensures: Vector::<String>::new(),
                            invariants: Vector::<String>::new(),
                            fields: Vector::<DocField>::new(),
                            variants: Vector::<DocVariant>::new(),
                            methods: Vector::<DocMethod>::new(),
                            conformances: Vector::<DocConformance>::new(),
                            doc: doc,
                            file: m.file.clone(),
                            line: offset_to_line(&starts, n.span.start),
                            anchor: anc,
                        },
                    );
                },
                ast::NodeKind::NODE_EXTEND => {
                    let ed = a.ext_extend(id);
                    let tgt = node_text(a, src, ed.target_type);
                    let base = base_type_name(&tgt);
                    let e_gens = format_generics(a, src, id, ed.generics);
                    if ed.interface_type != ast::NODE_NONE {
                        let it = node_text(a, src, ed.interface_type);
                        let mut meths = Vector::<DocMethod>::new();
                        for ii in 0..ed.items.len {
                            let iid = a.list(ed.items)[ii as usize];
                            let in2 = a.at_const(iid);
                            if in2.kind == ast::NodeKind::NODE_FUNCTION && in2.span.start as usize <= src.len() {
                                let fd = a.ext(iid).function;
                                if fd.is_ghost() && !include_private {
                                    continue;
                                }
                                let mut dm = extract_method(a, src, &starts, &m.file, &base, iid, include_private);
                                dm.anchor = conf_method_anchor(&base, &it, &dm.name);
                                meths.push(dm);
                            }
                        }
                        let conf = DocConformance {
                            target: tgt.clone(),
                            interface_name: it,
                            generics: e_gens,
                            is_unsafe: ed.is_unsafe,
                            methods: meths,
                            file: m.file.clone(),
                            line: offset_to_line(&starts, n.span.start),
                        };
                        pending.push(
                            PendingExtend {
                                mod_path: m.path.clone(),
                                target_raw: tgt,
                                target_base: base,
                                is_conformance: true,
                                conf: conf,
                                methods: Vector::<DocMethod>::new(),
                            },
                        );
                    } else {
                        let mut meths = Vector::<DocMethod>::new();
                        for ii in 0..ed.items.len {
                            let iid = a.list(ed.items)[ii as usize];
                            let in2 = a.at_const(iid);
                            if in2.kind == ast::NodeKind::NODE_FUNCTION && in2.span.start as usize <= src.len() {
                                let fd = a.ext(iid).function;
                                if !vis_visible(fd.vis, include_private) || fd.is_ghost() && !include_private {
                                    continue;
                                }
                                if fd.is_spec() && src.slice(in2.span.start as usize, src.len()).starts_with(
                                    "invariant",
                                ) {
                                    continue;
                                }
                                meths.push(extract_method(a, src, &starts, &m.file, &base, iid, include_private));
                            }
                        }
                        if meths.len() != 0 {
                            let empty_conf = DocConformance {
                                target: String::new(),
                                interface_name: String::new(),
                                generics: String::new(),
                                is_unsafe: false,
                                methods: Vector::<DocMethod>::new(),
                                file: String::new(),
                                line: 0,
                            };
                            pending.push(
                                PendingExtend {
                                    mod_path: m.path.clone(),
                                    target_raw: tgt,
                                    target_base: base,
                                    is_conformance: false,
                                    conf: empty_conf,
                                    methods: meths,
                                },
                            );
                        }
                    }
                },
                _ => {},
            }
        }
    }

    if mod_doc.kind == ext::DOC_TRIPLE && first_item_doc_start == 0 && mod_doc.end <= first_item_doc_end {
        mod_doc = empty_doc();
    }

    let slug = mod_slug(&m.path);
    let page = mod_page_path(&m.path);
    return DocModule {
        path: m.path.clone(),
        file: m.file.clone(),
        page: page,
        slug: slug,
        is_std: m.pkg == loader::PKG_STD,
        doc: mod_doc,
        items: items,
    };
}

fn find_owner_item(site: &DocSite, ext_mod: str, target_raw: str, target_base: str) (bool, usize, usize) {
    let pref = type_mod_prefix(target_raw);
    if pref.len() != 0 {
        if let Some(mi) = site.mod_index.get(&pref) {
            let m = site.modules.at(*mi);
            for ii in 0..m.items.len() {
                let it = m.items.at(ii);
                if (it.kind == ITEM_STRUCT || it.kind == ITEM_UNION || it.kind == ITEM_ENUM) && it.name.as_str() == target_base {
                    return true, *mi, ii;
                }
            }
        }
    }
    let ext_mod_key = String::from_str(ext_mod);
    if let Some(mi) = site.mod_index.get(&ext_mod_key) {
        let m = site.modules.at(*mi);
        for ii in 0..m.items.len() {
            let it = m.items.at(ii);
            if (it.kind == ITEM_STRUCT || it.kind == ITEM_UNION || it.kind == ITEM_ENUM) && it.name.as_str() == target_base {
                return true, *mi, ii;
            }
        }
    }
    let mut found = false;
    let mut found_mi: usize = 0;
    let mut found_ii: usize = 0;
    for mi in 0..site.modules.len() {
        let m = site.modules.at(mi);
        for ii in 0..m.items.len() {
            let it = m.items.at(ii);
            if (it.kind == ITEM_STRUCT || it.kind == ITEM_UNION || it.kind == ITEM_ENUM) && it.name.as_str() == target_base {
                if found {
                    return false, 0, 0;
                }
                found = true;
                found_mi = mi;
                found_ii = ii;
            }
        }
    }
    return found, found_mi, found_ii;
}

fn attach_extends(site: &mut DocSite, pending: &mut Vector<PendingExtend>) {
    let mut i: usize = 0;
    while i < pending.len() {
        let ext_mod = pending.at(i).mod_path.clone();
        let tgt_raw = pending.at(i).target_raw.clone();
        let tgt_base = pending.at(i).target_base.clone();
        let is_conf = pending.at(i).is_conformance;
        let (ok, omi, oii) = find_owner_item(site, &ext_mod, &tgt_raw, &tgt_base);
        if ok {
            if is_conf {
                let pe = pending.index_mut(i);
                let conf = DocConformance {
                    target: replace(&mut pe.conf.target, String::new()),
                    interface_name: replace(&mut pe.conf.interface_name, String::new()),
                    generics: replace(&mut pe.conf.generics, String::new()),
                    is_unsafe: pe.conf.is_unsafe,
                    methods: replace(&mut pe.conf.methods, Vector::<DocMethod>::new()),
                    file: replace(&mut pe.conf.file, String::new()),
                    line: pe.conf.line,
                };
                site.modules.index_mut(omi).items.index_mut(oii).conformances.push(conf);
            } else {
                let mut meths = replace(&mut pending.index_mut(i).methods, Vector::<DocMethod>::new());
                let owner = site.modules.index_mut(omi).items.index_mut(oii);
                while let Some(dm) = meths.pop() {
                    owner.methods.push(dm);
                }
            }
        } else if !is_conf {
            let key = String::from_str(&ext_mod);
            if let Some(mi) = site.mod_index.get(&key) {
                let target_mi = *mi;
                let mut meths = replace(&mut pending.index_mut(i).methods, Vector::<DocMethod>::new());
                while let Some(mut dm) = meths.pop() {
                    let mut full_name = tgt_base.clone();
                    full_name.push_str("::");
                    full_name.push_string(&dm.name);
                    site.modules.index_mut(target_mi).items.push(
                        DocItem {
                            kind: ITEM_METHOD,
                            name: full_name,
                            mod_path: ext_mod.clone(),
                            vis: replace(&mut dm.vis, String::new()),
                            is_const: dm.is_const,
                            is_unsafe: dm.is_unsafe,
                            is_sealed: false,
                            is_variadic: dm.is_variadic,
                            has_private_fields: false,
                            generics: replace(&mut dm.generics, String::new()),
                            params: replace(&mut dm.params, String::new()),
                            returns: replace(&mut dm.returns, String::new()),
                            where_clause: replace(&mut dm.where_clause, String::new()),
                            bounds: String::new(),
                            body_type: tgt_raw.clone(),
                            signature: replace(&mut dm.signature, String::new()),
                            requires: replace(&mut dm.requires, Vector::<String>::new()),
                            ensures: replace(&mut dm.ensures, Vector::<String>::new()),
                            invariants: Vector::<String>::new(),
                            fields: Vector::<DocField>::new(),
                            variants: Vector::<DocVariant>::new(),
                            methods: Vector::<DocMethod>::new(),
                            conformances: Vector::<DocConformance>::new(),
                            doc: replace(&mut dm.doc, empty_doc()),
                            file: replace(&mut dm.file, String::new()),
                            line: dm.line,
                            anchor: replace(&mut dm.anchor, String::new()),
                        },
                    );
                }
            }
        }
        i += 1;
    }
}

fn register_symbol(site: &mut DocSite, entry: DocSymbolEntry) {
    let idx = site.symbols.len();
    let qk = entry.qual_name.clone();
    let sk = entry.short_name.clone();
    site.symbols.push(entry);
    if site.exact_index.get(&qk).is_none() {
        site.exact_index.insert(qk, idx);
    }
    if sk.len() != 0 && site.short_index.get(&sk).is_none() {
        site.short_index.insert(sk, idx);
    }
}

const fn last_mod_segment(mod_path: str) str {
    let mut start: usize = 0;
    let mut i: usize = 0;
    while i + 1 < mod_path.len() {
        if mod_path[i] == b':' && mod_path[i + 1] == b':' {
            start = i + 2;
            i += 2;
        } else {
            i += 1;
        }
    }
    return mod_path.slice(start, mod_path.len());
}

fn build_symbol_index(site: &mut DocSite) {
    for mi in 0..site.modules.len() {
        let m_path = site.modules.at(mi).path.clone();
        let m_page = site.modules.at(mi).page.clone();
        let m_sum = site.modules.at(mi).doc.summary.clone();
        if m_path.len() != 0 {
            register_symbol(
                site,
                DocSymbolEntry {
                    qual_name: m_path.clone(),
                    short_name: String::from_str(last_mod_segment(&m_path)),
                    mod_path: m_path.clone(),
                    kind: String::from_str("module"),
                    page: m_page.clone(),
                    anchor: String::new(),
                    signature: format("module {}", m_path.as_str()),
                    summary: m_sum,
                },
            );
        }
        let n_items = site.modules.at(mi).items.len();
        for ii in 0..n_items {
            let it_name = site.modules.at(mi).items.at(ii).name.clone();
            let it_kind = site.modules.at(mi).items.at(ii).kind;
            let it_anchor = site.modules.at(mi).items.at(ii).anchor.clone();
            let it_sig = site.modules.at(mi).items.at(ii).signature.clone();
            let it_sum = site.modules.at(mi).items.at(ii).doc.summary.clone();
            register_symbol(
                site,
                DocSymbolEntry {
                    qual_name: qual_name(&m_path, &it_name),
                    short_name: it_name.clone(),
                    mod_path: m_path.clone(),
                    kind: String::from_str(item_kind_name(it_kind)),
                    page: m_page.clone(),
                    anchor: it_anchor,
                    signature: it_sig,
                    summary: it_sum,
                },
            );

            let n_meth = site.modules.at(mi).items.at(ii).methods.len();
            for j in 0..n_meth {
                let mn = site.modules.at(mi).items.at(ii).methods.at(j).name.clone();
                let ma = site.modules.at(mi).items.at(ii).methods.at(j).anchor.clone();
                let ms = site.modules.at(mi).items.at(ii).methods.at(j).signature.clone();
                let msum = site.modules.at(mi).items.at(ii).methods.at(j).doc.summary.clone();
                let mut short_m = it_name.clone();
                short_m.push_str("::");
                short_m.push_string(&mn);
                register_symbol(
                    site,
                    DocSymbolEntry {
                        qual_name: qual_name(&m_path, &short_m),
                        short_name: short_m,
                        mod_path: m_path.clone(),
                        kind: String::from_str("method"),
                        page: m_page.clone(),
                        anchor: ma,
                        signature: ms,
                        summary: msum,
                    },
                );
            }

            let n_conf = site.modules.at(mi).items.at(ii).conformances.len();
            for c in 0..n_conf {
                let n_cm = site.modules.at(mi).items.at(ii).conformances.at(c).methods.len();
                for j in 0..n_cm {
                    let mn = site.modules.at(mi).items.at(ii).conformances.at(c).methods.at(j).name.clone();
                    let ma = site.modules.at(mi).items.at(ii).conformances.at(c).methods.at(j).anchor.clone();
                    let ms = site.modules.at(mi).items.at(ii).conformances.at(c).methods.at(j).signature.clone();
                    let msum = site.modules.at(mi).items.at(ii).conformances.at(c).methods.at(j).doc.summary.clone();
                    let mut short_m = it_name.clone();
                    short_m.push_str("::");
                    short_m.push_string(&mn);
                    let qm = qual_name(&m_path, &short_m);
                    if site.exact_index.get(&qm).is_none() {
                        register_symbol(
                            site,
                            DocSymbolEntry {
                                qual_name: qm,
                                short_name: short_m,
                                mod_path: m_path.clone(),
                                kind: String::from_str("method"),
                                page: m_page.clone(),
                                anchor: ma,
                                signature: ms,
                                summary: msum,
                            },
                        );
                    }
                }
            }
        }
    }
}

/// Build a deterministic `DocSite` from loaded package `p` (skipping synthetic `__*` modules).
pub(package) fn build_site(p: &loader::Package, site_name: str, include_std: bool, include_private: bool) DocSite {
    let mut site = empty_site(site_name);
    let mut pending = Vector::<PendingExtend>::new();

    for mi in 0..p.modules.len() {
        let m = p.modules.at(mi);
        if !m.has_ast || m.backend {
            continue;
        }
        let wanted = m.pkg == loader::PKG_PROJECT || include_std && m.pkg == loader::PKG_STD;
        if !wanted {
            continue;
        }
        if m.path.as_str().starts_with("__") {
            continue;
        }
        let dm = extract_one_module(m, include_private, &mut pending);
        site.modules.push(dm);
    }

    site.modules.sort_by(mod_cmp);
    for mi in 0..site.modules.len() {
        let key = site.modules.at(mi).path.clone();
        site.mod_index.insert(key, mi);
    }

    attach_extends(&mut site, &mut pending);

    for mi in 0..site.modules.len() {
        let m = site.modules.index_mut(mi);
        m.items.sort_by(item_cmp);
        for ii in 0..m.items.len() {
            let it = m.items.index_mut(ii);
            it.methods.sort_by(method_cmp);
            it.conformances.sort_by(conf_cmp);
            for ci in 0..it.conformances.len() {
                it.conformances.index_mut(ci).methods.sort_by(method_cmp);
            }
        }
    }

    build_symbol_index(&mut site);
    return site;
}

fn format_resolved_href(sym: &DocSymbolEntry, cur_mod: str) String {
    if cur_mod.len() == 0 {
        let mut out = sym.page.clone();
        if sym.anchor.len() != 0 {
            out.push_byte(b'#');
            out.push_string(&sym.anchor);
        }
        return out;
    }
    if sym.mod_path.as_str() == cur_mod {
        if sym.anchor.len() == 0 {
            return String::from_str("#top");
        }
        let mut out = String::from_str("#");
        out.push_string(&sym.anchor);
        return out;
    }
    let page = if sym.page.as_str().starts_with("mod/") {
        sym.page.as_str().slice(4, sym.page.len())
    } else {
        sym.page.as_str()
    };
    let mut out = String::from_str(page);
    if sym.anchor.len() != 0 {
        out.push_byte(b'#');
        out.push_string(&sym.anchor);
    }
    return out;
}

/// Resolve an intra-doc link target relative to `cur_mod` (`""` for root `index.html`).
/// Returns empty when unresolved.
pub(package) fn resolve_link(site: &DocSite, cur_mod: str, target: str) String {
    let mut t = target.trim();
    if t.ends_with("()") && t.len() > 2 {
        t = t.slice(0, t.len() - 2);
    }
    if t.len() == 0 {
        return String::new();
    }
    if t.starts_with("self::") {
        t = t.slice(6, t.len());
    } else if t.starts_with("package::") {
        let stripped = String::from_str(t.slice(9, t.len()));
        if let Some(idx) = site.exact_index.get(&stripped) {
            return format_resolved_href(site.symbols.at(*idx), cur_mod);
        }
    }

    if cur_mod.len() != 0 {
        let local_key = qual_name(cur_mod, t);
        if let Some(idx) = site.exact_index.get(&local_key) {
            return format_resolved_href(site.symbols.at(*idx), cur_mod);
        }
    }

    let exact_key = String::from_str(t);
    if let Some(idx) = site.exact_index.get(&exact_key) {
        return format_resolved_href(site.symbols.at(*idx), cur_mod);
    }

    if let Some(idx) = site.short_index.get(&exact_key) {
        return format_resolved_href(site.symbols.at(*idx), cur_mod);
    }

    return String::new();
}

fn join_slash(a: str, b: str) String {
    let mut out = String::from_str(a);
    if out.len() != 0 && out.as_str()[out.len() - 1] != b'/' {
        out.push_byte(b'/');
    }
    out.push_str(b);
    return out;
}

const fn guide_eol(b: u8) bool {
    return b == b'\n' || b == b'\r';
}

const fn guide_next_line(s: str, pos: usize) usize {
    let mut p = pos;
    if p < s.len() && s[p] == b'\r' {
        p += 1;
    }
    if p < s.len() && s[p] == b'\n' {
        p += 1;
    }
    return p;
}

const fn count_leading_ticks(line: str) usize {
    let mut n: usize = 0;
    while n < line.len() && line[n] == b'`' {
        n += 1;
    }
    return n;
}

const fn is_ordered_list_prefix(line: str) bool {
    let mut i: usize = 0;
    while i < line.len() && line[i] >= b'0' && line[i] <= b'9' {
        i += 1;
    }
    return i > 0 && i + 1 < line.len() && line[i] == b'.' && line[i + 1] == b' ';
}

const fn is_hr_line(line: str) bool {
    if line.len() < 3 {
        return false;
    }
    let ch = line[0];
    if ch != b'-' && ch != b'*' && ch != b'_' {
        return false;
    }
    let mut count: usize = 0;
    for i in 0..line.len() {
        let b = line[i];
        if b == ch {
            count += 1;
        } else if b != b' ' && b != b'\t' {
            return false;
        }
    }
    return count >= 3;
}

fn guide_stem(rel_path: str) String {
    let mut start: usize = 0;
    for i in 0..rel_path.len() {
        if rel_path[i] == b'/' {
            start = i + 1;
        }
    }
    let base = rel_path.slice(start, rel_path.len());
    if base.ends_with(".md") && base.len() > 3 {
        return String::from_str(base.slice(0, base.len() - 3));
    }
    return String::from_str(base);
}

pub(package) fn guide_slug(rel_path: str) String {
    let stripped = if rel_path.ends_with(".md") && rel_path.len() > 3 {
        rel_path.slice(0, rel_path.len() - 3)
    } else {
        rel_path
    };
    let mut out = String::with_capacity(stripped.len());
    for i in 0..stripped.len() {
        let b = stripped[i];
        if b >= b'a' && b <= b'z' || b >= b'A' && b <= b'Z' || b >= b'0' && b <= b'9' || b == b'_' || b == b'-' {
            out.push_byte(b);
        } else {
            out.push_byte(b'-');
        }
    }
    if out.len() == 0 {
        return String::from_str("guide");
    }
    return out;
}

fn extract_guide_meta(raw: str, rel_path: str) (String, String) {
    let mut title = String::new();
    let mut found_h1 = false;
    let mut after_h1: usize = 0;
    let mut i: usize = 0;
    let mut in_fence = false;
    let mut fence_ticks: usize = 0;

    while i < raw.len() {
        let ls = i;
        while i < raw.len() && !guide_eol(raw[i]) {
            i += 1;
        }
        let trimmed = raw.slice(ls, i).trim();
        let ni = guide_next_line(raw, i);
        let ticks = count_leading_ticks(trimmed);
        if in_fence {
            if ticks >= fence_ticks && trimmed.slice(ticks, trimmed.len()).trim().len() == 0 {
                in_fence = false;
                fence_ticks = 0;
            }
            i = ni;
            continue;
        }
        if ticks >= 3 {
            in_fence = true;
            fence_ticks = ticks;
            i = ni;
            continue;
        }
        if trimmed.starts_with("# ") {
            title = String::from_str(trimmed.slice(2, trimmed.len()).trim());
            found_h1 = true;
            after_h1 = ni;
            break;
        }
        i = ni;
    }

    if !found_h1 || title.len() == 0 {
        title = guide_stem(rel_path);
        if !found_h1 {
            after_h1 = 0;
        }
    }

    let mut summary = String::new();
    let mut in_para = false;
    in_fence = false;
    fence_ticks = 0;
    i = after_h1;
    while i < raw.len() {
        let ls = i;
        while i < raw.len() && !guide_eol(raw[i]) {
            i += 1;
        }
        let trimmed = raw.slice(ls, i).trim();
        let ni = guide_next_line(raw, i);
        let ticks = count_leading_ticks(trimmed);
        if in_fence {
            if ticks >= fence_ticks && trimmed.slice(ticks, trimmed.len()).trim().len() == 0 {
                in_fence = false;
                fence_ticks = 0;
            }
            i = ni;
            continue;
        }
        if ticks >= 3 {
            if in_para {
                break;
            }
            in_fence = true;
            fence_ticks = ticks;
            i = ni;
            continue;
        }
        if trimmed.len() == 0 {
            if in_para {
                break;
            }
            i = ni;
            continue;
        }
        let non_prose = trimmed[0] == b'#' || trimmed[0] == b'|' || trimmed[0] == b'>' || trimmed.starts_with("- ") || trimmed.starts_with(
            "* ",
        ) || trimmed.starts_with("+ ") || is_ordered_list_prefix(trimmed) || is_hr_line(trimmed);
        if non_prose {
            if in_para {
                break;
            }
            i = ni;
            continue;
        }
        if in_para {
            summary.push_byte(b' ');
        }
        summary.push_str(trimmed);
        in_para = true;
        i = ni;
    }

    return title, summary;
}

fn guide_cmp(a: &DocGuide, b: &DocGuide) i32 {
    let a_book = a.rel_path.as_str().starts_with("book/");
    let b_book = b.rel_path.as_str().starts_with("book/");
    if a_book && b_book {
        let a_sum = a.rel_path.as_str() == "book/SUMMARY.md";
        let b_sum = b.rel_path.as_str() == "book/SUMMARY.md";
        if a_sum != b_sum {
            return if a_sum {
                -1
            } else {
                1
            };
        }
    }
    return a.rel_path.cmp(&b.rel_path);
}

fn collect_md_files(base_dir: str, cur_rel: str, out_rels: &mut Vector<String>, depth: u32) i32 {
    if depth > 32 {
        return 0;
    }
    let dir_path = if cur_rel.len() == 0 {
        String::from_str(base_dir)
    } else {
        join_slash(base_dir, cur_rel)
    };
    let opened = pfs::read_dir(&dir_path);
    if opened.is_err() {
        eprintln("doc: cannot read guides directory '{}'", &dir_path);
        return 1;
    }
    let mut d = opened.unwrap();
    let mut names = Vector::<String>::new();
    while let Some(Ok(e)) = d.next() {
        if e.name.len() == 0 || e.name[0] == b'.' {
            continue;
        }
        names.push(String::from_str(e.name));
    }
    names.sort();
    for i in 0..names.len() {
        let nm = names.at(i).as_str();
        let child_rel = if cur_rel.len() == 0 {
            String::from_str(nm)
        } else {
            join_slash(cur_rel, nm)
        };
        let child_full = join_slash(base_dir, &child_rel);
        if let Ok(st) = pfs::stat(&child_full) {
            if st.kind == pfs::FileKind::Dir {
                if collect_md_files(base_dir, &child_rel, out_rels, depth + 1) != 0 {
                    return 1;
                }
            } else if st.kind == pfs::FileKind::File && nm.ends_with(".md") {
                out_rels.push(child_rel);
            }
        }
    }
    return 0;
}

const fn strip_dot_slash(p: str) str {
    let mut s: usize = 0;
    while s + 1 < p.len() && p[s] == b'.' && (p[s + 1] == b'/' || p[s + 1] == b'\\') {
        s += 2;
    }
    return p.slice(s, p.len());
}

fn push_guide_file(site: &mut DocSite, seen: &mut Set<String>, full: str, rel: str) i32 {
    let key = String::from_str(rel);
    if seen.contains(&key) {
        return 0;
    }
    let raw_opt = loader::read_file(full);
    if raw_opt.is_none() {
        eprintln("doc: failed to read guide '{}'", full);
        return 1;
    }
    seen.insert(key);
    let raw = raw_opt.unwrap();
    let (title, summary) = extract_guide_meta(&raw, rel);
    let slug = guide_slug(rel);
    let mut page = String::from_str("guides/");
    page.push_string(&slug);
    page.push_str(".html");
    site.guides.push(
        DocGuide { title: title, slug: slug, page: page, rel_path: String::from_str(rel), summary: summary, raw: raw },
    );
    return 0;
}

/// Load `.md` guides from every directory or `.md` file in `guide_paths` in sorted relative-path
/// order and index them in `site.symbols` for client-side search.
/// Errors: returns 1 if any listed path or discovered guide file cannot be read; 0 on success.
pub(package) fn load_guide_paths(site: &mut DocSite, guide_paths: &Vector<String>) i32 {
    let mut seen = Set::<String>::new();
    for pi in 0..guide_paths.len() {
        let gp = guide_paths.at(pi).as_str();
        let st_res = pfs::stat(gp);
        if st_res.is_err() {
            eprintln("doc: cannot read guide path '{}'", gp);
            return 1;
        }
        let st = st_res.unwrap();
        if st.kind == pfs::FileKind::Dir {
            let mut rels = Vector::<String>::new();
            if collect_md_files(gp, "", &mut rels, 0) != 0 {
                return 1;
            }
            rels.sort();
            for i in 0..rels.len() {
                let rel = rels.at(i).as_str();
                let full = join_slash(gp, rel);
                if push_guide_file(site, &mut seen, &full, rel) != 0 {
                    return 1;
                }
            }
        } else if st.kind == pfs::FileKind::File && gp.ends_with(".md") {
            let rel = strip_dot_slash(gp);
            if push_guide_file(site, &mut seen, gp, rel) != 0 {
                return 1;
            }
        }
    }
    site.guides.sort_by(guide_cmp);
    for gi in 0..site.guides.len() {
        let g = site.guides.at(gi);
        site.symbols.push(
            DocSymbolEntry {
                qual_name: g.title.clone(),
                short_name: g.title.clone(),
                mod_path: String::new(),
                kind: String::from_str("guide"),
                page: g.page.clone(),
                anchor: String::new(),
                signature: g.rel_path.clone(),
                summary: g.summary.clone(),
            },
        );
    }
    return 0;
}

/// Resolve a relative `.md` link from guide `cur_rel` to a sibling `<slug>.html[#frag]` href when
/// it matches another loaded guide; returns empty otherwise.
pub(package) fn resolve_guide_link(site: &DocSite, cur_rel: str, href: str) String {
    let trimmed = href.trim();
    if trimmed.len() == 0 || trimmed.starts_with("http://") || trimmed.starts_with("https://") || trimmed.starts_with(
        "#",
    ) || trimmed.starts_with("/") {
        return String::new();
    }
    let mut hash_pos = trimmed.len();
    for i in 0..trimmed.len() {
        if trimmed[i] == b'#' {
            hash_pos = i;
            break;
        }
    }
    let path_part = trimmed.slice(0, hash_pos);
    let frag_part = trimmed.slice(hash_pos, trimmed.len());
    if !path_part.ends_with(".md") {
        return String::new();
    }

    let mut segs = Vector::<String>::new();
    let mut last_slash: usize = 0;
    let mut has_slash = false;
    for i in 0..cur_rel.len() {
        if cur_rel[i] == b'/' {
            last_slash = i;
            has_slash = true;
        }
    }
    if has_slash {
        let mut s: usize = 0;
        for i in 0..=last_slash {
            if i == last_slash || cur_rel[i] == b'/' {
                if i > s {
                    segs.push(String::from_str(cur_rel.slice(s, i)));
                }
                s = i + 1;
            }
        }
    }

    let mut s: usize = 0;
    for i in 0..=path_part.len() {
        if i == path_part.len() || path_part[i] == b'/' {
            let seg = path_part.slice(s, i);
            if seg.len() != 0 && seg != "." {
                if seg == ".." {
                    if segs.len() == 0 {
                        return String::new();
                    }
                    let _ = segs.pop();
                } else {
                    segs.push(String::from_str(seg));
                }
            }
            s = i + 1;
        }
    }

    let mut norm = String::new();
    for i in 0..segs.len() {
        if i != 0 {
            norm.push_byte(b'/');
        }
        norm.push_string(segs.at(i));
    }

    for gi in 0..site.guides.len() {
        let g = site.guides.at(gi);
        if g.rel_path.as_str() == norm.as_str() {
            let mut out = g.slug.clone();
            out.push_str(".html");
            out.push_str(frag_part);
            return out;
        }
    }
    return String::new();
}
