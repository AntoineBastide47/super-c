// Source-level refactoring framework, built-in refactorings, and structural query predicates.
// Consumes checked Sessions and UTF-8 byte Selections; produces validated WorkspaceEdits and EditedFile previews.
// Callers run refactorings through `prepare` to enforce syntax or semantic non-regression checks before applying.

import api::errors as *;
import api::session as ses;
import api::syntax as syn;
import api::semantic as sem;
import api::source as *;
import lsp::features as feat;
import lsp::analysis as an;
import module::loader as loader;
import driver::emit as emit;
import ast::ast as *;

/// Half-open UTF-8 byte selection `[start, end)` within a single source file.
pub struct Selection {
    /// UTF-8 path of the target source file in the session.
    pub file: String,
    /// Inclusive UTF-8 byte offset of the selection start.
    pub start: u32,
    /// Exclusive UTF-8 byte offset of the selection end (`end == start` for a point cursor).
    pub end: u32,
}

/// Verification gate applied by `prepare` to a refactoring's resulting edits.
@derive(Eq)
pub enum Validation {
    /// Rejects edits that break parsing in any previously valid file.
    Syntax,
    /// Runs `Syntax` validation and rejects edits that increase semantic error count.
    Semantic,
}

/// Source transformation over a checked `Session` and `Selection`.
pub interface Refactoring {
    /// Stable kebab-case identifier for this refactoring.
    fn id(self: &Self) str;

    /// Reports whether the refactoring can be offered at `sel` without computing edits.
    fn applies(self: &mut Self, s: &mut ses::Session, sel: &Selection) bool;

    /// Computes a `WorkspaceEdit` implementing the refactoring with refactoring-specific `params`.
    fn edit(self: &mut Self, s: &mut ses::Session, sel: &Selection, params: str) Result<syn::WorkspaceEdit, ApiError>;
}

/// Validated refactoring result pairing the `WorkspaceEdit` with its previewed file texts.
pub struct Offer {
    /// Multi-file edit plan guarded by expected buffer versions.
    pub edit: syn::WorkspaceEdit,
    /// Post-edit UTF-8 file snapshots validated against `Validation`.
    pub files: Vector<syn::EditedFile>,
}

/// Checks applicability, computes edits, previews modified files, and enforces validation level `v`.
///
/// Errors: `NotChecked` if `s` has no current analysis, `InvalidArgument` if `r` does not apply or
/// edits overlap, and `VerificationFailed` if syntax or semantic validation fails.
pub fn prepare<R: Refactoring>(r: &mut R, s: &mut ses::Session, selection: Selection, params: str, v: Validation) Result<
    Offer,
    ApiError
> {
    let sel = &selection;
    if !s.checked() {
        return Err(ApiError::new(Code::NotChecked, "the session holds no analysis of its current inputs"));
    }
    if !r.applies(s, sel) {
        return Err(
            ApiError::at(Code::InvalidArgument, "the refactoring does not apply here", &sel.file, sel.start, sel.end),
        );
    }
    let e = r.edit(s, sel, params)?;
    let files = e.preview(s)?;
    if v == Validation::Semantic {
        let mut before: usize = 0;
        for d in s.diagnostics()? {
            if d.severity() == ses::SEV_ERROR {
                before += 1;
            }
        }
        let mut paths = Vector::<String>::with_capacity(files.len());
        let mut texts = Vector::<String>::with_capacity(files.len());
        for i in 0..files.len() {
            paths.push(files[i].file.clone());
            texts.push(files[i].text.clone());
        }
        let after = s.errors_with(&paths, &texts)?;
        if after > before {
            return Err(ApiError::new(Code::VerificationFailed, "the edit adds errors"));
        }
    }
    return Ok(Offer { edit: e, files: files });
}

fn module_of(s: &ses::Session, file: str) Result<usize, ApiError> {
    return switch s.module_of(file) {
        Some(m) => Ok(m.index() as usize),
        None => Err(ApiError::at(Code::InvalidArgument, "the file is not part of the analysis", file, 0, 0)),
    };
}

const fn src_of(s: &ses::Session, m: usize) str {
    return s.package().modules[m].source.as_str();
}

const fn line_start(src: str, at: u32) u32 {
    let mut i = at as usize;
    while i > 0 && src.byte_at(i - 1) != b'\n' {
        i -= 1;
    }
    return i as u32;
}

const fn line_end(src: str, at: u32) u32 {
    let mut i = at as usize;
    while i < src.len() && src.byte_at(i) != b'\n' {
        i += 1;
    }
    if i < src.len() {
        i += 1;
    }
    return i as u32;
}

/// Removes unused imports in a module and sorts contiguous import blocks lexicographically.
pub struct OrganizeImports {}

extend OrganizeImports as Refactoring {
    /// Returns `"organize-imports"`.
    pub fn id(self: &Self) str {
        return "organize-imports";
    }

    /// Returns `true` when `sel.file` belongs to the analyzed package.
    pub fn applies(self: &mut Self, s: &mut ses::Session, sel: &Selection) bool {
        return s.module_of(&sel.file).is_some();
    }

    /// Drops unused imports and sorts contiguous import blocks; preserves interleaved layout otherwise.
    pub fn edit(self: &mut Self, s: &mut ses::Session, sel: &Selection, _params: str) Result<
        syn::WorkspaceEdit,
        ApiError
    > {
        let m = module_of(s, &sel.file)?;
        let mut unused = Vector::<NodeId>::new();
        emit::unused_imports(s.package_mut(), m, &mut unused);
        let p = s.package();
        let a = p.modules[m].ast.get_ref();
        let src = src_of(s, m);
        let mut kept = Vector::<String>::new();
        let mut spans = Vector::<(u32, u32)>::new();
        let items = a.at_const(a.root).as_data.program.items;
        for i in 0..items.len {
            let iid = a.list(items)[i as usize];
            if a.at_const(iid).kind != NodeKind::NODE_IMPORT {
                continue;
            }
            let sp = a.at_const(iid).span;
            spans.push((line_start(src, sp.start), line_end(src, sp.end)));
            if !unused.contains(&iid) {
                kept.push(String::from_str(src.slice(sp.start as usize, sp.end as usize)));
            }
        }
        let mut we = syn::WorkspaceEdit::new();
        we.expect(&sel.file, s.version(&sel.file));
        if spans.len() == 0 {
            return Ok(we);
        }
        let mut block = true;
        for k in 1..spans.len() {
            block = block && src.slice(spans[k - 1].1 as usize, spans[k].0 as usize).trim().len() == 0;
        }
        if block {
            kept.sort();
            let mut text = String::new();
            for k in 0..kept.len() {
                text.push_str(&kept[k]);
                text.push_byte(b'\n');
            }
            we.replace(&sel.file, spans[0].0, spans[spans.len() - 1].1, &text);
        } else {
            for k in 0..spans.len() {
                let line = src.slice(spans[k].0 as usize, spans[k].1 as usize);
                let mut drop = true;
                for j in 0..kept.len() {
                    drop = drop && line.trim() != kept[j].as_str();
                }
                if drop {
                    we.replace(&sel.file, spans[k].0, spans[k].1, "");
                }
            }
        }
        return Ok(we);
    }
}

/// Inserts an `import` statement for the identifier under `sel.start`.
pub struct AddImport {}

const fn word_at(src: str, off: u32) str {
    let mut a = off as usize;
    let mut b = off as usize;
    while a > 0 && ident_byte(src.byte_at(a - 1)) {
        a -= 1;
    }
    while b < src.len() && ident_byte(src.byte_at(b)) {
        b += 1;
    }
    return src.slice(a, b);
}

const fn ident_byte(c: u8) bool {
    return c == b'_' || c >= b'a' && c <= b'z' || c >= b'A' && c <= b'Z' || c >= b'0' && c <= b'9';
}

extend AddImport as Refactoring {
    /// Returns `"add-import"`.
    pub fn id(self: &Self) str {
        return "add-import";
    }

    /// Returns `true` when the identifier at `sel.start` has at least one candidate module to import.
    pub fn applies(self: &mut Self, s: &mut ses::Session, sel: &Selection) bool {
        let m = switch s.module_of(&sel.file) {
            Some(md) => md.index() as usize,
            None => {
                return false;
            },
        };
        let name = word_at(src_of(s, m), sel.start);
        return name.len() != 0 && feat::import_candidates(s.package(), m, name).len() != 0;
    }

    /// Inserts `import <module>;` choosing the candidate matching `params`, or the first candidate if empty.
    pub fn edit(self: &mut Self, s: &mut ses::Session, sel: &Selection, params: str) Result<
        syn::WorkspaceEdit,
        ApiError
    > {
        let m = module_of(s, &sel.file)?;
        let name = word_at(src_of(s, m), sel.start);
        let cands = feat::import_candidates(s.package(), m, name);
        let mut path = String::new();
        for i in 0..cands.len() {
            if params.len() == 0 && path.len() == 0 || cands[i].as_str() == params {
                path = cands[i].clone();
            }
        }
        if path.len() == 0 {
            return Err(
                ApiError::at(
                    Code::InvalidArgument,
                    "no module to import declares the name",
                    &sel.file,
                    sel.start,
                    sel.end,
                ),
            );
        }
        let at = feat::import_insert_at(s.package(), m);
        let mut we = syn::WorkspaceEdit::new();
        we.expect(&sel.file, s.version(&sel.file));
        we.replace(&sel.file, at, at, format("import {};\n", path.as_str()).as_str());
        return Ok(we);
    }
}

/// Extracts a selected expression inside a block into a preceding `let` binding.
pub struct ExtractLocal {}

fn extract_site(t: &syn::SyntaxTree, sel: &Selection) Option<(syn::TextRange, syn::TextRange)> {
    let mut n = t.node_at(sel.start);
    let mut found = Option::<syn::Node>::None;
    for _ in 0..1024 {
        let r = n.range();
        if r.start == sel.start && r.end == sel.end {
            found = Some(n);
        }
        if r.start < sel.start || r.end > sel.end {
            break;
        }
        switch n.parent() {
            Some(q) => {
                n = q;
            },
            None => {
                break;
            },
        }
    }
    let e = found?;
    let k = e.kind();
    if k == syn::SyntaxKind::Block || k == syn::SyntaxKind::Let || k == syn::SyntaxKind::Return || k == syn::SyntaxKind::ExpressionStatement || k == syn::SyntaxKind::Function {
        return None;
    }
    let mut st = e;
    for _ in 0..1024 {
        let q = st.parent()?;
        if q.kind() == syn::SyntaxKind::Block {
            return Some((e.range(), st.range()));
        }
        st = q;
    }
    return None;
}

extend ExtractLocal as Refactoring {
    /// Returns `"extract-local"`.
    pub fn id(self: &Self) str {
        return "extract-local";
    }

    /// Returns `true` when `sel` matches an extractable expression node inside a block.
    pub fn applies(self: &mut Self, s: &mut ses::Session, sel: &Selection) bool {
        let t = switch syn::tree_of(s, &sel.file) {
            Ok(t) => t,
            Err(_) => {
                return false;
            },
        };
        return sel.end > sel.start && extract_site(&t, sel).is_some();
    }

    /// Binds the selected expression to `params` (defaulting to `"value"`) before its enclosing statement.
    pub fn edit(self: &mut Self, s: &mut ses::Session, sel: &Selection, params: str) Result<
        syn::WorkspaceEdit,
        ApiError
    > {
        let name = if params.len() == 0 {
            "value"
        } else {
            params
        };
        let t = syn::tree_of(s, &sel.file)?;
        let (er, sr) = switch extract_site(&t, sel) {
            Some(x) => x,
            None => {
                return Err(
                    ApiError::at(
                        Code::InvalidArgument,
                        "the selection names no expression inside a block",
                        &sel.file,
                        sel.start,
                        sel.end,
                    ),
                );
            },
        };
        let text = t.text();
        let ls = line_start(text, sr.start);
        let indent = text.slice(ls as usize, sr.start as usize);
        let mut ins = String::new();
        ins.format_into("let {} = {};\n{}", name, text.slice(er.start as usize, er.end as usize), indent);
        let mut we = syn::WorkspaceEdit::new();
        we.expect(&sel.file, s.version(&sel.file));
        we.replace(&sel.file, sr.start, sr.start, &ins);
        we.replace(&sel.file, er.start, er.end, name);
        return Ok(we);
    }
}

/// Reorders non-`self` parameters of a function and all matching call-site arguments.
pub struct ChangeSignature {}

fn parse_order(params: str, n: usize) Option<Vector<usize>> {
    let mut out = Vector::<usize>::new();
    let mut seen = Vector::<bool>::new();
    seen.resize_default(n);
    for part in params.split(",") {
        let v = part.trim().parse_u64()?;
        if v as usize >= n || seen[v as usize] {
            return None;
        }
        seen[v as usize] = true;
        out.push(v as usize);
    }
    if out.len() != n {
        return None;
    }
    return Some(out);
}

fn fn_at(s: &ses::Session, sel: &Selection) DefId {
    let m = switch s.module_of(&sel.file) {
        Some(md) => md.index() as usize,
        None => {
            return DefId { module: 0, node: NODE_NONE };
        },
    };
    let d = feat::def_at(s.package(), m, sel.start);
    if d.node == NODE_NONE || s.package().modules[d.module as usize].ast.get_ref().at_const(d.node).kind != NodeKind::NODE_FUNCTION {
        return DefId { module: 0, node: NODE_NONE };
    }
    return d;
}

fn joined(texts: &Vector<String>, order: &Vector<usize>, skip: usize) String {
    let mut out = String::new();
    for k in 0..skip {
        if k != 0 {
            out.push_str(", ");
        }
        out.push_str(&texts[k]);
    }
    for k in 0..order.len() {
        if skip + k != 0 {
            out.push_str(", ");
        }
        out.push_str(&texts[skip + order[k]]);
    }
    return out;
}

extend ChangeSignature as Refactoring {
    /// Returns `"change-signature"`.
    pub fn id(self: &Self) str {
        return "change-signature";
    }

    /// Returns `true` when `sel.start` resolves to a function declaration.
    pub fn applies(self: &mut Self, s: &mut ses::Session, sel: &Selection) bool {
        return fn_at(s, sel).node != NODE_NONE;
    }

    /// Permutes non-`self` parameters and call-site arguments according to comma-separated indices in `params`.
    ///
    /// Errors: `InvalidArgument` if `params` is not a permutation of `0..N` or any call site has a
    /// mismatched argument count.
    pub fn edit(self: &mut Self, s: &mut ses::Session, sel: &Selection, params: str) Result<
        syn::WorkspaceEdit,
        ApiError
    > {
        let d = fn_at(s, sel);
        if d.node == NODE_NONE {
            return Err(ApiError::at(Code::InvalidArgument, "no function is named here", &sel.file, sel.start, sel.end));
        }
        let dfile = s.package().modules[d.module as usize].file.clone();
        let mut ptexts = Vector::<String>::new();
        let mut has_self = false;
        let mut prange = syn::TextRange { start: 0, end: 0 };
        {
            let a = s.package().modules[d.module as usize].ast.get_ref();
            let src = src_of(s, d.module as usize);
            let ps = a.ext(d.node).function.params;
            for i in 0..ps.len {
                let pid = a.list(ps)[i as usize];
                let sp = a.at_const(pid).span;
                if i == 0 {
                    prange.start = sp.start;
                    let nm = a.at_const(a.at_const(pid).as_data.parameter.name).span;
                    has_self = src.slice(nm.start as usize, nm.end as usize) == "self";
                }
                prange.end = sp.end;
                ptexts.push(String::from_str(src.slice(sp.start as usize, sp.end as usize)));
            }
        }
        let skip: usize = if has_self {
            1
        } else {
            0
        };
        let order = switch parse_order(params, ptexts.len() - skip) {
            Some(o) => o,
            None => {
                return Err(
                    ApiError::new(
                        Code::InvalidArgument,
                        "the parameters are no permutation of the function's parameters",
                    ),
                );
            },
        };
        let mut we = syn::WorkspaceEdit::new();
        if ptexts.len() != 0 {
            we.replace(&dfile, prange.start, prange.end, joined(&ptexts, &order, skip).as_str());
        }
        an::hydrate_refs(s.package_mut(), d);
        let refs = feat::references_of_def(s.package(), d, false);
        let mut trees = Vector::<syn::SyntaxTree>::new();
        let mut tree_of = Vector::<u32>::new();
        for i in 0..refs.len() {
            let rm = refs[i].module;
            let mut ti = tree_of.len();
            for k in 0..tree_of.len() {
                if tree_of[k] == rm {
                    ti = k;
                }
            }
            if ti == tree_of.len() {
                let md = &s.package().modules[rm as usize];
                trees.push(syn::SyntaxTree::parse(&md.file, md.orig_source()));
                tree_of.push(rm);
            }
            let t = &trees[ti];
            let mut n = t.node_at(refs[i].start);
            let mut call = Option::<syn::Node>::None;
            for _ in 0..64 {
                if let Some(c) = n.as_call() {
                    if let Some(cl) = c.callee() {
                        if cl.range().start <= refs[i].start && refs[i].end <= cl.range().end {
                            call = Some(n);
                        }
                    }
                    break;
                }
                switch n.parent() {
                    Some(q) => {
                        n = q;
                    },
                    None => {
                        break;
                    },
                }
            }
            let cn = switch call {
                Some(c) => c,
                None => {
                    continue;
                },
            };
            let cv = cn.as_call().unwrap();
            let mut atexts = Vector::<String>::new();
            let mut ar = syn::TextRange { start: 0, end: 0 };
            for arg in cv.args() {
                if atexts.len() == 0 {
                    ar.start = arg.range().start;
                }
                ar.end = arg.range().end;
                atexts.push(String::from_str(arg.text()));
            }
            let callee = cv.callee().unwrap();
            let through = has_self && callee.kind() == syn::SyntaxKind::Member && atexts.len() + 1 == ptexts.len();
            let askip = if has_self && !through {
                1 as usize
            } else {
                0 as usize
            };
            if atexts.len() != order.len() + askip {
                return Err(
                    ApiError::at(
                        Code::InvalidArgument,
                        "a call passes another argument count",
                        t.path(),
                        cn.range().start,
                        cn.range().end,
                    ),
                );
            }
            if atexts.len() != 0 {
                we.replace(t.path(), ar.start, ar.end, joined(&atexts, &order, askip).as_str());
            }
        }
        return Ok(we);
    }
}

/// Inserts stub definitions for missing required interface methods inside an `extend` conformance.
pub struct ImplementMembers {}

fn conformance_at(p: &loader::Package, m: usize, off: u32) (NodeId, DefId) {
    let a = p.modules[m].ast.get_ref();
    let mut ext = NODE_NONE;
    let mut blen: u32 = 0xFFFFFFFF;
    let items = a.at_const(a.root).as_data.program.items;
    for i in 0..items.len {
        let iid = a.list(items)[i as usize];
        let nd = a.at_const(iid);
        if nd.kind == NodeKind::NODE_EXTEND && nd.span.start <= off && off < nd.span.end && nd.span.end - nd.span.start < blen {
            ext = iid;
            blen = nd.span.end - nd.span.start;
        }
    }
    if ext == NODE_NONE {
        return (NODE_NONE, DefId { module: 0, node: NODE_NONE });
    }
    let it = a.ext(ext).extend_def.interface_type;
    if it == NODE_NONE || !a.valid(it) {
        return (NODE_NONE, DefId { module: 0, node: NODE_NONE });
    }
    let idf = a.resolution_def(it);
    if idf.node == NODE_NONE || p.modules[idf.module as usize].ast.get_ref().at_const(idf.node).kind != NodeKind::NODE_INTERFACE {
        return (NODE_NONE, DefId { module: 0, node: NODE_NONE });
    }
    return (ext, idf);
}

fn missing_methods(p: &loader::Package, m: usize, ext: NodeId, idf: DefId) Vector<String> {
    let a = p.modules[m].ast.get_ref();
    let src = p.modules[m].source.as_str();
    let mut have = Vector::<String>::new();
    let es = a.ext(ext).extend_def.items;
    for i in 0..es.len {
        let f = a.at_const(a.list(es)[i as usize]);
        if f.kind == NodeKind::NODE_FUNCTION {
            let sp = a.at_const(a.ext_name(a.list(es)[i as usize])).span;
            have.push(String::from_str(src.slice(sp.start as usize, sp.end as usize)));
        }
    }
    let ia = p.modules[idf.module as usize].ast.get_ref();
    let isrc = p.modules[idf.module as usize].source.as_str();
    let mut out = Vector::<String>::new();
    let ms = ia.ext(idf.node).interface_def.items;
    for i in 0..ms.len {
        let f = ia.at_const(ia.list(ms)[i as usize]);
        if f.kind != NodeKind::NODE_FUNCTION || ia.ext(ia.list(ms)[i as usize]).function.body != NODE_NONE {
            continue;
        }
        let sp = ia.at_const(ia.ext_name(ia.list(ms)[i as usize])).span;
        let name = String::from_str(isrc.slice(sp.start as usize, sp.end as usize));
        if !have.contains(&name) {
            out.push(name);
        }
    }
    return out;
}

extend ImplementMembers as Refactoring {
    /// Returns `"implement-members"`.
    pub fn id(self: &Self) str {
        return "implement-members";
    }

    /// Returns `true` when `sel.start` lies inside a conformance block with unimplemented required methods.
    pub fn applies(self: &mut Self, s: &mut ses::Session, sel: &Selection) bool {
        let m = switch s.module_of(&sel.file) {
            Some(md) => md.index() as usize,
            None => {
                return false;
            },
        };
        let (ext, idf) = conformance_at(s.package(), m, sel.start);
        return ext != NODE_NONE && missing_methods(s.package(), m, ext, idf).len() != 0;
    }

    /// Appends method stubs for every required interface method absent from the conformance block.
    pub fn edit(self: &mut Self, s: &mut ses::Session, sel: &Selection, _params: str) Result<
        syn::WorkspaceEdit,
        ApiError
    > {
        let m = module_of(s, &sel.file)?;
        let p = s.package();
        let (ext, idf) = conformance_at(p, m, sel.start);
        if ext == NODE_NONE {
            return Err(ApiError::at(Code::InvalidArgument, "no conformance is here", &sel.file, sel.start, sel.end));
        }
        let names = missing_methods(p, m, ext, idf);
        let mut text = String::new();
        let mut at: u32 = 0;
        for i in 0..names.len() {
            if let Some(st) = feat::iface_stub(p, m, sel.start, &names[i]) {
                at = st.at;
                text.push_string(&st.text);
            }
        }
        let mut we = syn::WorkspaceEdit::new();
        we.expect(&sel.file, s.version(&sel.file));
        if text.len() != 0 {
            we.replace(&sel.file, at, at, &text);
        }
        return Ok(we);
    }
}

/// Moves a top-level declaration to another module and rewrites qualifiers and imports across references.
pub struct MoveItem {}

fn item_at(p: &loader::Package, m: usize, off: u32) NodeId {
    let d = feat::def_at(p, m, off);
    if d.node == NODE_NONE || d.module as usize != m {
        return NODE_NONE;
    }
    let it = p.item_of(d.module, d.node);
    if it == loader::ITEM_NONE || p.idx().items[it as usize].owner != loader::ITEM_NONE {
        return NODE_NONE;
    }
    let k = p.modules[m].ast.get_ref().at_const(d.node).kind;
    if k == NodeKind::NODE_EXTEND || k == NodeKind::NODE_IMPORT {
        return NODE_NONE;
    }
    return d.node;
}

fn item_bytes(p: &loader::Package, m: usize, node: NodeId) (u32, u32) {
    let src = p.modules[m].source.as_str();
    let sp = p.modules[m].ast.get_ref().at_const(node).span;
    let mut start = line_start(src, sp.start);
    for _ in 0..src.len() {
        if start == 0 {
            break;
        }
        let pl = line_start(src, start - 1);
        let line = src.slice(pl as usize, start as usize).trim();
        if !line.starts_with("//") && !line.starts_with("@") {
            break;
        }
        start = pl;
    }
    return (start, line_end(src, sp.end));
}

fn imports_path(p: &loader::Package, m: usize, path: str) bool {
    let a = p.modules[m].ast.get_ref();
    let src = p.modules[m].source.as_str();
    let items = a.at_const(a.root).as_data.program.items;
    for i in 0..items.len {
        let iid = a.list(items)[i as usize];
        if a.at_const(iid).kind == NodeKind::NODE_IMPORT && loader::join_parts(
            a,
            src,
            a.at_const(iid).as_data.import_decl.path,
            "::",
        ).as_str() == path {
            return true;
        }
    }
    return false;
}

const fn last_segment(path: str) str {
    let mut i = path.len();
    while i > 0 && path.byte_at(i - 1) != b':' {
        i -= 1;
    }
    return path.slice(i, path.len());
}

const fn qualifier_start(src: str, at: u32) u32 {
    let mut i = at as usize;
    for _ in 0..64 {
        if i < 2 || src.byte_at(i - 1) != b':' || src.byte_at(i - 2) != b':' {
            break;
        }
        let mut k = i - 2;
        while k > 0 && ident_byte(src.byte_at(k - 1)) {
            k -= 1;
        }
        if k == i - 2 {
            break;
        }
        i = k;
    }
    return i as u32;
}

extend MoveItem as Refactoring {
    /// Returns `"move-item"`.
    pub fn id(self: &Self) str {
        return "move-item";
    }

    /// Returns `true` when `sel.start` names a movable top-level declaration (excluding `extend` and `import`).
    pub fn applies(self: &mut Self, s: &mut ses::Session, sel: &Selection) bool {
        return switch s.module_of(&sel.file) {
            Some(md) => item_at(s.package(), md.index() as usize, sel.start) != NODE_NONE,
            None => false,
        };
    }

    /// Moves the top-level declaration (with leading attributes and comments) into the module file in `params`.
    ///
    /// Errors: `InvalidArgument` if the destination matches the source, the item is non-`pub` with external
    /// references, or an external reference relies on a glob import.
    pub fn edit(self: &mut Self, s: &mut ses::Session, sel: &Selection, params: str) Result<
        syn::WorkspaceEdit,
        ApiError
    > {
        let ma = module_of(s, &sel.file)?;
        let mb = module_of(s, params)?;
        let node = item_at(s.package(), ma, sel.start);
        if node == NODE_NONE || ma == mb {
            return Err(
                ApiError::at(
                    Code::InvalidArgument,
                    "no top-level declaration to move is named here",
                    &sel.file,
                    sel.start,
                    sel.end,
                ),
            );
        }
        let d = DefId { module: ma as ModuleId, node: node };
        an::hydrate_refs(s.package_mut(), d);
        let p = s.package();
        let afile = p.modules[ma].file.clone();
        let bfile = p.modules[mb].file.clone();
        let apath = p.modules[ma].path.clone();
        let bpath = p.modules[mb].path.clone();
        let asrc = p.modules[ma].source.as_str();
        let (istart, iend) = item_bytes(p, ma, node);
        let it = p.item_of(d.module, d.node);
        let public = p.idx().items[it as usize].vis == VIS_PUB;
        let mut we = syn::WorkspaceEdit::new();
        let mut inner = Vector::<Edit>::new();
        let mut needs_a = false;
        {
            let a = p.modules[ma].ast.get_ref();
            let n = a.nnodes();
            for i0 in 1..n {
                let i = a.nth_id(i0);
                let sp = a.at_const(i).span;
                if sp.start < istart || sp.end > iend || !a.valid(i) {
                    continue;
                }
                let rd = a.resolution_def(i);
                if rd.node == NODE_NONE || rd.module as usize != ma && rd.module as usize != mb || rd.node == node {
                    continue;
                }
                let ri = p.item_of(rd.module, rd.node);
                if ri == loader::ITEM_NONE || p.idx().items[ri as usize].owner != loader::ITEM_NONE {
                    continue;
                }
                let k = a.at_const(i).kind;
                if k != NodeKind::NODE_IDENTIFIER && k != NodeKind::NODE_TYPE_PATH {
                    continue;
                }
                let qs = qualifier_start(asrc, sp.start);
                if rd.module as usize == mb {
                    if qs != sp.start {
                        inner.push(Edit { start: qs - istart, end: sp.start - istart, text: String::new() });
                    }
                    continue;
                }
                if qs != sp.start {
                    continue;
                }
                let mut q = String::from_str(last_segment(&apath));
                q.push_str("::");
                inner.push(Edit { start: sp.start - istart, end: sp.start - istart, text: q });
                needs_a = true;
            }
        }
        let mut moved = String::new();
        apply_edits(asrc.slice(istart as usize, iend as usize), &inner, &mut moved)?;
        we.replace(&afile, istart, iend, "");
        let bsrc = p.modules[mb].source.as_str();
        let mut tail = String::new();
        if bsrc.len() != 0 && !bsrc.ends_with("\n") {
            tail.push_byte(b'\n');
        }
        tail.push_byte(b'\n');
        tail.push_string(&moved);
        we.replace(&bfile, bsrc.len() as u32, bsrc.len() as u32, &tail);
        if needs_a && !imports_path(p, mb, &apath) {
            let at = feat::import_insert_at(p, mb);
            we.replace(&bfile, at, at, format("import {};\n", apath.as_str()).as_str());
        }
        let refs = feat::references_of_def(p, d, false);
        let mut importers = Vector::<u32>::new();
        for i in 0..refs.len() {
            let rm = refs[i].module as usize;
            let rsrc = p.modules[rm].source.as_str();
            let rfile = p.modules[rm].file.as_str();
            let r = refs[i];
            if rm == ma && r.start >= istart && r.end <= iend {
                continue;
            }
            let qs = qualifier_start(rsrc, r.start);
            if rm == mb {
                if qs != r.start {
                    we.replace(rfile, qs, r.start, "");
                }
                continue;
            }
            if qs == r.start && rm != ma {
                return Err(
                    ApiError::at(
                        Code::InvalidArgument,
                        "a use names the declaration through a glob import",
                        rfile,
                        r.start,
                        r.end,
                    ),
                );
            }
            if !public {
                return Err(
                    ApiError::at(
                        Code::InvalidArgument,
                        "the declaration is not 'pub' and is used outside itself",
                        rfile,
                        r.start,
                        r.end,
                    ),
                );
            }
            let mut q = String::from_str(last_segment(&bpath));
            q.push_str("::");
            we.replace(rfile, qs, r.start, &q);
            if !imports_path(p, rm, &bpath) && !importers.contains(&(rm as u32)) {
                importers.push(rm as u32);
                let at = feat::import_insert_at(p, rm);
                we.replace(rfile, at, at, format("import {};\n", bpath.as_str()).as_str());
            }
        }
        return Ok(we);
    }
}

/// Named syntax-node captures collected during a structural `find_all` match.
///
/// The matched root node is automatically bound under the empty name `""`.
pub struct Match {
    names: Vector<String>,
    ids: Vector<u32>,
}

extend Match {
    /// Associates `name` with `n`, overwriting any prior binding for `name`.
    pub fn bind(self: &mut Self, name: str, n: syn::Node) {
        for i in 0..self.names.len() {
            if self.names[i].as_str() == name {
                self.ids[i] = n.id();
                return;
            }
        }
        self.names.push(String::from_str(name));
        self.ids.push(n.id());
    }

    /// Looks up the node bound to `name` within syntax tree `t`.
    pub const fn get<'t>(self: &Self, t: &'t syn::SyntaxTree, name: str) Option<syn::Node<'t>> {
        for i in 0..self.names.len() {
            if self.names[i].as_str() == name {
                return t.node(self.ids[i]);
            }
        }
        return None;
    }
}

/// Visits every descendant of `t.root()` in preorder and collects each `Match` for which `pred` returns `true`.
pub fn find_all<F: fn(syn::Node, &mut Match) bool>(t: &syn::SyntaxTree, pred: F) Vector<Match> {
    let mut out = Vector::<Match>::new();
    for n in t.root().descendants() {
        let mut m = Match { names: Vector::<String>::new(), ids: Vector::<u32>::new() };
        if pred(n, &mut m) {
            m.bind("", n);
            out.push(m);
        }
    }
    return out;
}

/// Reports whether syntax node `n` in `file` resolves to symbol `key`.
pub fn refers_to(s: &ses::Session, file: str, n: syn::Node, key: &sem::SymbolKey) bool {
    return switch sem::symbol_at(s, file, n.range().start) {
        Ok(Some(y)) => switch y.key() {
            Some(k) => k.module.as_str() == key.module.as_str() && k.owner.as_str() == key.owner.as_str() && k.kind == key.kind && k.name.as_str() == key.name.as_str() && k.ordinal == key.ordinal,
            None => false,
        },
        _ => false,
    };
}

/// Reports whether syntax node `n` is a call expression whose callee's final identifier resolves to `key`.
pub fn calls(s: &ses::Session, file: str, n: syn::Node, key: &sem::SymbolKey) bool {
    return switch n.as_call() {
        Some(c) => switch c.callee() {
            Some(cl) => refers_to(s, file, last_name(cl), key),
            None => false,
        },
        None => false,
    };
}

fn last_name(n: syn::Node) syn::Node {
    let mut best = n;
    for d in n.descendants() {
        if d.kind() == syn::SyntaxKind::Identifier {
            best = d;
        }
    }
    return best;
}

/// Reports whether syntax node `n` in `file` has a resolved type whose formatted display equals `display`.
pub fn has_type(s: &ses::Session, file: str, n: syn::Node, display: str) bool {
    return switch sem::type_of_range(s, file, n.range().start, n.range().end) {
        Ok(Some(t)) => t.display().as_str() == display,
        _ => false,
    };
}

/// Reports whether any strict ancestor of `n` has syntax kind `k`.
pub fn inside(n: syn::Node, k: syn::SyntaxKind) bool {
    let mut c = n;
    for _ in 0..4096 {
        switch c.parent() {
            Some(q) => {
                if q.kind() == k {
                    return true;
                }
                c = q;
            },
            None => {
                return false;
            },
        }
    }
    return false;
}
