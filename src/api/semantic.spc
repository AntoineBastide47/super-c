// Semantic query API over checked Compiler API sessions (`api::semantic`).
// Provides symbol lookup, stable `SymbolKey` resolution, type rendering and layout, hover,
// references, document/workspace outlines, interface relations, call outgoing sites, and safe rename.
import api::session as ses;
import api::errors as *;
import api::syntax as syn;
import lsp::features as feat;
import lsp::analysis as an;
import module::loader as loader;
import ast::ast as *;
import typechecker::render as rnd;
import ir::layout as lay;

/// Byte range `[start, end)` within `file`.
pub struct Location {
    /// UTF-8 filesystem path of the module containing the span.
    pub file: String,
    /// Inclusive UTF-8 byte offset of the span start in `file`.
    pub start: u32,
    /// Exclusive UTF-8 byte offset of the span end in `file`.
    pub end: u32,
}

/// Classification of a declared or referenced Super-C symbol.
@derive(Eq, Format)
pub enum SymbolKind {
    /// Top-level free function declaration.
    Function,
    /// Associated function or receiver method declared inside an `extend` or `interface` block.
    Method,
    /// Struct aggregate type declaration.
    Struct,
    /// Untagged union aggregate type declaration.
    Union,
    /// Algebraic enum type declaration.
    Enum,
    /// Single variant inside an `enum` declaration.
    Variant,
    /// Named field inside a `struct` or `union` declaration.
    Field,
    /// Interface (trait) declaration.
    Interface,
    /// Type alias declaration (`type Foo = ...`).
    TypeAlias,
    /// Compile-time constant declaration (`const`).
    Const,
    /// Mutable global storage declaration (`static mut`).
    Static,
    /// Formal parameter of a function, method, or closure.
    Param,
    /// Local variable binding (`let` or pattern binding).
    Local,
    /// Generic type, lifetime, or const parameter.
    GenericParam,
    /// Imported or referenced module binding.
    Module,
    /// `extend` block declaration.
    Extend,
    /// Fallback category for AST nodes without a more specific semantic kind.
    Other,
}

/// Revision-independent symbol identifier resolved back to a `Symbol` via `resolve`.
pub struct SymbolKey {
    /// `::`-separated path of the module declaring the symbol.
    pub module: String,
    /// Enclosing owner text (for example, `"Foo"` for fields/variants or `"Foo as Bar"` for methods), or empty for top-level items.
    pub owner: String,
    /// Semantic kind of the addressed symbol.
    pub kind: SymbolKind,
    /// Source identifier of the symbol.
    pub name: String,
    /// 0-based disambiguation index among declarations in `module` sharing `(owner, kind, name)`.
    pub ordinal: u32,
}

/// Borrowed handle to a resolved declaration within a checked `Session`.
pub struct Symbol<'s> {
    s: &'s ses::Session,
    d: DefId,
}

extend<'s> Symbol<'s> as Copy {}

fn module_index(s: &ses::Session, file: str) Result<usize, ApiError> {
    if !s.checked() {
        return Err(ApiError::new(Code::NotChecked, "the session holds no analysis of its current inputs"));
    }
    return switch s.module_of(file) {
        Some(m) => Ok(m.index() as usize),
        None => Err(ApiError::at(Code::InvalidArgument, "the file is not part of the analysis", file, 0, 0)),
    };
}

const fn ast_of(p: &loader::Package, m: u32) &Ast {
    return p.modules[m as usize].ast.get_ref();
}

fn name_text(p: &loader::Package, m: u32, nm: NodeId) str {
    let sp = ast_of(p, m).at_const(nm).span;
    return p.modules[m as usize].source.as_str().slice(sp.start as usize, sp.end as usize);
}

fn loc_of(p: &loader::Package, l: &feat::Loc) Location {
    return Location { file: p.modules[l.module as usize].file.clone(), start: l.start, end: l.end };
}

fn locs_of(p: &loader::Package, ls: &Vector<feat::Loc>) Vector<Location> {
    let mut out = Vector::<Location>::with_capacity(ls.len());
    for i in 0..ls.len() {
        out.push(loc_of(p, &ls[i]));
    }
    return out;
}

extend<'s> Symbol<'s> {
    const fn p(self: &Self) &'s loader::Package {
        return self.s.package();
    }

    fn node(self: &Self) &'s ast::Node {
        return ast_of(self.p(), self.d.module).at_const(self.d.node);
    }

    fn node_ext(self: &Self) &'s ast::NodeExt {
        return ast_of(self.p(), self.d.module).ext(self.d.node);
    }

    /// Return the symbol's source identifier, or empty for anonymous declarations.
    pub fn name(self: &Self) str<'s> {
        let nm = feat::decl_name(ast_of(self.p(), self.d.module), self.d.node);
        if nm == NODE_NONE {
            return "";
        }
        return name_text(self.p(), self.d.module, nm);
    }

    /// Return the semantic `SymbolKind` of this declaration.
    pub fn kind(self: &Self) SymbolKind {
        let p = self.p();
        let n = self.node();
        let it = p.item_of(self.d.module, self.d.node);
        let method = it == loader::ITEM_NONE || p.idx().items[it as usize].kind == loader::ItemKind::IK_METHOD as u8;
        return switch n.kind {
            NODE_FUNCTION => if method {
                Method
            } else {
                Function
            },
            NODE_STRUCT => if unsafe self.node_ext().aggregate.is_union {
                Union
            } else {
                Struct
            },
            NODE_ENUM => Enum,
            NODE_VARIANT => Variant,
            NODE_FIELD => Field,
            NODE_INTERFACE => Interface,
            NODE_TYPE_ALIAS => TypeAlias,
            NODE_CONST => if n.as_const_def().is_static_mut {
                Static
            } else {
                Const
            },
            NODE_PARAMETER => Param,
            NODE_GENERIC_PARAM => GenericParam,
            NODE_IMPORT => Module,
            NODE_LET | NODE_PATTERN_NAME | NODE_IDENTIFIER => Local,
            _ => Other,
        };
    }

    /// Return the `::`-separated path of the module declaring this symbol.
    pub const fn module_path(self: &Self) str<'s> {
        return self.p().modules[self.d.module as usize].path.as_str();
    }

    /// Return the declaration name span, or `None` if the declaring module has no backing file path.
    pub fn location(self: &Self) Option<Location> {
        let p = self.p();
        if p.modules[self.d.module as usize].file.len() == 0 {
            return None;
        }
        let a = ast_of(p, self.d.module);
        let nm = feat::decl_name(a, self.d.node);
        let sp = a.at_const(
            if nm != NODE_NONE {
                nm
            } else {
                self.d.node
            },
        ).span;
        return Some(Location { file: p.modules[self.d.module as usize].file.clone(), start: sp.start, end: sp.end });
    }

    /// Return the formatted declaration signature string.
    pub fn signature(self: &Self) String {
        return feat::decl_signature(self.p(), self.d);
    }

    /// Return the extracted documentation comment text attached to this declaration.
    pub fn doc(self: &Self) String {
        return feat::decl_doc(self.p(), self.d);
    }

    /// Construct a stable `SymbolKey`, or `None` for locals, parameters, modules, extends, and other non-addressable items.
    pub fn key(self: &Self) Option<SymbolKey> {
        let k = self.kind();
        if k == SymbolKind::Local || k == SymbolKind::Param || k == SymbolKind::GenericParam || k == SymbolKind::Module || k == SymbolKind::Extend || k == SymbolKind::Other {
            return None;
        }
        let p = self.p();
        let owner = owner_text(p, self.d);
        let name = String::from_str(self.name());
        let mut ordinal: u32 = 0;
        let it = p.item_of(self.d.module, self.d.node);
        if it != loader::ITEM_NONE {
            let lo = p.idx().mod_items[self.d.module as usize];
            for j in lo..it {
                let o = Symbol { s: self.s, d: DefId { module: self.d.module, node: p.idx().items[j as usize].node } };
                if o.kind() == k && o.name() == name.as_str() && owner_text(p, o.d).as_str() == owner.as_str() {
                    ordinal += 1;
                }
            }
        }
        return Some(
            SymbolKey {
                module: String::from_str(self.module_path()),
                owner: owner,
                kind: k,
                name: name,
                ordinal: ordinal,
            },
        );
    }
}

fn owner_text(p: &loader::Package, d: DefId) String {
    let it = p.item_of(d.module, d.node);
    let a = ast_of(p, d.module);
    let src = p.modules[d.module as usize].source.as_str();
    if it != loader::ITEM_NONE {
        let ow = p.idx().items[it as usize].owner;
        if ow == loader::ITEM_NONE {
            return String::new();
        }
        let e = a.at_const(p.idx().items[ow as usize].node);
        if e.kind != NodeKind::NODE_EXTEND {
            return String::new();
        }
        let ts = a.at_const(a.ext(p.idx().items[ow as usize].node).extend_def.target_type).span;
        let mut out = String::from_str(src.slice(ts.start as usize, ts.end as usize));
        if a.ext(p.idx().items[ow as usize].node).extend_def.interface_type != NODE_NONE {
            let is = a.at_const(a.ext(p.idx().items[ow as usize].node).extend_def.interface_type).span;
            out.push_str(" as ");
            out.push_str(src.slice(is.start as usize, is.end as usize));
        }
        return out;
    }
    let k = a.at_const(d.node).kind;
    if k != NodeKind::NODE_FIELD && k != NodeKind::NODE_VARIANT {
        return String::new();
    }
    let lo = p.idx().mod_items[d.module as usize];
    let hi = p.idx().mod_items[d.module as usize + 1];
    for j in lo..hi {
        let n = a.at_const(p.idx().items[j as usize].node);
        if n.kind != NodeKind::NODE_STRUCT && n.kind != NodeKind::NODE_ENUM {
            continue;
        }
        let ms = a.ext(p.idx().items[j as usize].node).aggregate.members;
        for i in 0..ms.len {
            if a.list(ms)[i as usize] == d.node {
                return String::from_str(name_text(p, d.module, a.ext_name(p.idx().items[j as usize].node)));
            }
        }
    }
    return String::new();
}

pub(package) fn key_of(s: &ses::Session, d: DefId) Option<SymbolKey> {
    return Symbol { s: s, d: d }.key();
}

/// Resolve a `SymbolKey` back to a `Symbol` in checked session `s`, or `None` if absent or unchecked.
pub fn resolve<'s>(s: &'s ses::Session, key: &SymbolKey) Option<Symbol<'s>> {
    if !s.checked() {
        return None;
    }
    let p = s.package();
    let m = p.find(&key.module);
    if m < 0 {
        return None;
    }
    let lo = p.idx().mod_items[m as usize];
    let hi = p.idx().mod_items[m as usize + 1];
    let a = ast_of(p, m as u32);
    for j in lo..hi {
        let node = p.idx().items[j as usize].node;
        let sy = Symbol { s: s, d: DefId { module: m as ModuleId, node: node } };
        if key.kind == SymbolKind::Field || key.kind == SymbolKind::Variant {
            let n = a.at_const(node);
            if (n.kind == NodeKind::NODE_STRUCT || n.kind == NodeKind::NODE_ENUM) && sy.name() == key.owner.as_str() {
                let ms = a.ext(node).aggregate.members;
                for i in 0..ms.len {
                    let md = Symbol { s: s, d: DefId { module: m as ModuleId, node: a.list(ms)[i as usize] } };
                    if md.kind() == key.kind && md.name() == key.name.as_str() {
                        return Some(md);
                    }
                }
            }
            continue;
        }
        if sy.kind() != key.kind || sy.name() != key.name.as_str() {
            continue;
        }
        let k = sy.key();
        if k.is_some() {
            let kk = k.unwrap();
            if kk.owner.as_str() == key.owner.as_str() && kk.ordinal == key.ordinal {
                return Some(sy);
            }
        }
    }
    return None;
}

/// Return the declared or referenced `Symbol` at byte offset `off` in `file`.
/// Errors: `NotChecked` if `s` is unchecked, or `InvalidArgument` if `file` is not in the session.
pub fn symbol_at<'s>(s: &'s ses::Session, file: str, off: u32) Result<Option<Symbol<'s>>, ApiError> {
    let m = module_index(s, file)?;
    let d = feat::target_at(s.package(), m, off);
    if d.node == NODE_NONE {
        return Ok(None);
    }
    return Ok(Some(Symbol { s: s, d: d }));
}

/// Borrowed handle to a checked compiler type within a `Session`.
pub struct TypeView<'s> {
    s: &'s ses::Session,
    m: u32,
    t: TypeId,
}

extend<'s> TypeView<'s> {
    /// Render the type in Super-C source syntax.
    pub fn display(self: &Self) String {
        let p = self.s.package();
        let mut out = String::new();
        rnd::render_type_str(p, ast_of(p, self.m), &p.modules[self.m as usize].source, self.t, &mut out);
        return out;
    }

    /// Return `(size, align)` in bytes for the session's target, or `None` for unsized/generic/error types.
    pub fn layout(self: &Self) Option<(u64, u64)> {
        let mut svc = lay::Svc::new(self.s.package());
        let l = svc.layout(self.m as ModuleId, self.t);
        if !l.ok {
            return None;
        }
        return Some((l.size, l.align));
    }
}

/// Return the inferred or declared type at byte offset `off` in `file`.
/// Errors: `NotChecked` if `s` is unchecked, or `InvalidArgument` if `file` is not in the session.
pub fn type_at<'s>(s: &'s ses::Session, file: str, off: u32) Result<Option<TypeView<'s>>, ApiError> {
    let m = module_index(s, file)?;
    let p = s.package();
    let a = ast_of(p, m as u32);
    let mut id = feat::node_at(a, off);
    if id == NODE_NONE && off > 0 {
        id = feat::node_at(a, off - 1);
    }
    let mut t = TYPE_NONE;
    if id != NODE_NONE && a.valid(id) {
        t = a.type_of(id);
    }
    if t == TYPE_NONE {
        let d = feat::def_at(p, m, off);
        if d.node != NODE_NONE && d.module as usize == m {
            let n = a.at_const(d.node);
            let (ty, value) = switch n.kind {
                NODE_LET => (n.as_data.let_stmt.ty, n.as_data.let_stmt.value),
                NODE_PARAMETER => (n.as_data.parameter.ty, NODE_NONE),
                NODE_FIELD => (n.as_data.field.ty, NODE_NONE),
                NODE_CONST => (n.as_data.const_def.ty, n.as_data.const_def.value),
                _ => (NODE_NONE, NODE_NONE),
            };
            for k in [ty, value] {
                if t == TYPE_NONE && k != NODE_NONE && a.valid(k) {
                    t = a.type_of(k);
                }
            }
        }
    }
    if t == TYPE_NONE {
        return Ok(None);
    }
    return Ok(Some(TypeView { s: s, m: m as u32, t: t }));
}

/// Return the type of the AST node spanning exactly `[start, end)` in `file`, if any.
/// Errors: `NotChecked` if `s` is unchecked, or `InvalidArgument` if `file` is not in the session.
pub fn type_of_range<'s>(s: &'s ses::Session, file: str, start: u32, end: u32) Result<Option<TypeView<'s>>, ApiError> {
    let m = module_index(s, file)?;
    let a = ast_of(s.package(), m as u32);
    let n = a.nnodes();
    for i0 in 1..n {
        let i = a.nth_id(i0);
        let sp = a.at_const(i).span;
        if sp.start == start && sp.end == end && a.valid(i) && a.type_of(i) != TYPE_NONE {
            return Ok(Some(TypeView { s: s, m: m as u32, t: a.type_of(i) }));
        }
    }
    return Ok(None);
}

/// Return formatted hover Markdown (signature, type, and docs) at byte offset `off` in `file`.
/// Errors: `NotChecked` if `s` is unchecked, or `InvalidArgument` if `file` is not in the session.
pub fn hover(s: &ses::Session, file: str, off: u32) Result<Option<String>, ApiError> {
    let m = module_index(s, file)?;
    return Ok(feat::hover(s.package(), m, off));
}

/// Return sorted reference locations for the symbol at `off` in `file` (hydrating closed bodies as needed).
/// Errors: `NotChecked`, `InvalidArgument`, or `Limit` if `opts.result_limit` is exceeded.
pub fn references_at(s: &mut ses::Session, file: str, off: u32, include_decl: bool, opts: &ses::RequestOptions) Result<
    Vector<Location>,
    ApiError
> {
    let m = module_index(s, file)?;
    let d = feat::def_at(s.package(), m, off);
    return refs_of(s, d, include_decl, opts);
}

/// Return sorted reference locations for `key` (hydrating closed bodies as needed).
/// Errors: `NotChecked`, `InvalidArgument` if `key` does not resolve, or `Limit`.
pub fn references_to(s: &mut ses::Session, key: &SymbolKey, include_decl: bool, opts: &ses::RequestOptions) Result<
    Vector<Location>,
    ApiError
> {
    let mut d = DefId { module: 0, node: NODE_NONE };
    if let Some(y) = resolve(s, key) {
        d = y.d;
    }
    if d.node == NODE_NONE {
        return Err(ApiError::new(Code::InvalidArgument, "the key names no declaration of the analysis"));
    }
    return refs_of(s, d, include_decl, opts);
}

fn refs_of(s: &mut ses::Session, d: DefId, include_decl: bool, opts: &ses::RequestOptions) Result<
    Vector<Location>,
    ApiError
> {
    if !s.checked() {
        return Err(ApiError::new(Code::NotChecked, "the session holds no analysis of its current inputs"));
    }
    if d.node == NODE_NONE {
        return Ok(Vector::<Location>::new());
    }
    an::hydrate_refs(s.package_mut(), d);
    let ls = feat::references_of_def(s.package(), d, include_decl);
    let mut out = locs_of(s.package(), &ls);
    out.sort_by(|x: &Location, y: &Location| loc_cmp(x, y));
    let mut bytes: usize = 0;
    for i in 0..out.len() {
        bytes += sizeof(Location) + out[i].file.len();
    }
    if opts.result_limit != 0 && bytes > opts.result_limit {
        return Err(ApiError::new(Code::Limit, "the references pass the request's result limit"));
    }
    return Ok(out);
}

const fn loc_cmp(x: &Location, y: &Location) i32 {
    let c = x.file.cmp(&y.file);
    if c != 0 {
        return c;
    }
    if x.start != y.start {
        return x.start.cmp(&y.start);
    }
    return x.end.cmp(&y.end);
}

/// Flat document-outline entry whose `parent` indexes its enclosing entry (`-1` for top-level).
pub struct OutlineEntry {
    /// Display name of the declared item.
    pub name: String,
    /// Semantic kind of the outline item.
    pub kind: SymbolKind,
    /// Compact signature or type detail string for display alongside `name`.
    pub detail: String,
    /// Full UTF-8 byte span covering the entire item declaration.
    pub range: syn::TextRange,
    /// UTF-8 byte span covering only the item's identifier token.
    pub name_range: syn::TextRange,
    /// 0-based index of the enclosing outline entry in the returned vector, or `-1` for top-level entries.
    pub parent: i32,
}

const fn lsp_kind(k: i32) SymbolKind {
    return switch k {
        2 => Module,
        3 => Extend,
        5 => TypeAlias,
        6 => Method,
        8 => Field,
        10 => Enum,
        11 => Interface,
        12 => Function,
        13 => Local,
        14 => Const,
        22 => Variant,
        23 => Struct,
        26 => GenericParam,
        _ => Other,
    };
}

/// Return the hierarchical symbol outline of `file`.
/// Errors: `NotChecked` if `s` is unchecked, or `InvalidArgument` if `file` is not in the session.
pub fn outline(s: &ses::Session, file: str) Result<Vector<OutlineEntry>, ApiError> {
    let m = module_index(s, file)?;
    let syms = feat::document_symbols(s.package(), m, true);
    let mut out = Vector::<OutlineEntry>::with_capacity(syms.len());
    for i in 0..syms.len() {
        let y = &syms[i];
        out.push(
            OutlineEntry {
                name: y.name.clone(),
                kind: lsp_kind(y.kind),
                detail: y.detail.clone(),
                range: syn::TextRange { start: y.start, end: y.end },
                name_range: syn::TextRange { start: y.sel_start, end: y.sel_end },
                parent: y.parent,
            },
        );
    }
    return Ok(out);
}

/// Search non-std project modules for up to `limit` symbols matching `query`.
/// Errors: `NotChecked` if `s` is unchecked.
pub fn find_symbols(s: &ses::Session, query: str, limit: usize) Result<Vector<Location>, ApiError> {
    if !s.checked() {
        return Err(ApiError::new(Code::NotChecked, "the session holds no analysis of its current inputs"));
    }
    let p = s.package();
    let mut searched = Vector::<bool>::with_capacity(p.modules.len());
    for i in 0..p.modules.len() {
        searched.push(!p.modules[i].prelude && p.modules[i].pkg != loader::PKG_STD && p.modules[i].file.len() != 0);
    }
    let mut hits = Vector::<feat::WsSym>::new();
    feat::workspace_symbols(p, query, limit, &searched, &mut hits);
    let mut out = Vector::<Location>::with_capacity(hits.len());
    for i in 0..hits.len() {
        out.push(
            Location { file: p.modules[hits[i].module as usize].file.clone(), start: hits[i].start, end: hits[i].end },
        );
    }
    return Ok(out);
}

/// Return implementation/conformance locations for the interface or method at `off` in `file`.
/// Errors: `NotChecked` if `s` is unchecked, or `InvalidArgument` if `file` is not in the session.
pub fn implementations(s: &ses::Session, file: str, off: u32) Result<Vector<Location>, ApiError> {
    let m = module_index(s, file)?;
    let ls = feat::implementations(s.package(), m, off);
    return Ok(locs_of(s.package(), &ls));
}

/// Return related `extend` declarations for `sym` (interfaces implemented when `up`, implementors otherwise).
pub fn relations(sym: Symbol, up: bool) Vector<Location> {
    let ls = feat::extend_relations(sym.p(), sym.d, up);
    return locs_of(sym.p(), &ls);
}

/// Resolved outgoing call site inside a function body.
pub struct Call<'s> {
    /// Borrowed handle to the statically resolved callee declaration.
    pub callee: Symbol<'s>,
    /// Source UTF-8 byte span of the call expression in the caller's file.
    pub range: syn::TextRange,
}

/// Return all direct calls made by the function enclosing byte offset `off` in `file`.
/// Errors: `NotChecked` if `s` is unchecked, or `InvalidArgument` if `file` is not in the session.
pub fn calls_from<'s>(s: &'s ses::Session, file: str, off: u32) Result<Vector<Call<'s>>, ApiError> {
    let m = module_index(s, file)?;
    let p = s.package();
    let mut out = Vector::<Call>::new();
    let f = feat::enclosing_function(p, m, off);
    if f == NODE_NONE {
        return Ok(out);
    }
    let cs = feat::calls_in(p, m, f);
    for i in 0..cs.len() {
        out.push(
            Call {
                callee: Symbol { s: s, d: cs[i].callee },
                range: syn::TextRange { start: cs[i].start, end: cs[i].end },
            },
        );
    }
    return Ok(out);
}

/// Return identifier names visible in scope at byte offset `off` in `file`.
/// Errors: `NotChecked` if `s` is unchecked, or `InvalidArgument` if `file` is not in the session.
pub fn visible_names(s: &ses::Session, file: str, off: u32) Result<Vector<String>, ApiError> {
    let m = module_index(s, file)?;
    let items = feat::complete_general(s.package(), m, off);
    let mut out = Vector::<String>::with_capacity(items.len());
    for i in 0..items.len() {
        out.push(items[i].label.clone());
    }
    return Ok(out);
}

/// Compute a validated `WorkspaceEdit` renaming the project symbol at `off` in `file` to `new_name`.
/// Errors: `NotChecked`, `InvalidArgument` (bad identifier, non-project symbol), or `SemanticFailed` on name conflict.
pub fn rename(s: &mut ses::Session, file: str, off: u32, new_name: str) Result<syn::WorkspaceEdit, ApiError> {
    let m = module_index(s, file)?;
    if !feat::valid_ident(new_name) {
        return Err(ApiError::new(Code::InvalidArgument, "the new name is not an identifier"));
    }
    let d = feat::def_at(s.package(), m, off);
    if d.node == NODE_NONE {
        return Err(ApiError::at(Code::InvalidArgument, "nothing to rename here", file, off, off));
    }
    let mut related = Vector::<DefId>::new();
    feat::related_decls(s.package(), d, &mut related);
    for i in 0..related.len() {
        let rm = &s.package().modules[related[i].module as usize];
        if rm.pkg == loader::PKG_STD || rm.pkg == loader::PKG_FFI || rm.file.len() == 0 {
            return Err(ApiError::new(Code::InvalidArgument, "a declaration to rename is outside the project"));
        }
        let c = feat::rename_conflict(s.package(), related[i], new_name);
        if c.len() != 0 {
            return Err(ApiError::new(Code::SemanticFailed, &c));
        }
    }
    let mut sites = Vector::<Location>::new();
    for i in 0..related.len() {
        an::hydrate_refs(s.package_mut(), related[i]);
        let ls = feat::references_of_def(s.package(), related[i], true);
        for k in 0..ls.len() {
            sites.push(loc_of(s.package(), &ls[k]));
        }
    }
    sites.sort_by(|x: &Location, y: &Location| loc_cmp(x, y));
    let mut we = syn::WorkspaceEdit::new();
    for i in 0..sites.len() {
        if i > 0 && loc_cmp(&sites[i - 1], &sites[i]) == 0 {
            continue;
        }
        we.replace(&sites[i].file, sites[i].start, sites[i].end, new_name);
        if i == 0 || sites[i - 1].file.as_str() != sites[i].file.as_str() {
            we.expect(&sites[i].file, s.version(&sites[i].file));
        }
    }
    return Ok(we);
}
