// Single-module name resolution, closure capture collection, and resolution-phase lints.
// Mutates `Ast` in place using a flat chained symbol stack so scope exit is a truncate and relink.
// Binds every identifier and type reference to a local `NodeId` or cross-module `DefId`;
// in lint mode, reports unused bindings, adjacent dead stores, and unused loop labels.

import lexer::token as tok;
import ast::ast as *;
import module::loader as loader;
import utils::errors as diag;
import utils::diag_codes as dc;

/// Maximum generic parameters per declaration; bounded by fixed 8-wide monomorphization argument arrays.
pub(package) const MAX_TYPE_PARAMS: u32 = 8;

/// Separate symbol namespaces for lexical resolution; values and types may share the same name
/// in the same scope without shadowing each other.
pub(package) enum Namespace {
    NS_VALUE,
    NS_TYPE,
}

/// Live binding on the flat scope stack (16 bytes). The `Namespace` rides in bit 31 of `decl`
/// (`decl & 0x7FFFFFFF` is the `NodeId`; `decl >> 31` is the `Namespace`).
pub(package) struct Symbol {
    pub(package) hash: u32,
    pub(package) decl: NodeId,
    pub(package) name: tok::Span,
}

/// Active closure frame tracking the symbol-stack `floor` below which local references become
/// captures recorded in `caps` for closure `node`.
pub(package) struct ClosureScope {
    pub(package) floor: u32, // Symbol stack watermark at closure entry
    pub(package) caps: Vector<NodeId>, // Deduplicated outer bindings captured by `node`
    pub(package) node: NodeId,
}

/// Single-module resolver mutating `ast` in place so package-level lookups landing back on this
/// module observe the live tree without indirection.
pub(package) struct Resolver<'a> {
    pub(package) ast: &'a mut Ast,
    pub(package) source: str<'a>,
    pub(package) symbols: Vector<Symbol>,
    pub(package) symbol_previous: Vector<u32>,
    pub(package) scope_starts: Vector<u32>,
    pub(package) symbol_index: Map<u64, u32>,
    pub(package) current_self: DefId,
    pub(package) cur_fn: NodeId,
    // Ghost nesting depth (`spec fn`, `lemma`, contracts, `assert .. by`, `ghost`); gates `int`/`nat` and ghost vars.
    ghost: u32,
    ghost_decls: Set<NodeId>,
    // Calls whose callees resolve during typecheck (methods/paths); deferred for lemma ghost-arg checks.
    later_calls: Vector<NodeId>,
    pub(package) self_aliases: Vector<NodeId>,
    pub(package) self_aliases_start: u32,
    pub(package) closures: Vector<ClosureScope>,
    pub(package) cap_seen: Set<u64>,
    pub(package) package: *const loader::Package,
    pub(package) mod_names: Vector<ModEntry>,
    pub(package) mod_index: Map<u32, u32>,
    // Deduplicated glob-import search order (direct glob modules, then transitive imports).
    pub(package) glob_mids: Vector<ModuleId>,
    pub(package) errors: diag::Errors,
    pub(package) lint: bool,
    // Declarations actually resolved; limits unused-binding lint so `@platform`-dropped items never warn.
    pub(package) lint_decls: Vector<NodeId>,
    // Reusable stack for iterative left-spine descent in `resolve_expr`.
    pub(package) bin_spine: Vector<NodeId>,
    pub(package) lt_owners: Vector<NodeId>,
    pub(package) closure_param: bool,
    pub(package) build_names: bool,
    pub(package) target_names: bool,
}

/// Result of a lexical symbol table probe (`decl == NODE_NONE` on miss; `idx` indexes `symbols`).
pub(package) struct SymLookup {
    pub(package) decl: NodeId,
    pub(package) idx: u32,
}

/// Resolved module-or-type qualifier prefix for a `::` path chain (`mid < 0` if unqualified).
pub(package) struct ModQual {
    pub(package) mid: i32, // Target `ModuleId`, or `-1` when qualifier is a type or missing
    pub(package) type_node: NodeId, // Resolved type node when path starts with a type
    pub(package) head: u32, // Path segment index where member lookup begins
}

/// Lookup result for an imported module alias in the current scope.
pub(package) struct ModName {
    pub(package) found: bool,
    pub(package) mid: ModuleId,
}

/// Chained scope-stack entry mapping an import alias `name` to `mid`.
/// `previous` links to the shadowed entry (`UINT32_MAX` at chain end); `weak` entries are
/// implicit module stems that an explicit binding may shadow.
pub(package) struct ModEntry {
    pub(package) name: tok::Span,
    pub(package) mid: ModuleId,
    pub(package) previous: u32,
    pub(package) weak: bool,
}

/// Active loop label entry used by the unused-label lint (`label` text and declaration `span`).
pub(package) struct LabelFlow {
    pub(package) label: tok::Span,
    pub(package) span: tok::Span,
}
const QUALIFIER: str<'static> = "type or module";

// Per-declaration lint state bits for adjacent dead-store and unused-binding tracking.
const L_USED: u8 = 1;
const L_SEEN: u8 = 2;
const L_EXEMPT: u8 = 4;

// Pending dead-store diagnostic recorded on a sequential overwrite before any intervening read.
struct DeadStore {
    pub(package) first: NodeId,
    pub(package) decl: NodeId,
}

const fn name_hash(src: str, s: tok::Span) u32 {
    let mut h: u32 = 2166136261u32;
    let mut i = s.start;
    while i < s.end {
        h = h ^ src[i as usize] as u32;
        h = h.wrapping_mul(16777619u32);
        i = i + 1;
    }
    return h;
}

const fn span_eq(src: str, a: tok::Span, b: tok::Span) bool {
    let la = a.end - a.start;
    if la != b.end - b.start {
        return false;
    }
    return src.slice(a.start as usize, a.end as usize) == src.slice(b.start as usize, b.end as usize);
}

const fn span_is(src: str, s: tok::Span, lit: str) bool {
    let n = lit.len();
    if (s.end - s.start) as usize != n {
        return false;
    }
    return src.slice(s.start as usize, s.end as usize) == lit;
}

const fn label_flow_cmp(src: str, label: tok::Span, start: u32, f: &LabelFlow) i32 {
    let other = diag::span_str(src, f.label.start, f.label.end);
    let c = diag::span_str(src, label.start, label.end).cmp(&other);
    if c != 0 {
        return c;
    }
    if start < f.span.start {
        return -1;
    }
    if start > f.span.start {
        return 1;
    }
    return 0;
}

const fn is_builtin_type(src: str, s: tok::Span) bool {
    return bt_of_name(src, s) >= 0;
}

const fn symbol_key(hash: u32, ns: u8) u64 {
    return ns as u64 << 32 | hash as u64;
}

extend Resolver {
    pub(package) const fn new<'a>(ast: &'a mut Ast, source: str<'a>, package: *const loader::Package) Resolver<'a> {
        return Resolver {
            ast: ast,
            source: source,
            current_self: DefId { module: 0, node: NODE_NONE },
            cur_fn: NODE_NONE,
            package: package,
            errors: diag::Errors::new(),
        };
    }

    @always_inline
    const fn pkg(self: &Self) &loader::Package {
        return unsafe &*self.package;
    }

    const fn child(self: &Self, list: NodeList, i: u32) NodeId {
        return self.ast.list(list)[i as usize];
    }

    const fn name_span(self: &Self, name_node: NodeId) tok::Span {
        return self.ast.at_const(name_node).as_data.name.text;
    }

    fn scope_enter(self: &mut Self) {
        self.scope_starts.push(self.symbols.len() as u32);
    }

    fn scope_exit(self: &mut Self) {
        let sn = self.scope_starts.len();
        let start = self.scope_starts[sn - 1];
        self.scope_starts.truncate(sn - 1);
        while self.symbols.len() as u32 > start {
            let index = self.symbols.len() - 1;
            let hash = self.symbols[index].hash;
            let ns = (self.symbols[index].decl >> 31) as u8;
            let previous = self.symbol_previous[index];
            self.symbols.truncate(index);
            let key = symbol_key(hash, ns);
            if previous != 0 {
                self.symbol_index.insert(key, previous);
            } else {
                self.symbol_index.remove(&key);
            }
        }
        self.symbol_previous.truncate(start as usize);
    }

    fn bare_pattern_name(self: &Self, decl: NodeId) bool {
        let n = self.ast.at_const(decl);
        return n.kind == NodeKind::NODE_PATTERN_NAME && n.as_data.pattern.children.len == 0;
    }

    fn declare(self: &mut Self, name_node: NodeId, decl: NodeId, ns: Namespace) {
        if name_node == NODE_NONE {
            return;
        }
        let name = self.name_span(name_node);
        if ns == Namespace::NS_VALUE && span_is(self.source, name, "_") {
            return;
        }
        let dk = self.ast.at_const(decl).kind;
        if !self.build_names && dk != NodeKind::NODE_FIELD && dk != NodeKind::NODE_VARIANT && bc_index(
            self.source.slice(name.start as usize, name.end as usize),
        ) >= 0 {
            self.errors.emit_span(
                dc::RESERVED_BUILD_CONSTANT_NAME,
                name,
                format("'{}' is a reserved build constant name", diag::span_str(self.source, name.start, name.end)),
            );
            return;
        }
        if !self.target_names && dk != NodeKind::NODE_FIELD && dk != NodeKind::NODE_VARIANT && bc_type_name(
            self.source.slice(name.start as usize, name.end as usize),
        ) {
            self.errors.emit_span(
                dc::RESERVED_BUILD_CONSTANT_TYPE_NAME,
                name,
                format("'{}' is a reserved build constant type name", diag::span_str(self.source, name.start, name.end)),
            );
            return;
        }
        let hash = name_hash(self.source, name);
        let key = symbol_key(hash, ns as u8);
        let mut head: u32 = 0;
        switch self.symbol_index.get(&key) {
            Some(v) => {
                head = *v;
            },
            _ => {},
        }
        let scope_start = self.scope_starts[self.scope_starts.len() - 1];
        let mut current = head;
        while current != 0 {
            let i = (current - 1) as usize;
            if i < scope_start as usize {
                break;
            }
            let sname = self.symbols[i].name;
            if span_eq(self.source, sname, name) {
                let first = self.symbols[i].decl & 0x7FFFFFFFu32;
                if self.bare_pattern_name(decl) && self.bare_pattern_name(first) {
                    self.ast.set_resolution(name_node, first);
                    return;
                }
                self.errors.emit_span(
                    dc::DUPLICATE_DEFINITION,
                    name,
                    format("duplicate definition of '{}'", diag::span_str(self.source, name.start, name.end)),
                );
                return;
            }
            current = self.symbol_previous[i];
        }
        self.symbols.push(Symbol { hash: hash, decl: decl | ns as u32 << 31, name: name });
        self.symbol_previous.push(head);
        self.symbol_index.insert(key, self.symbols.len() as u32);
        if self.lint && (dk == NodeKind::NODE_LET || dk == NodeKind::NODE_PARAMETER) {
            self.lint_decls.push(decl);
        }
    }

    @always_inline
    fn sym_lookup(self: &Self, name: tok::Span, ns: Namespace) SymLookup {
        let hash = name_hash(self.source, name);
        let key = symbol_key(hash, ns as u8);
        let mut current: u32 = 0;
        switch self.symbol_index.get(&key) {
            Some(v) => {
                current = *v;
            },
            _ => {},
        }
        while current != 0 {
            let i = (current - 1) as usize;
            let sname = self.symbols[i].name;
            let sdecl = self.symbols[i].decl & 0x7FFFFFFF;
            if span_eq(self.source, sname, name) {
                return SymLookup { decl: sdecl, idx: current };
            }
            current = self.symbol_previous[i];
        }
        return SymLookup { decl: NODE_NONE, idx: 0 };
    }

    fn join_segs(self: &Self, seg_ids: []NodeId, count: u32) String {
        let mut total: usize = 0;
        let mut i: u32 = 0;
        while i < count {
            let s = self.name_span(seg_ids[i as usize]);
            total = total + (s.end - s.start) as usize;
            if i != 0 {
                total = total + 2;
            }
            i = i + 1;
        }
        let mut out = String::with_capacity(total);
        i = 0;
        while i < count {
            if i != 0 {
                out.push_str("::");
            }
            let s = self.name_span(seg_ids[i as usize]);
            out.push_str(self.source[s.start as usize..s.end as usize]);
            i = i + 1;
        }
        return out;
    }

    fn import_target(self: &Self, parts: NodeList) i32 {
        if self.package == null {
            return -1;
        }
        let pkg = self.pkg();
        let ids = self.ast.list(parts);
        let buf = self.join_segs(ids, parts.len);
        return pkg.find_in(self.ast.module, &buf);
    }

    fn scan_imports(self: &mut Self) {
        if self.package == null {
            return;
        }
        let mut glob_seen = Vector::<bool>::new();
        let items = self.ast.at_const(self.ast.root).as_data.program.items;
        for i in 0..items.len {
            let id = self.child(items, i);
            if self.ast.at_const(id).kind != NodeKind::NODE_IMPORT {
                continue;
            }
            let alias = self.ast.at_const(id).as_data.import_decl.alias;
            let parts = self.ast.at_const(id).as_data.import_decl.path;
            let glob = self.ast.at_const(id).as_import().glob;
            let m = self.import_target(parts);
            if m < 0 {
                continue;
            }
            if glob {
                let clo = unsafe &*self.pkg().module_closure(m as ModuleId);
                if glob_seen.len() == 0 {
                    let nm = self.pkg().modules.len();
                    glob_seen.resize_default(nm);
                    self.glob_mids.reserve(nm);
                }
                for c in 0..clo.len() {
                    let mo = clo[c];
                    if !glob_seen[mo as usize] {
                        glob_seen.set(mo as usize, true);
                        self.glob_mids.push(mo);
                    }
                }
            }
            let mut nm = NODE_NONE;
            if alias != NODE_NONE {
                nm = alias;
            } else {
                nm = self.child(parts, parts.len - 1);
            }
            if nm != NODE_NONE {
                let nsp = self.name_span(nm);
                if !self.name_is_module(nsp).found {
                    let h = name_hash(self.source, nsp);
                    let previous = switch self.mod_index.get(&h) {
                        Some(e) => *e,
                        None => 0,
                    };
                    self.mod_names.push(
                        ModEntry { name: nsp, mid: m as ModuleId, previous: previous, weak: glob && alias == NODE_NONE },
                    );
                    self.mod_index.insert(h, self.mod_names.len() as u32);
                }
            }
        }
    }

    fn name_is_module(self: &Self, name: tok::Span) ModName {
        let mut e = switch self.mod_index.get(&name_hash(self.source, name)) {
            Some(h) => *h,
            None => 0,
        };
        while e != 0 {
            let me = self.mod_names.at(e as usize - 1);
            if span_eq(self.source, me.name, name) {
                if me.weak && self.type_in_scope(name) {
                    break;
                }
                return ModName { found: true, mid: me.mid };
            }
            e = me.previous;
        }
        return ModName { found: false, mid: 0 };
    }

    fn module_qualified_type(self: &Self, parts: NodeList) ModQual {
        if self.package == null || parts.len < 2 {
            return ModQual { mid: -1, type_node: NODE_NONE, head: 0 };
        }
        let pkg = self.pkg();
        let ids = self.ast.list(parts);
        if parts.len == 2 {
            let nm = self.name_is_module(self.name_span(ids[0]));
            if nm.found {
                return ModQual { mid: nm.mid, type_node: ids[1], head: 1 };
            }
        }
        let head_in_scope = parts.len <= 3 && self.type_in_scope(self.name_span(ids[0]));
        let buf = self.join_segs(ids, parts.len - 1);
        let m = if parts.len == 2 && head_in_scope {
            -1
        } else {
            pkg.find_in(self.ast.module, &buf)
        };
        if m >= 0 {
            return ModQual { mid: m, type_node: ids[(parts.len - 1) as usize], head: parts.len - 1 };
        }
        if parts.len >= 3 {
            let at = ids[(parts.len - 2) as usize];
            if parts.len == 3 {
                let nm = self.name_is_module(self.name_span(ids[0]));
                if nm.found {
                    return ModQual { mid: nm.mid, type_node: at, head: 1 };
                }
            }
            let b2 = self.join_segs(ids, parts.len - 2);
            let m2 = if parts.len == 3 && head_in_scope {
                -1
            } else {
                pkg.find_in(self.ast.module, &b2)
            };
            if m2 >= 0 {
                return ModQual { mid: m2, type_node: at, head: parts.len - 2 };
            }
        }
        return ModQual { mid: -1, type_node: NODE_NONE, head: 0 };
    }

    fn type_in_scope(self: &Self, name: tok::Span) bool {
        return self.sym_lookup(name, Namespace::NS_TYPE).decl != NODE_NONE || self.glob_lookup(name, true).node != NODE_NONE;
    }

    fn glob_lookup(self: &Self, name: tok::Span, want_type: bool) loader::LookupHit {
        let miss = loader::LookupHit { node: NODE_NONE, mid: 0 };
        if self.glob_mids.len() == 0 {
            return miss;
        }
        let pkg = self.pkg();
        pkg.ensure_index();
        let sym = pkg.idx().syms.find(self.source.slice(name.start as usize, name.end as usize));
        if sym == loader::SYM_NONE {
            return miss;
        }
        for i in 0..self.glob_mids.len() {
            let mo = self.glob_mids[i];
            let d = pkg.lookup_sym(self.ast.module, mo, sym, want_type);
            if d != NODE_NONE {
                return loader::LookupHit { node: d, mid: mo };
            }
        }
        return miss;
    }

    fn glob_ambiguous(self: &Self, name: tok::Span, want_type: bool) i32 {
        let pkg = self.pkg();
        let sym = pkg.idx().syms.find(self.source.slice(name.start as usize, name.end as usize));
        for i in 0..self.glob_mids.len() {
            let mo = self.glob_mids[i];
            let mut amb = false;
            if pkg.modules[mo as usize].implicit_index {
                let _ = pkg.qual_lookup(self.ast.module, mo, sym, want_type, &mut amb);
            }
            if amb {
                return mo;
            }
        }
        return -1;
    }

    fn prelude_seen(self: &Self, hit: loader::LookupHit) loader::LookupHit {
        let pkg = self.pkg();
        if hit.node == NODE_NONE || pkg.vis_ok(self.ast.module, hit.mid, pkg.decl_vis(hit.mid, hit.node)) {
            return hit;
        }
        return loader::LookupHit { node: NODE_NONE, mid: 0 };
    }

    fn qual_hit(self: &Self, mid: ModuleId, name: tok::Span, want_type: bool, amb: &mut bool) loader::LookupHit {
        let pkg = self.pkg();
        pkg.ensure_index();
        let sym = pkg.idx().syms.find(self.source.slice(name.start as usize, name.end as usize));
        if sym == loader::SYM_NONE {
            return loader::LookupHit { node: NODE_NONE, mid: 0 };
        }
        return pkg.qual_lookup(self.ast.module, mid, sym, want_type, amb);
    }

    fn ambiguous(self: &mut Self, mid: ModuleId, name: tok::Span) {
        let pkg = self.pkg();
        self.errors.emit_span(
            dc::AMBIGUOUS_TWO_FILES_DIRECTORY_MODULE_DECLARE,
            name,
            format(
                "'{}' is ambiguous: two files of directory module '{}' declare it",
                diag::span_str(self.source, name.start, name.end),
                pkg.modules[mid as usize].path.as_str(),
            ),
        );
        self.errors.note(format("import the file that declares the one you mean"));
    }

    fn qual_miss_note(self: &mut Self, mid: ModuleId, name: tok::Span) {
        let pkg = self.pkg();
        let sym = pkg.idx().syms.find(self.source.slice(name.start as usize, name.end as usize));
        let mut amb = false;
        let mut hit = loader::LookupHit { node: NODE_NONE, mid: 0 };
        if sym != loader::SYM_NONE {
            hit = pkg.qual_lookup(loader::FROM_ANY, mid, sym, false, &mut amb);
            if hit.node == NODE_NONE {
                hit = pkg.qual_lookup(loader::FROM_ANY, mid, sym, true, &mut amb);
            }
        }
        if hit.node == NODE_NONE {
            self.errors.note(format("the item is missing, or private to its file"));
            return;
        }
        let v = pkg.decl_vis(hit.mid, hit.node);
        let m = pkg.modules.at(hit.mid as usize);
        if v == VIS_PACKAGE && m.pkg == loader::PKG_STD {
            self.errors.note(
                format(
                    "it is 'pub(package)' in std: unstable std internals, which a project names only with 'std_internals = true' in its build.toml",
                ),
            );
        } else if v == VIS_PACKAGE {
            self.errors.note(format("it is 'pub(package)': visible to the files of its package only"));
        } else {
            self.errors.note(format("it is 'pub(module)': visible to the files under '{}' only", m.scope.as_str()));
        }
    }

    fn resolve_module_decl(self: &mut Self, refn: NodeId, mid: ModuleId, name: tok::Span, want_type: bool, kind: str) {
        let mut amb = false;
        let hit = self.qual_hit(mid, name, want_type, &mut amb);
        if amb {
            self.ambiguous(mid, name);
        } else if hit.node != NODE_NONE {
            self.ast.set_resolution_def(refn, DefId { module: hit.mid, node: hit.node });
        } else {
            self.errors.emit_span(
                dc::NO_VISIBLE_IMPORTED_MODULE,
                name,
                format(
                    "no visible {} '{}' in the imported module",
                    kind,
                    diag::span_str(self.source, name.start, name.end),
                ),
            );
            self.qual_miss_note(mid, name);
        }
    }

    fn resolve_qualified_member(self: &mut Self, id: NodeId) bool {
        if self.package == null {
            return false;
        }
        let mut chain: [NodeId; 32] = [[0] = NODE_NONE];
        let mut cc: u32 = 0;
        let mut base = NODE_NONE;
        let mut curid = id;
        let mut bail = false;
        let mut go = true;
        while go {
            let cn = self.ast.at_const(curid);
            if cn.kind != NodeKind::NODE_MEMBER || !cn.as_member().path || cc >= 32 {
                bail = true;
                go = false;
            } else {
                chain[cc as usize] = curid;
                cc = cc + 1;
                let o = cn.as_data.member.object;
                let on = self.ast.at_const(o);
                if on.kind == NodeKind::NODE_IDENTIFIER {
                    base = o;
                    go = false;
                } else if on.kind != NodeKind::NODE_MEMBER || !on.as_member().path {
                    bail = true;
                    go = false;
                } else {
                    curid = o;
                }
            }
        }
        if bail {
            return false;
        }
        let nn = cc + 1;
        let mut seg: [NodeId; 33] = [[0] = NODE_NONE];
        seg[0] = base;
        let mut i: u32 = 1;
        while i < nn {
            let link = chain[(nn - 1 - i) as usize];
            let mem = self.ast.at_const(link).as_data.member.member;
            seg[i as usize] = mem;
            i = i + 1;
        }
        let src = self.source;
        let buf = if nn > 2 {
            self.join_segs(seg[0..(nn - 1) as usize], nn - 1)
        } else {
            String::new()
        };
        let full_prefix = if nn > 2 {
            buf.as_str()
        } else {
            let bsp = self.name_span(base);
            diag::span_str(src, bsp.start, bsp.end)
        };
        let mut lens: [usize; 32] = [[0] = 0usize];
        let mut plen: usize = 0;
        i = 0;
        while i < nn - 1 {
            let s = self.name_span(seg[i as usize]);
            lens[i as usize] = (s.end - s.start) as usize;
            plen = plen + lens[i as usize];
            if i != 0 {
                plen = plen + 2;
            }
            i = i + 1;
        }
        let mut handled = false;
        let mut done = false;
        let mut m = nn - 1;
        while m >= 1 && !done {
            // Single-segment prefixes check this module's import bindings before package-wide paths
            // so another file's single-segment import cannot hijack a local alias; an in-scope type
            // beats an unimported one-segment module path.
            let mut found: i32 = -1;
            let mut aliased = false;
            if m == 1 {
                let al = self.name_is_module(self.name_span(seg[0]));
                if al.found {
                    found = al.mid;
                    aliased = true;
                }
            }
            if !aliased && (m != 1 || !self.type_in_scope(self.name_span(seg[0]))) {
                found = self.pkg().find_in(self.ast.module, full_prefix.slice(0, plen));
            }
            if found >= 0 {
                let mid = found as ModuleId;
                if nn - m == 1 {
                    let dn = self.name_span(seg[m as usize]);
                    let mut amb = false;
                    let mut hit = self.qual_hit(mid, dn, false, &mut amb);
                    if hit.node == NODE_NONE && !amb {
                        hit = self.qual_hit(mid, dn, true, &mut amb);
                    }
                    if amb {
                        self.ambiguous(mid, dn);
                    } else if hit.node != NODE_NONE {
                        self.ast.set_resolution_def(id, DefId { module: hit.mid, node: hit.node });
                    } else {
                        self.errors.emit_span(
                            dc::NO_VISIBLE_ITEM_MODULE,
                            dn,
                            format(
                                "no visible item '{}' in module '{}'",
                                diag::span_str(self.source, dn.start, dn.end),
                                full_prefix.slice(0, plen),
                            ),
                        );
                        self.qual_miss_note(mid, dn);
                    }
                    handled = true;
                } else if nn - m == 2 {
                    let chain1 = chain[1];
                    let tspan = self.name_span(seg[m as usize]);
                    self.resolve_module_decl(chain1, mid, tspan, true, "type");
                    handled = true;
                }
                done = true;
            }
            if !done {
                m = m - 1;
                if m >= 1 {
                    plen = plen - lens[m as usize] - 2;
                }
            }
        }
        return handled;
    }

    fn resolve_ref_hit(self: &mut Self, refn: NodeId, decl: NodeId, idx: u32, ns: Namespace) {
        if ns == Namespace::NS_VALUE && self.closures.len() != 0 && idx != 0 && idx - 1 < self.closures[self.closures.len() - 1].floor {
            let dk = self.ast.at_const(decl).kind;
            if dk == NodeKind::NODE_LET || dk == NodeKind::NODE_PARAMETER || dk == NodeKind::NODE_FOR || dk == NodeKind::NODE_INLINE_FOR || dk == NodeKind::NODE_IDENTIFIER || dk == NodeKind::NODE_PATTERN_NAME {
                let mut f = self.closures.len();
                while f > 0 {
                    f = f - 1;
                    if idx - 1 >= self.closures[f].floor {
                        break;
                    }
                    let key = f as u64 << 32 | decl as u64;
                    if !self.cap_seen.contains(&key) {
                        self.cap_seen.insert(key);
                        self.closures[f].caps.push(decl);
                    }
                }
            }
        }
        if ns == Namespace::NS_VALUE && self.ghost == 0 && self.ghost_decls.contains(&decl) && self.later_calls.len() != 0 {
            self.ast.ghost_refs.push(self.later_calls[self.later_calls.len() - 1] as u64 << 32 | refn as u64);
        } else if ns == Namespace::NS_VALUE && self.ghost == 0 && self.ghost_decls.contains(&decl) {
            let sp = self.ast.at_const(refn).span;
            self.errors.emit_span(
                dc::GHOST_VAR_OUTSIDE_GHOST,
                sp,
                format(
                    "'{}' is a ghost variable: only ghost code can read or write it",
                    diag::span_str(self.source, sp.start, sp.end),
                ),
            );
        }
        self.ast.set_resolution(refn, decl);
    }

    fn is_lemma(self: &Self, c0: NodeId) bool {
        let c = if self.ast.at_const(c0).kind == NodeKind::NODE_GENERIC_SPECIALIZATION {
            self.ast.at_const(c0).as_data.specialization.expression
        } else {
            c0
        };
        let d = self.ast.resolution_def(c);
        if d.node == NODE_NONE {
            let n = self.ast.resolution(c);
            return n != NODE_NONE && self.ast.at_const(n).kind == NodeKind::NODE_FUNCTION && self.ast.ext(n).function.is_lemma();
        }
        if self.package == null || Ast::in_body(d.node) || d.module as usize >= self.pkg().modules.len() || !self.pkg().modules.at(
            d.module as usize,
        ).has_ast {
            return false;
        }
        let a = self.pkg().module_ast_const(d.module);
        return a.at_const(d.node).kind == NodeKind::NODE_FUNCTION && a.ext(d.node).function.is_lemma();
    }

    fn resolve_ref_miss(self: &mut Self, refn: NodeId, name: tok::Span, ns: Namespace, kind: str) {
        if ns == Namespace::NS_TYPE && is_builtin_type(self.source, name) {
            let spec_ty = self.ghost == 0 && (span_is(self.source, name, "int") || span_is(self.source, name, "nat"));
            if spec_ty && self.later_calls.len() != 0 {
                self.ast.ghost_types.push(self.later_calls[self.later_calls.len() - 1] as u64 << 32 | refn as u64);
            } else if spec_ty {
                self.errors.emit_span(
                    dc::SPEC_TYPE_OUTSIDE_GHOST,
                    name,
                    format(
                        "'{}' is a specification type: only ghost code can name it",
                        diag::span_str(self.source, name.start, name.end),
                    ),
                );
                self.errors.note(
                    format("ghost code: a 'spec fn', a 'lemma', a contract clause, an 'assert .. by' block"),
                );
            }
            return;
        }
        if self.package != null {
            let pkg = self.pkg();
            let want_type = ns == Namespace::NS_TYPE;
            let mut hit = self.glob_lookup(name, want_type);
            let dir = if hit.node == NODE_NONE {
                -1
            } else {
                self.glob_ambiguous(name, want_type)
            };
            if dir >= 0 {
                self.ambiguous(dir as ModuleId, name);
                return;
            }
            if hit.node == NODE_NONE {
                hit = self.prelude_seen(
                    pkg.prelude_lookup(diag::span_str(self.source, name.start, name.end), want_type),
                );
            }
            if hit.node != NODE_NONE {
                self.ast.set_resolution_def(refn, DefId { module: hit.mid, node: hit.node });
                return;
            }
        }
        let nt = diag::span_str(self.source, name.start, name.end);
        if ns == Namespace::NS_TYPE && nt == "_" {
            return;
        }
        if intrinsic_value_name(nt) || kind == "bare value" && self.variant_name(nt) {
            return;
        }
        if kind == QUALIFIER && self.package != null && self.prelude_module(nt) {
            self.errors.emit_span(dc::CANNOT_FIND_MODULE, name, format("cannot find module '{}'", nt));
            self.errors.note(format("'{}' is a std module: add 'import std::{};'", nt, nt));
            return;
        }
        self.errors.emit_span(
            dc::CANNOT_FIND,
            name,
            format("cannot find {} '{}'", pick(kind == "bare value", "value", kind), nt),
        );
        self.errors.note(format("check spelling, imports, and whether the item is declared before this use"));
    }

    fn variant_name(self: &Self, name: str) bool {
        if self.package == null {
            return true;
        }
        let idx = self.pkg().idx();
        let s = idx.syms.find(name);
        return s != loader::SYM_NONE && idx.variant_names.contains(&s);
    }

    fn prelude_module(self: &Self, name: str) bool {
        let pkg = self.pkg();
        let mut path = String::from_str("__std::");
        path.push_str(name);
        let m = pkg.find(&path);
        return m >= 0 && pkg.modules[m as usize].prelude;
    }

    fn name_resolves(self: &Self, name: tok::Span, ns: Namespace) bool {
        if self.sym_lookup(name, ns).decl != NODE_NONE {
            return true;
        }
        let want_type = ns == Namespace::NS_TYPE;
        if want_type && is_builtin_type(self.source, name) {
            return true;
        }
        if self.package != null {
            let pkg = self.pkg();
            let s = diag::span_str(self.source, name.start, name.end);
            if self.prelude_seen(pkg.prelude_lookup(s, want_type)).node != NODE_NONE {
                return true;
            }
            if self.glob_lookup(name, want_type).node != NODE_NONE {
                return true;
            }
        }
        return false;
    }

    // Resolves a syntactically ambiguous generic argument (`Foo<Bar>`): prefers the type namespace
    // and falls back to a const value only when the name is not a type but is a value, keeping
    // unresolved diagnostics anchored to missing types.
    fn resolve_generic_arg(self: &mut Self, a: NodeId) {
        if self.ast.is_const_expr_arg(a) {
            self.resolve_expr(a);
            return;
        }
        if self.ast.at_const(a).kind == NodeKind::NODE_TYPE_PATH {
            let tp = self.ast.at_const(a).as_data.type_path;
            if tp.parts.len == 1 && tp.args.len == 0 {
                let first = self.child(tp.parts, 0);
                let nm = self.name_span(first);
                if !self.name_resolves(nm, Namespace::NS_TYPE) && self.name_resolves(nm, Namespace::NS_VALUE) {
                    self.resolve_ref(a, first, Namespace::NS_VALUE, "value");
                    return;
                }
            }
            let mq = self.module_qualified_type(tp.parts);
            if tp.args.len == 0 && mq.mid >= 0 && mq.head == tp.parts.len - 1 {
                let ns = self.name_span(mq.type_node);
                let mut amb = false;
                if self.qual_hit(mq.mid as ModuleId, ns, true, &mut amb).node == NODE_NONE && !amb {
                    self.ast.at(a).as_data.type_path.head = mq.head;
                    self.resolve_module_decl(a, mq.mid as ModuleId, ns, false, "type or constant");
                    return;
                }
            }
        }
        self.resolve_type(a);
    }

    fn resolve_ref(self: &mut Self, refn: NodeId, name_node: NodeId, ns: Namespace, kind: str) {
        if name_node == NODE_NONE {
            return;
        }
        if self.ast.resolution_def(refn).node != NODE_NONE {
            return;
        }
        let name = self.name_span(name_node);
        let look = self.sym_lookup(name, ns);
        if look.decl != NODE_NONE {
            self.resolve_ref_hit(refn, look.decl, look.idx, ns);
            return;
        }
        self.resolve_ref_miss(refn, name, ns, kind);
    }

    fn resolve_bounds(self: &mut Self, bounds: NodeList) {
        for i in 0..bounds.len {
            let cid = self.child(bounds, i);
            let lt_mark = self.lt_open(cid);
            self.resolve_type(cid);
            self.lt_owners.truncate(lt_mark as usize);
        }
    }

    fn lt_open(self: &mut Self, owner: NodeId) u32 {
        let mark = self.lt_owners.len() as u32;
        if self.ast.lifetimes_of(owner).len != 0 {
            self.lt_owners.push(owner);
        }
        return mark;
    }

    fn resolve_lifetime(self: &mut Self, lt: NodeId) {
        if lt == NODE_NONE {
            return;
        }
        let name = self.ast.at_const(lt).as_data.name.text;
        if span_is(self.source, name, "'_") {
            return;
        }
        let mut found = span_is(self.source, name, "'static");
        let mut i = self.lt_owners.len();
        while i > 0 && !found {
            i -= 1;
            let lts = self.ast.lifetimes_of(self.lt_owners[i]);
            for k in 0..lts.len {
                let pn = self.ast.ext_name(self.child(lts, k));
                if span_eq(self.source, self.ast.at_const(pn).as_data.name.text, name) {
                    found = true;
                    if !self.closure_param {
                        for c in 0..self.closures.len() {
                            self.ast.closure_lts.push(self.closures[c].node as u64 << 32 | self.child(lts, k) as u64);
                        }
                    }
                }
            }
        }
        if !found {
            self.errors.emit_span(
                dc::USE_UNDECLARED_LIFETIME_NAME,
                name,
                format(
                    "use of undeclared lifetime name `{}`",
                    self.source.slice(name.start as usize, name.end as usize),
                ),
            );
            return;
        }
    }

    fn declare_lifetimes(self: &mut Self, owner: NodeId) u32 {
        let mark = self.lt_open(owner);
        let lts = self.ast.lifetimes_of(owner);
        for k in 0..lts.len {
            self.resolve_bounds(self.ast.ext(self.child(lts, k)).generic_param.bounds);
        }
        return mark;
    }

    fn declare_generics(self: &mut Self, generics: NodeList) {
        if generics.len > MAX_TYPE_PARAMS {
            let over = self.child(generics, MAX_TYPE_PARAMS);
            let sp = self.ast.at_const(over).span;
            self.errors.emit_span(
                dc::GENERIC_ITEM_MAY_DECLARE_MOST_TYPE,
                sp,
                format("a generic item may declare at most {} type parameters", MAX_TYPE_PARAMS),
            );
        }
        let mut i: u32 = 0;
        while i < generics.len {
            let gid = self.child(generics, i);
            let gp = self.ast.ext_gparam(gid);
            self.declare(gp.name, gid, Namespace::NS_TYPE);
            if gp.is_const {
                self.declare(gp.name, gid, Namespace::NS_VALUE);
            }
            i = i + 1;
        }
        i = 0;
        while i < generics.len {
            let gid = self.child(generics, i);
            let gp = self.ast.ext_gparam(gid);
            self.resolve_bounds(gp.bounds);
            if gp.default_type != NODE_NONE {
                let dk = self.ast.at_const(gp.default_type).kind;
                if gp.is_const && dk == NodeKind::NODE_TYPE_PATH && self.ast.at_const(gp.default_type).as_data.type_path.parts.len == 1 {
                    let first = self.child(self.ast.at_const(gp.default_type).as_data.type_path.parts, 0);
                    self.resolve_ref(gp.default_type, first, Namespace::NS_VALUE, "constant");
                } else if gp.is_const && dk != NodeKind::NODE_TYPE_PATH {
                    self.resolve_expr(gp.default_type);
                } else {
                    self.resolve_type(gp.default_type);
                }
            }
            if gp.const_type != NODE_NONE {
                self.resolve_type(gp.const_type);
            }
            i = i + 1;
        }
    }

    fn resolve_where(self: &mut Self, where_clause: NodeList) {
        for i in 0..where_clause.len {
            let wid = self.child(where_clause, i);
            let w = self.ast.at_const(wid).as_data.where_predicate;
            self.resolve_type(w.ty);
            self.resolve_bounds(w.bounds);
        }
    }

    fn resolve_type(self: &mut Self, id: NodeId) {
        if id == NODE_NONE {
            return;
        }
        let kind = self.ast.at_const(id).kind;
        if kind == NodeKind::NODE_LIFETIME {
            self.resolve_lifetime(id);
            return;
        }
        if kind == NodeKind::NODE_FIELD_TYPE {
            let b = self.ast.at_const(id).as_data.single.value;
            self.resolve_ref(b, b, Namespace::NS_VALUE, "value");
            return;
        }
        if kind == NodeKind::NODE_TYPE_PATH {
            let tp = self.ast.at_const(id).as_data.type_path;
            let mq = self.module_qualified_type(tp.parts);
            self.ast.at(id).as_data.type_path.head = mq.head;
            if mq.mid >= 0 {
                let tspan = self.name_span(mq.type_node);
                self.resolve_module_decl(id, mq.mid as ModuleId, tspan, true, "type");
            } else if tp.parts.len > 0 {
                let first = self.child(tp.parts, 0);
                let name = self.name_span(first);
                if span_is(self.source, name, "Self") {
                    if self.current_self.node == NODE_NONE {
                        self.errors.emit_span(
                            dc::SELF_ONLY_VALID_INSIDE_INTERFACE_EXTENSION,
                            name,
                            format("'Self' is only valid inside an interface or extension"),
                        );
                    } else if tp.parts.len >= 2 {
                        let assoc = self.name_span(self.child(tp.parts, 1));
                        let mut found = NODE_NONE;
                        let mut ai = self.self_aliases.len();
                        while ai > self.self_aliases_start as usize {
                            ai -= 1;
                            let iid = self.self_aliases[ai];
                            if span_eq(
                                self.source,
                                self.name_span(self.ast.at_const(iid).as_data.type_alias.name),
                                assoc,
                            ) {
                                found = iid;
                                break;
                            }
                        }
                        let cs = self.current_self;
                        if found != NODE_NONE {
                            self.ast.at(id).as_data.type_path.head = 1;
                            self.ast.set_resolution_def(id, DefId { module: self.ast.module, node: found });
                        } else if tp.parts.len == 2 && cs.module == self.ast.module && self.ast.at_const(cs.node).kind == NodeKind::NODE_INTERFACE && self.ast.ext(
                            cs.node,
                        ).interface_def.bounds.len != 0 {
                            self.ast.at(id).as_data.type_path.head = 0;
                            self.ast.set_resolution_def(id, cs);
                        } else {
                            self.errors.emit_span(
                                dc::NO_ASSOCIATED_TYPE_NAME_SCOPE,
                                assoc,
                                format("no associated type by this name in scope"),
                            );
                        }
                    } else {
                        let cs = self.current_self;
                        self.ast.set_resolution_def(id, cs);
                    }
                } else {
                    let what = if tp.parts.len >= 2 {
                        QUALIFIER
                    } else {
                        "type"
                    };
                    self.resolve_ref(id, first, Namespace::NS_TYPE, what);
                }
            }
            for i in 0..tp.args.len {
                self.resolve_generic_arg(self.child(tp.args, i));
            }
            let binds = self.ast.type_bindings(id);
            for i in 0..binds.len {
                self.resolve_type(self.ast.at_const(self.child(binds, i)).as_data.type_alias.ty);
            }
            return;
        }
        if kind == NodeKind::NODE_POINTER_TYPE || kind == NodeKind::NODE_REFERENCE_TYPE || kind == NodeKind::NODE_SLICE_TYPE || kind == NodeKind::NODE_DYN_TYPE {
            let it = self.ast.at_const(id).as_indirect_type();
            if kind == NodeKind::NODE_REFERENCE_TYPE || kind == NodeKind::NODE_SLICE_TYPE {
                self.resolve_lifetime(it.lifetime);
            }
            self.resolve_type(it.ty);
            return;
        }
        if kind == NodeKind::NODE_TUPLE_TYPE {
            let elems = self.ast.at_const(id).as_data.array_literal.elements;
            for i in 0..elems.len {
                let e = self.child(elems, i);
                self.resolve_type(e);
            }
            return;
        }
        if kind == NodeKind::NODE_ARRAY_TYPE {
            let at = self.ast.at_const(id).as_data.array_type;
            self.resolve_type(at.element);
            self.resolve_expr(at.length);
            return;
        }
        if kind == NodeKind::NODE_PATTERN_TYPE {
            let pt = self.ast.at_const(id).as_data.pattern_type;
            self.resolve_type(pt.base);
            if pt.pattern != NODE_NONE && self.ast.at_const(pt.pattern).kind == NodeKind::NODE_PATTERN_RANGE {
                let pr = self.ast.at_const(pt.pattern).as_pattern_range();
                if pr.start != NODE_NONE {
                    self.resolve_expr(self.ast.at_const(pr.start).as_data.single.value);
                }
                if pr.end != NODE_NONE {
                    self.resolve_expr(self.ast.at_const(pr.end).as_data.single.value);
                }
            }
            return;
        }
        if kind == NodeKind::NODE_FUNCTION_TYPE {
            let lt_mark = self.lt_open(id);
            let ft = self.ast.at_const(id).as_fn_type();
            let mut i: u32 = 0;
            while i < ft.params.len {
                let p = self.child(ft.params, i);
                self.resolve_type(p);
                i = i + 1;
            }
            i = 0;
            while i < ft.returns.len {
                let rr = self.child(ft.returns, i);
                self.resolve_type(rr);
                i = i + 1;
            }
            self.lt_owners.truncate(lt_mark as usize);
            return;
        }
    }

    fn resolve_type_name(self: &mut Self, id: NodeId) {
        if id == NODE_NONE {
            return;
        }
        if self.ast.at_const(id).kind == NodeKind::NODE_IDENTIFIER && span_is(self.source, self.name_span(id), "Self") {
            self.resolve_self_name(id);
        } else if self.ast.at_const(id).kind == NodeKind::NODE_IDENTIFIER {
            self.resolve_ref(id, id, Namespace::NS_TYPE, "type");
        } else {
            self.resolve_type(id);
        }
    }

    fn resolve_self_name(self: &mut Self, id: NodeId) {
        if self.current_self.node == NODE_NONE {
            self.errors.emit_span(
                dc::SELF_ONLY_VALID_INSIDE_INTERFACE_EXTENSION,
                self.name_span(id),
                format("'Self' is only valid inside an interface or extension"),
            );
            return;
        }
        let cs = self.current_self;
        self.ast.set_resolution_def(id, cs);
    }

    fn resolve_function(self: &mut Self, id: NodeId) {
        let fd = self.ast.ext(id).function;
        if fd.name != NODE_NONE && self.ast.at_const(fd.name).kind == NodeKind::NODE_FIELD_NAME {
            let b = self.ast.at_const(fd.name).as_data.single.value;
            self.resolve_ref(b, b, Namespace::NS_VALUE, "value");
        }
        let g = fd.is_ghost() as u32;
        self.ghost += g;
        self.scope_enter();
        let lt_mark = self.declare_lifetimes(id);
        self.declare_generics(fd.generics);
        let mut i: u32 = 0;
        while i < fd.params.len {
            let pid = self.child(fd.params, i);
            let param = self.ast.at_const(pid).as_parameter();
            self.declare(param.name, pid, Namespace::NS_VALUE);
            self.resolve_type(param.ty);
            i = i + 1;
        }
        self.resolve_attr_exprs(id, true);
        i = 0;
        while i < fd.returns.len {
            let rid = self.child(fd.returns, i);
            let rk = self.ast.at_const(rid).kind;
            if rk == NodeKind::NODE_PARAMETER {
                let rt = self.ast.at_const(rid).as_data.parameter.ty;
                self.resolve_type(rt);
            } else {
                self.resolve_type(rid);
            }
            i = i + 1;
        }
        self.resolve_where(fd.where_clause);
        let outer = self.cur_fn;
        self.cur_fn = id;
        self.resolve_contracts(id);
        if fd.body != NODE_NONE {
            self.resolve_block_stmts(fd.body);
        }
        self.cur_fn = outer;
        self.lt_owners.truncate(lt_mark as usize);
        self.scope_exit();
        self.ghost -= g;
    }

    fn resolve_type_alias(self: &mut Self, id: NodeId) {
        let ta = self.ast.at_const(id).as_data.type_alias;
        self.scope_enter();
        let lt_mark = self.declare_lifetimes(id);
        self.declare_generics(ta.generics);
        self.resolve_type(ta.ty);
        self.lt_owners.truncate(lt_mark as usize);
        self.scope_exit();
    }

    fn resolve_field_for_members(self: &mut Self, id: NodeId) {
        let fd = self.ast.ext_for(id);
        self.resolve_expr(fd.iterable);
        self.scope_enter();
        self.declare(fd.binding, id, Namespace::NS_VALUE);
        if fd.body != NODE_NONE {
            self.resolve_members(self.ast.at_const(fd.body).as_data.block.statements);
        }
        self.scope_exit();
    }

    fn resolve_field_if_members(self: &mut Self, id: NodeId) {
        let ifs = self.ast.at_const(id).as_data.if_stmt;
        self.resolve_expr(ifs.condition);
        if ifs.then_branch != NODE_NONE {
            self.resolve_members(self.ast.at_const(ifs.then_branch).as_data.block.statements);
        }
        if ifs.else_branch != NODE_NONE {
            if self.ast.at_const(ifs.else_branch).kind == NodeKind::NODE_FIELD_IF {
                self.resolve_field_if_members(ifs.else_branch);
            } else {
                self.resolve_members(self.ast.at_const(ifs.else_branch).as_data.block.statements);
            }
        }
    }

    fn resolve_init_fields(self: &mut Self, fields: NodeList) {
        for i in 0..fields.len {
            let fid = self.child(fields, i);
            let fk = self.ast.at_const(fid).kind;
            if fk == NodeKind::NODE_FIELD_INITIALIZER {
                let fi = self.ast.at_const(fid).as_data.field_initializer;
                if self.ast.at_const(fi.name).kind == NodeKind::NODE_FIELD_NAME {
                    let b = self.ast.at_const(fi.name).as_data.single.value;
                    self.resolve_ref(b, b, Namespace::NS_VALUE, "value");
                }
                self.resolve_expr(fi.value);
            } else if fk == NodeKind::NODE_FIELD_FOR {
                let fd = self.ast.ext_for(fid);
                self.resolve_expr(fd.iterable);
                self.scope_enter();
                self.declare(fd.binding, fid, Namespace::NS_VALUE);
                if fd.body != NODE_NONE {
                    self.resolve_init_fields(self.ast.at_const(fd.body).as_data.block.statements);
                }
                self.scope_exit();
            } else if fk == NodeKind::NODE_FIELD_IF {
                self.resolve_init_if(fid);
            }
        }
    }

    fn resolve_init_if(self: &mut Self, id: NodeId) {
        let ifs = self.ast.at_const(id).as_data.if_stmt;
        self.resolve_expr(ifs.condition);
        if ifs.then_branch != NODE_NONE {
            self.resolve_init_fields(self.ast.at_const(ifs.then_branch).as_data.block.statements);
        }
        if ifs.else_branch != NODE_NONE {
            if self.ast.at_const(ifs.else_branch).kind == NodeKind::NODE_FIELD_IF {
                self.resolve_init_if(ifs.else_branch);
            } else {
                self.resolve_init_fields(self.ast.at_const(ifs.else_branch).as_data.block.statements);
            }
        }
    }

    fn resolve_members(self: &mut Self, members: NodeList) {
        for i in 0..members.len {
            let mid = self.child(members, i);
            let mk = self.ast.at_const(mid).kind;
            if mk == NodeKind::NODE_FIELD {
                self.resolve_custom_attrs(mid);
                let fld = self.ast.at_const(mid).as_data.field;
                if self.ast.at_const(fld.name).kind == NodeKind::NODE_FIELD_NAME {
                    let b = self.ast.at_const(fld.name).as_data.single.value;
                    self.resolve_ref(b, b, Namespace::NS_VALUE, "value");
                } else {
                    self.declare(fld.name, mid, Namespace::NS_VALUE);
                }
                self.resolve_type(fld.ty);
            } else if mk == NodeKind::NODE_FIELD_FOR {
                self.resolve_field_for_members(mid);
            } else if mk == NodeKind::NODE_FIELD_IF {
                self.resolve_field_if_members(mid);
            } else {
                self.resolve_custom_attrs(mid);
                let vr = self.ast.at_const(mid).as_variant();
                self.declare(vr.name, mid, Namespace::NS_VALUE);
                self.resolve_expr(vr.value);
                for j in 0..vr.payload.len {
                    let pid = self.child(vr.payload, j);
                    let pk = self.ast.at_const(pid).kind;
                    if pk == NodeKind::NODE_FIELD {
                        self.resolve_custom_attrs(pid);
                        let pt = self.ast.at_const(pid).as_data.field.ty;
                        self.resolve_type(pt);
                    } else {
                        self.resolve_type(pid);
                    }
                }
            }
        }
    }

    fn self_aliases_open(self: &mut Self, items: NodeList) u32 {
        let old = self.self_aliases_start;
        self.self_aliases_start = self.self_aliases.len() as u32;
        for i in 0..items.len {
            let iid = self.child(items, i);
            if self.ast.at_const(iid).kind == NodeKind::NODE_TYPE_ALIAS {
                self.self_aliases.push(iid);
            }
        }
        return old;
    }

    fn self_aliases_close(self: &mut Self, old: u32) {
        self.self_aliases.truncate(self.self_aliases_start as usize);
        self.self_aliases_start = old;
    }

    fn resolve_associated_if(self: &mut Self, id: NodeId) {
        let ifs = self.ast.at_const(id).as_data.if_stmt;
        self.resolve_expr(ifs.condition);
        if ifs.then_branch != NODE_NONE {
            self.resolve_associated_items(self.ast.at_const(ifs.then_branch).as_data.block.statements);
        }
        if ifs.else_branch != NODE_NONE {
            if self.ast.at_const(ifs.else_branch).kind == NodeKind::NODE_FIELD_IF {
                self.resolve_associated_if(ifs.else_branch);
            } else {
                self.resolve_associated_items(self.ast.at_const(ifs.else_branch).as_data.block.statements);
            }
        }
    }

    fn resolve_associated_items(self: &mut Self, items: NodeList) {
        for i in 0..items.len {
            let iid = self.child(items, i);
            self.resolve_attr_exprs(iid, false);
            switch self.ast.at_const(iid).kind {
                NODE_FUNCTION => {
                    self.resolve_function(iid);
                },
                NODE_TYPE_ALIAS => {
                    self.resolve_type_alias(iid);
                },
                NODE_CONST => {
                    let cd = self.ast.at_const(iid).as_const_def();
                    self.resolve_type(cd.ty);
                    self.resolve_expr(cd.value);
                },
                NODE_FIELD_FOR => {
                    let fd = self.ast.ext_for(iid);
                    self.resolve_expr(fd.iterable);
                    self.scope_enter();
                    self.declare(fd.binding, iid, Namespace::NS_VALUE);
                    if fd.body != NODE_NONE {
                        self.resolve_associated_items(self.ast.at_const(fd.body).as_data.block.statements);
                    }
                    self.scope_exit();
                },
                NODE_FIELD_IF => {
                    self.resolve_associated_if(iid);
                },
                _ => {},
            }
        }
    }

    fn resolve_custom_attrs(self: &mut Self, owner: NodeId) {
        let n = self.ast.custom_attrs.len();
        for i in 0..n {
            if self.ast.custom_attrs.at(i).owner == owner {
                let ex = self.ast.custom_attrs.at(i).expr;
                self.resolve_expr(ex);
            }
        }
    }

    fn resolve_attr_exprs(self: &mut Self, owner: NodeId, params: bool) {
        if !params {
            self.resolve_custom_attrs(owner);
        }
        let ks: Slice<'static, AttrKind> = ATTR_EXPR_KINDS;
        for i in 0..ks.len() {
            if let Some(at) = self.ast.attr_expr_at(owner, i) {
                if attr_in_params(ks[i] as u8) == params {
                    let g = (ks[i] == AttrKind::ATTR_REFINES) as u32;
                    self.ghost += g;
                    self.resolve_expr(at.arg);
                    self.ghost -= g;
                }
            }
        }
    }

    fn resolve_item(self: &mut Self, id: NodeId) {
        self.resolve_attr_exprs(id, false);
        let kind = self.ast.at_const(id).kind;
        switch kind {
            NODE_FUNCTION => {
                self.resolve_function(id);
            },
            NODE_STRUCT | NODE_ENUM => {
                let ag = self.ast.ext_agg(id);
                self.scope_enter();
                let lt_mark = self.declare_lifetimes(id);
                self.declare_generics(ag.generics);
                if ag.is_tuple {
                    for i in 0..ag.members.len {
                        let mid = self.child(ag.members, i);
                        self.resolve_type(mid);
                    }
                } else {
                    self.resolve_members(ag.members);
                    self.ghost += 1;
                    self.resolve_members(self.ast.ghosts_of(id));
                    self.ghost -= 1;
                }
                self.lt_owners.truncate(lt_mark as usize);
                self.scope_exit();
            },
            NODE_INTERFACE => {
                let it = self.ast.ext(id).interface_def;
                self.scope_enter();
                let old_self = self.current_self;
                self.current_self = DefId { module: self.ast.module, node: id };
                let old_aliases = self.self_aliases_open(it.items);
                let lt_mark = self.declare_lifetimes(id);
                self.declare_generics(it.generics);
                self.resolve_bounds(it.bounds);
                self.resolve_associated_items(it.items);
                self.lt_owners.truncate(lt_mark as usize);
                self.current_self = old_self;
                self.self_aliases_close(old_aliases);
                self.scope_exit();
            },
            NODE_EXTEND => {
                let ex = self.ast.ext_extend(id);
                self.scope_enter();
                let lt_mark = self.declare_lifetimes(id);
                self.declare_generics(ex.generics);
                self.resolve_type(ex.target_type);
                self.resolve_type(ex.interface_type);
                if ex.target_type != NODE_NONE && self.package != null && self.ast.resolution(ex.target_type) == NODE_NONE {
                    let tk = self.ast.at_const(ex.target_type).kind;
                    if tk == NodeKind::NODE_TYPE_PATH {
                        let tparts = self.ast.at_const(ex.target_type).as_data.type_path.parts;
                        if tparts.len == 1 {
                            let seg0 = self.child(tparts, 0);
                            let b = bt_of_name(self.source, self.name_span(seg0));
                            let pkg = self.pkg();
                            let mut bd = NODE_NONE;
                            if b >= 0 {
                                bd = pkg.builtin_decl(b as BuiltinType);
                            }
                            if bd != NODE_NONE {
                                self.ast.set_resolution_def(ex.target_type, DefId { module: pkg.core_module, node: bd });
                            }
                        }
                    }
                }
                let old_self = self.current_self;
                let mut resolved = DefId { module: self.ast.module, node: NODE_NONE };
                if ex.target_type != NODE_NONE {
                    resolved = self.ast.resolution_def(ex.target_type);
                }
                if resolved.node != NODE_NONE {
                    self.current_self = resolved;
                } else {
                    self.current_self = DefId { module: self.ast.module, node: id };
                }
                let old_aliases = self.self_aliases_open(ex.items);
                self.resolve_associated_items(ex.items);
                self.self_aliases_close(old_aliases);
                self.current_self = old_self;
                self.lt_owners.truncate(lt_mark as usize);
                self.scope_exit();
            },
            NODE_TYPE_ALIAS => {
                self.resolve_type_alias(id);
            },
            NODE_CONST => {
                let cd = self.ast.at_const(id).as_const_def();
                self.resolve_type(cd.ty);
                self.resolve_expr(cd.value);
            },
            NODE_EXTERN_BLOCK => {
                let inner = self.ast.at_const(id).as_data.extern_block.items;
                for i in 0..inner.len {
                    self.resolve_item(self.child(inner, i));
                }
            },
            NODE_STATIC_ASSERT => {
                let left = self.ast.at_const(id).as_data.binary.left;
                self.resolve_expr(left);
            },
            _ => {},
        }
    }

    fn resolve_if(self: &mut Self, id: NodeId) {
        let ifd = self.ast.at_const(id).as_data.if_stmt;
        self.resolve_expr(ifd.condition);
        self.resolve_stmt(ifd.then_branch);
        if ifd.else_branch != NODE_NONE && self.ast.at_const(ifd.else_branch).kind == NodeKind::NODE_MATCH {
            self.resolve_expr(ifd.else_branch);
        } else {
            self.resolve_stmt(ifd.else_branch);
        }
    }

    fn resolve_block(self: &mut Self, id: NodeId) {
        self.scope_enter();
        self.resolve_block_stmts(id);
        self.scope_exit();
    }

    // Function/closure bodies share their parameter scope (C semantics) so top-level `let`
    // redeclaration of a parameter is rejected instead of emitting a duplicate C variable.
    fn resolve_contracts(self: &mut Self, owner: NodeId) {
        let (cs, ce) = self.ast.contracts_of(owner);
        self.ghost += 1;
        for i in cs..ce {
            let c = *self.ast.contracts.at(i as usize);
            if c.kind == CT_OLD || c.kind == CT_OLD_RUN {
                continue;
            }
            if c.binder != NODE_NONE {
                self.scope_enter();
                self.declare(self.ast.at_const(c.binder).as_data.parameter.name, c.binder, Namespace::NS_VALUE);
                self.resolve_expr(c.expr);
                self.scope_exit();
            } else {
                self.resolve_expr(c.expr);
            }
        }
        self.ghost -= 1;
    }

    fn resolve_block_stmts(self: &mut Self, id: NodeId) {
        let stmts = self.ast.at_const(id).as_data.block.statements;
        for i in 0..stmts.len {
            let cid = self.child(stmts, i);
            self.resolve_stmt(cid);
        }
    }

    // Resolve all identifier and type references inside one statement node.
    // Maintains `ghost` depth for `assert .. by`, `calc`, and `ghost let`/statement blocks,
    // enters lexical scopes for loop bindings and `select` arms, and records generic functions
    // containing `static_assert` in `ast.assert_fns` for per-instantiation verification.
    fn resolve_stmt(self: &mut Self, id: NodeId) {
        if id == NODE_NONE {
            return;
        }
        let kind = self.ast.at_const(id).kind;
        switch kind {
            NODE_BLOCK => {
                // Blocks with attached contracts (`assert .. by` or `calc` proof blocks) enter ghost mode.
                let (cs, ce) = self.ast.contracts_of(id);
                if ce > cs {
                    let c = *self.ast.contracts.at(cs as usize);
                    if c.kind == CT_CALC {
                        self.ghost += 1;
                        self.resolve_expr(c.expr);
                        self.resolve_block(id);
                        self.ghost -= 1;
                    } else if is_calc_step(c.kind) {
                        self.ghost += 1;
                        self.resolve_block(id);
                        self.resolve_expr(c.expr);
                        if c.binder != NODE_NONE {
                            self.resolve_expr(c.binder);
                        }
                        self.ghost -= 1;
                    } else {
                        self.ghost += 1;
                        self.resolve_block(id);
                        self.ghost -= 1;
                        self.resolve_contracts(id);
                    }
                } else {
                    self.resolve_block(id);
                }
            },
            NODE_LET => {
                let ld = self.ast.at_const(id).as_let();
                let (gs, ge) = self.ast.contracts_of(id);
                let g = (ge > gs) as u32;
                self.ghost += g;
                self.resolve_type(ld.ty);
                self.resolve_expr(ld.value);
                self.ghost -= g;
                let nmkind = self.ast.at_const(ld.name).kind;
                if nmkind == NodeKind::NODE_PATTERN_TUPLE {
                    let children = self.ast.at_const(ld.name).as_data.pattern.children;
                    for i in 0..children.len {
                        let cid = self.child(children, i);
                        self.declare(cid, cid, Namespace::NS_VALUE);
                        self.ast.set_resolution(cid, id);
                        if g != 0 {
                            self.ghost_decls.insert(cid);
                        }
                    }
                } else {
                    self.declare(ld.name, id, Namespace::NS_VALUE);
                    if g != 0 {
                        self.ghost_decls.insert(id);
                    }
                }
            },
            NODE_CONST => {
                let cd = self.ast.at_const(id).as_const_def();
                self.resolve_type(cd.ty);
                self.resolve_expr(cd.value);
                self.declare(cd.name, id, Namespace::NS_VALUE);
            },
            NODE_RETURN => {
                let values = self.ast.at_const(id).as_data.return_stmt.values;
                for i in 0..values.len {
                    let v = self.child(values, i);
                    self.resolve_expr(v);
                }
            },
            NODE_DEFER => {
                let v = self.ast.at_const(id).as_data.single.value;
                self.resolve_expr(v);
            },
            NODE_ASM => {
                let d = self.ast.ext(id).asm_stmt;
                self.resolve_expr(d.template);
                self.resolve_asm_operands(d.outputs);
                self.resolve_asm_operands(d.inputs);
                for i in 0..d.clobbers.len {
                    self.resolve_expr(self.child(d.clobbers, i));
                }
            },
            NODE_LAUNCH => {
                let inner = self.ast.at_const(id).as_data.single.value;
                let args = self.ast.at_const(inner).as_data.call.args;
                for i in 0..args.len {
                    self.resolve_expr(self.child(args, i));
                }
            },
            NODE_SELECT => {
                let arms = self.ast.at_const(id).as_data.block.statements;
                for i in 0..arms.len {
                    let a = self.child(arms, i);
                    let ad = self.ast.at_const(a).as_select_arm();
                    self.resolve_expr(ad.op);
                    self.resolve_expr(ad.value);
                    self.scope_enter();
                    self.resolve_stmt(ad.binding);
                    self.resolve_stmt(ad.body);
                    self.scope_exit();
                }
            },
            NODE_IF => {
                self.resolve_if(id);
            },
            NODE_WHILE => {
                let wd = self.ast.at_const(id).as_while();
                self.resolve_expr(wd.condition);
                self.resolve_contracts(id);
                self.resolve_block(wd.body);
            },
            NODE_FOR | NODE_INLINE_FOR => {
                let fr = self.ast.ext_for(id);
                self.resolve_expr(fr.iterable);
                self.scope_enter();
                if self.ast.at_const(fr.binding).kind == NodeKind::NODE_IDENTIFIER {
                    self.declare(fr.binding, id, Namespace::NS_VALUE);
                } else {
                    self.resolve_pattern(fr.binding);
                }
                self.resolve_contracts(id);
                self.resolve_block(fr.body);
                self.scope_exit();
            },
            NODE_PARALLEL_FOR => {
                let fr = self.ast.ext_for(id);
                self.resolve_expr(fr.iterable);
                self.resolve_expr(fr.body);
            },
            NODE_EXPRESSION_STATEMENT => {
                let v = self.ast.at_const(id).as_data.single.value;
                let (gs, ge) = self.ast.contracts_of(id);
                let g = (ge > gs) as u32;
                self.ghost += g;
                self.resolve_expr(v);
                self.ghost -= g;
            },
            NODE_STATIC_ASSERT => {
                let left = self.ast.at_const(id).as_data.binary.left;
                self.resolve_expr(left);
                let f = self.cur_fn;
                let n = self.ast.assert_fns.len();
                let generic = f != NODE_NONE && (self.ast.ext(f).function.generics.len != 0 || self.ast.extend_arity(f) > 0);
                if generic && (n == 0 || self.ast.assert_fns[n - 1] != f) {
                    self.ast.assert_fns.push(f);
                }
            },
            NODE_BREAK => {
                let v = self.ast.at_const(id).as_data.flow.value;
                self.resolve_expr(v);
            },
            _ => {},
        }
    }

    // Resolve all identifier, type, pattern, and capture references inside one expression node.
    // Binary left-spines iterate on `bin_spine` to avoid stack overflow on long operator chains;
    // calls to `lemma` functions enable ghost scope for their arguments, while method-call callees
    // register in `later_calls` so typecheck can validate lemma ghost-argument rules.
    fn resolve_expr(self: &mut Self, id: NodeId) {
        if id == NODE_NONE {
            return;
        }
        let kind = self.ast.at_const(id).kind;
        switch kind {
            NODE_IDENTIFIER => {
                self.resolve_ref(id, id, Namespace::NS_VALUE, "bare value");
            },
            NODE_UNARY => {
                let op = self.ast.at_const(id).as_data.unary.operand;
                self.resolve_expr(op);
            },
            NODE_INTERP => {
                let kids = self.ast.at_const(id).as_data.block.statements;
                for i in 0..kids.len {
                    self.resolve_expr(self.child(kids, i));
                }
            },
            NODE_ASSIGNMENT => {
                let bd = self.ast.at_const(id).as_binary();
                self.resolve_expr(bd.left);
                self.resolve_expr(bd.right);
            },
            NODE_FORALL | NODE_EXISTS => {
                let fr = self.ast.ext_for(id);
                self.resolve_expr(fr.iterable);
                self.scope_enter();
                self.declare(fr.binding, fr.binding, Namespace::NS_VALUE);
                self.resolve_block(fr.body);
                self.scope_exit();
            },
            NODE_OLD => {
                self.resolve_expr(self.ast.at_const(id).as_data.single.value);
            },
            NODE_BINARY => {
                // Descend left-associative chains iteratively in `bin_spine` so deep chains cannot overflow the stack.
                let base = self.bin_spine.len();
                let mut n = id;
                while self.ast.at_const(n).kind == NodeKind::NODE_BINARY {
                    self.bin_spine.push(n);
                    n = self.ast.at_const(n).as_data.binary.left;
                }
                self.resolve_expr(n);
                while self.bin_spine.len() > base {
                    let b = self.bin_spine.pop().unwrap();
                    self.resolve_expr(self.ast.at_const(b).as_data.binary.right);
                }
            },
            NODE_CALL => {
                let cd = self.ast.at_const(id).as_data.call;
                let callee_kind = self.ast.at_const(cd.callee).kind;
                let mut later = false;
                if callee_kind == NodeKind::NODE_IDENTIFIER && self.ast.resolution_def(cd.callee).node == NODE_NONE {
                    let cname = self.name_span(cd.callee);
                    let v = self.sym_lookup(cname, Namespace::NS_VALUE);
                    if v.decl != NODE_NONE {
                        self.resolve_ref_hit(cd.callee, v.decl, v.idx, Namespace::NS_VALUE);
                    } else {
                        let t = self.sym_lookup(cname, Namespace::NS_TYPE);
                        if t.decl != NODE_NONE {
                            self.resolve_ref_hit(cd.callee, t.decl, t.idx, Namespace::NS_TYPE);
                        } else {
                            self.resolve_ref_miss(cd.callee, cname, Namespace::NS_VALUE, "bare value");
                        }
                    }
                } else {
                    let ck = self.ast.at_const(cd.callee).kind;
                    later = self.ghost == 0 && (ck == NodeKind::NODE_MEMBER || ck == NodeKind::NODE_GENERIC_SPECIALIZATION && self.ast.at_const(
                        self.ast.at_const(cd.callee).as_data.specialization.expression,
                    ).kind == NodeKind::NODE_MEMBER);
                    if later {
                        self.later_calls.push(id);
                    }
                    self.resolve_expr(cd.callee);
                }
                let g = self.is_lemma(cd.callee) as u32;
                self.ghost += g;
                for i in 0..cd.args.len {
                    let a = self.child(cd.args, i);
                    self.resolve_expr(a);
                }
                self.ghost -= g;
                if later {
                    let _ = self.later_calls.pop();
                }
            },
            NODE_INDEX => {
                let ix = self.ast.at_const(id).as_data.index;
                self.resolve_expr(ix.object);
                self.resolve_expr(ix.index);
            },
            NODE_MEMBER => {
                self.resolve_member(id);
            },
            NODE_CAST => {
                let ct = self.ast.at_const(id).as_cast();
                self.resolve_expr(ct.expression);
                self.resolve_type(ct.ty);
            },
            NODE_SIZEOF | NODE_ALIGNOF => {
                self.resolve_sizeof(id);
            },
            NODE_VA_EXPR => {
                let vo = self.ast.at_const(id).as_data.va_op;
                self.resolve_expr(vo.ap);
                if vo.op == VA_ARG {
                    self.resolve_type(vo.extra);
                } else if vo.op == VA_START {
                    self.resolve_expr(vo.extra);
                }
            },
            NODE_GENERIC_SPECIALIZATION => {
                let sp = self.ast.at_const(id).as_data.specialization;
                let inner_kind = self.ast.at_const(sp.expression).kind;
                if inner_kind == NodeKind::NODE_IDENTIFIER {
                    let iname = self.name_span(sp.expression);
                    let v = self.sym_lookup(iname, Namespace::NS_VALUE);
                    if v.decl != NODE_NONE {
                        self.resolve_ref_hit(sp.expression, v.decl, v.idx, Namespace::NS_VALUE);
                    } else if self.name_resolves(iname, Namespace::NS_VALUE) && !span_is(self.source, iname, "dangling") {
                        self.resolve_ref(sp.expression, sp.expression, Namespace::NS_VALUE, "value");
                    } else {
                        self.resolve_ref(sp.expression, sp.expression, Namespace::NS_TYPE, "type");
                    }
                } else {
                    self.resolve_expr(sp.expression);
                }
                let g = self.is_lemma(sp.expression) as u32;
                self.ghost += g;
                for i in 0..sp.types.len {
                    self.resolve_generic_arg(self.child(sp.types, i));
                }
                self.ghost -= g;
            },
            NODE_MATCH => {
                let md = self.ast.at_const(id).as_data.match_expr;
                self.resolve_expr(md.value);
                for i in 0..md.arms.len {
                    let aid = self.child(md.arms, i);
                    let arm = self.ast.at_const(aid).as_data.match_arm;
                    self.scope_enter();
                    self.resolve_pattern(arm.pattern);
                    self.resolve_expr(arm.guard);
                    self.resolve_expr(arm.body);
                    self.scope_exit();
                }
            },
            NODE_MATCHES => {
                let arm = self.ast.at_const(id).as_data.match_arm;
                self.resolve_expr(arm.body);
                self.scope_enter();
                self.resolve_pattern(arm.pattern);
                self.resolve_expr(arm.guard);
                self.scope_exit();
            },
            NODE_WHILE => {
                let body = self.ast.at_const(id).as_data.while_stmt.body;
                self.resolve_contracts(id);
                self.resolve_block(body);
            },
            NODE_ARRAY_LITERAL | NODE_TUPLE => {
                let elements = self.ast.at_const(id).as_data.array_literal.elements;
                for i in 0..elements.len {
                    let eid = self.child(elements, i);
                    let ek = self.ast.at_const(eid).kind;
                    if ek == NodeKind::NODE_FIELD_INITIALIZER {
                        let fi = self.ast.at_const(eid).as_data.field_initializer;
                        self.resolve_expr(fi.name);
                        self.resolve_expr(fi.value);
                    } else {
                        self.resolve_expr(eid);
                    }
                }
            },
            NODE_STRUCT_INITIALIZER => {
                let si = self.ast.at_const(id).as_data.struct_initializer;
                self.resolve_type_name(si.ty);
                self.resolve_init_fields(si.fields);
                if si.base != NODE_NONE {
                    self.resolve_expr(si.base);
                }
            },
            NODE_BLOCK => {
                self.resolve_block(id);
            },
            NODE_CLOSURE => {
                self.resolve_closure(id);
            },
            NODE_IF => {
                self.resolve_if(id);
            },
            NODE_RANGE => {
                let pr = self.ast.at_const(id).as_pattern_range();
                self.resolve_expr(pr.start);
                self.resolve_expr(pr.end);
            },
            _ => {},
        }
    }

    fn resolve_member(self: &mut Self, id: NodeId) {
        let mb = self.ast.at_const(id).as_member();
        if mb.member != NODE_NONE && self.ast.at_const(mb.member).kind == NodeKind::NODE_FIELD_NAME {
            self.resolve_expr(mb.object);
            let b = self.ast.at_const(mb.member).as_data.single.value;
            self.resolve_ref(b, b, Namespace::NS_VALUE, "value");
            for i in 0..mb.targs.len {
                self.resolve_generic_arg(self.child(mb.targs, i));
            }
            return;
        }
        let ms = self.name_span(mb.member);
        if mb.path && self.variant_name(self.source.slice(ms.start as usize, ms.end as usize)) && self.name_resolves(
            ms,
            Namespace::NS_VALUE,
        ) {
            self.ast.bare_taken.insert(id);
        }
        if mb.path && self.resolve_qualified_member(id) {
            return;
        }
        let obj_kind = self.ast.at_const(mb.object).kind;
        if mb.path && obj_kind == NodeKind::NODE_IDENTIFIER && span_is(self.source, self.name_span(mb.object), "Self") {
            self.resolve_self_name(mb.object);
        } else if mb.path && obj_kind == NodeKind::NODE_IDENTIFIER {
            self.resolve_ref(mb.object, mb.object, Namespace::NS_TYPE, QUALIFIER);
        } else {
            self.resolve_expr(mb.object);
        }
        for i in 0..mb.targs.len {
            self.resolve_generic_arg(self.child(mb.targs, i));
        }
    }

    fn resolve_sizeof(self: &mut Self, id: NodeId) {
        let v = self.ast.at_const(id).as_data.single.value;
        let vk = self.ast.at_const(v).kind;
        if vk == NodeKind::NODE_TYPE_PATH {
            let tp = self.ast.at_const(v).as_data.type_path;
            if tp.parts.len == 1 && tp.args.len == 0 {
                let first = self.child(tp.parts, 0);
                let name = self.name_span(first);
                if is_builtin_type(self.source, name) || span_is(self.source, name, "Self") {
                    self.resolve_type(v);
                    return;
                }
                let look = self.sym_lookup(name, Namespace::NS_TYPE);
                if look.decl != NODE_NONE {
                    self.resolve_ref_hit(v, look.decl, look.idx, Namespace::NS_TYPE);
                    return;
                }
                if self.package != null {
                    let pkg = self.pkg();
                    let mut hit = self.glob_lookup(name, true);
                    if hit.node == NODE_NONE {
                        hit = self.prelude_seen(
                            pkg.prelude_lookup(diag::span_str(self.source, name.start, name.end), true),
                        );
                    }
                    if hit.node != NODE_NONE {
                        self.ast.set_resolution_def(v, DefId { module: hit.mid, node: hit.node });
                        return;
                    }
                }
                self.resolve_ref(v, first, Namespace::NS_VALUE, "type or value");
                return;
            }
        }
        self.resolve_type(v);
    }

    fn resolve_asm_operands(self: &mut Self, ops: NodeList) {
        let mut i: u32 = 0;
        while i < ops.len {
            self.resolve_expr(self.child(ops, i));
            if i + 1 < ops.len {
                self.resolve_expr(self.child(ops, i + 1));
            }
            i = i + 2;
        }
    }

    fn resolve_closure(self: &mut Self, id: NodeId) {
        if self.closures.len() >= 8 {
            let sp = self.ast.at_const(id).span;
            self.errors.emit_span(
                dc::CLOSURES_NESTED_TOO_DEEPLY_MAX_8,
                sp,
                format("closures nested too deeply (max 8)"),
            );
            return;
        }
        let cl = self.ast.ext_closure(id);
        self.scope_enter();
        self.closures.push(ClosureScope { floor: self.symbols.len() as u32, caps: Vector::<NodeId>::new(), node: id });
        for i in 0..cl.params.len {
            let pid = self.child(cl.params, i);
            let param = self.ast.at_const(pid).as_parameter();
            self.declare(param.name, pid, Namespace::NS_VALUE);
            self.closure_param = true;
            self.resolve_type(param.ty);
            self.closure_param = false;
        }
        for i in 0..cl.returns.len {
            self.resolve_type(self.ast.slot_type_node(self.child(cl.returns, i)));
        }
        if cl.expr_body {
            self.resolve_expr(cl.body);
        } else {
            self.resolve_block_stmts(cl.body);
        }
        let top = self.closures.len() - 1;
        let ncaps = self.closures[top].caps.len();
        let mark = self.ast.mark();
        for k in 0..ncaps {
            let cap = self.closures[top].caps[k];
            let _ = self.cap_seen.remove(&(top as u64 << 32 | cap as u64));
            self.ast.push(cap);
        }
        let list = self.ast.commit(mark);
        self.ast.ext_mut(id).closure.captures = list;
        self.closures.truncate(top);
        self.scope_exit();
    }

    fn resolve_pattern(self: &mut Self, id: NodeId) {
        if id == NODE_NONE {
            return;
        }
        let kind = self.ast.at_const(id).kind;
        switch kind {
            NODE_IDENTIFIER => {
                self.declare(id, id, Namespace::NS_VALUE);
            },
            NODE_PATTERN_NAME => {
                let pd = self.ast.at_const(id).as_data.pattern;
                self.declare(pd.name, id, Namespace::NS_VALUE);
                for i in 0..pd.children.len {
                    let s = self.child(pd.children, i);
                    self.resolve_pattern(s);
                }
            },
            NODE_PATTERN_TUPLE | NODE_PATTERN_STRUCT | NODE_PATTERN_FIELD | NODE_PATTERN_SLICE => {
                let children = self.ast.at_const(id).as_data.pattern.children;
                if self.ast.at_const(id).kind != NodeKind::NODE_PATTERN_FIELD && self.ast.at_const(id).kind != NodeKind::NODE_PATTERN_SLICE {
                    self.resolve_expr(self.ast.at_const(id).as_data.pattern.qual);
                }
                for i in 0..children.len {
                    let c = self.child(children, i);
                    self.resolve_pattern(c);
                }
            },
            NODE_PATTERN_REST => {
                let rpat = self.ast.at_const(id).as_data.pattern.name;
                if rpat != NODE_NONE {
                    self.resolve_pattern(rpat);
                }
            },
            NODE_PATTERN_OR => {
                let children = self.ast.at_const(id).as_data.pattern.children;
                if children.len != 0 {
                    let c0 = self.child(children, 0);
                    self.resolve_pattern(c0);
                }
                for i in 1..children.len {
                    let c = self.child(children, i);
                    self.resolve_pattern_consts(c);
                }
            },
            NODE_PATTERN_LITERAL | NODE_PATTERN_RANGE => {
                self.resolve_pattern_consts(id);
            },
            _ => {},
        }
    }

    fn resolve_pattern_consts(self: &mut Self, id: NodeId) {
        if id == NODE_NONE {
            return;
        }
        let n = *self.ast.at_const(id);
        if n.kind == NodeKind::NODE_PATTERN_LITERAL {
            self.resolve_expr(n.as_data.single.value);
            return;
        }
        if n.kind == NodeKind::NODE_PATTERN_RANGE {
            self.resolve_pattern_consts(n.as_data.pattern_range.start);
            self.resolve_pattern_consts(n.as_data.pattern_range.end);
            return;
        }
        if n.kind == NodeKind::NODE_PATTERN_NAME || n.kind == NodeKind::NODE_PATTERN_TUPLE || n.kind == NodeKind::NODE_PATTERN_STRUCT || n.kind == NodeKind::NODE_PATTERN_FIELD || n.kind == NodeKind::NODE_PATTERN_OR || n.kind == NodeKind::NODE_PATTERN_SLICE {
            if n.kind == NodeKind::NODE_PATTERN_TUPLE || n.kind == NodeKind::NODE_PATTERN_STRUCT {
                self.resolve_expr(n.as_data.pattern.qual);
            }
            let children = n.as_data.pattern.children;
            for i in 0..children.len {
                self.resolve_pattern_consts(self.child(children, i));
            }
        }
    }

    fn collect_items(self: &mut Self, items: NodeList) {
        for i in 0..items.len {
            let id = self.child(items, i);
            switch self.ast.at_const(id).kind {
                NODE_FUNCTION => {
                    let nm = self.ast.ext_name(id);
                    self.declare(nm, id, Namespace::NS_VALUE);
                },
                NODE_CONST => {
                    let nm = self.ast.at_const(id).as_data.const_def.name;
                    self.declare(nm, id, Namespace::NS_VALUE);
                },
                NODE_STRUCT | NODE_ENUM => {
                    let nm = self.ast.ext_name(id);
                    self.declare(nm, id, Namespace::NS_TYPE);
                },
                NODE_INTERFACE => {
                    let nm = self.ast.ext_name(id);
                    self.declare(nm, id, Namespace::NS_TYPE);
                },
                NODE_TYPE_ALIAS => {
                    let nm = self.ast.at_const(id).as_data.type_alias.name;
                    self.declare(nm, id, Namespace::NS_TYPE);
                },
                NODE_EXTERN_BLOCK => {
                    self.collect_items(self.ast.at_const(id).as_data.extern_block.items);
                },
                _ => {},
            }
        }
    }

    const fn package_file<'a>(self: &Self) str<'a> {
        if self.package == null {
            return "";
        }
        let pkg = self.pkg();
        let m = self.ast.module;
        if m as usize < pkg.modules.len() {
            return pkg.modules[m as usize].file.as_str();
        }
        return "";
    }

    pub(package) fn resolve(self: &mut Self) {
        let items = self.ast.at_const(self.ast.root).as_data.program.items;
        self.ast.init_resolutions();
        self.ast.assert_fns.clear();
        if self.package != null {
            self.build_names = self.pkg().build_module == self.ast.module as i32;
            self.target_names = self.pkg().is_target_module(self.ast.module);
        }
        for i in 0..self.ast.bc_errs.len() {
            let e = self.ast.bc_errs.at(i);
            self.errors.emit_span(dc::UNKNOWN_BUILD_VARIANT, e.span, e.msg.clone());
        }
        self.scan_imports();
        self.scope_enter();
        self.collect_items(items);
        for i in 0..items.len {
            let cid = self.child(items, i);
            let t0 = if self.package != null && self.pkg().icost_on {
                std::parallel::platform::now_ns()
            } else {
                0u64
            };
            self.resolve_item(cid);
            if t0 != 0 {
                let ic = unsafe &mut *self.pkg().icost_rs.get();
                ic.push(self.ast.module as u64 << 32 | cid as u64);
                ic.push(std::parallel::platform::now_ns() - t0);
            }
        }
        self.scope_exit();
        if self.ast.ghost_refs.len() > 1 {
            self.ast.ghost_refs.sort();
        }
        if self.ast.ghost_types.len() > 1 {
            self.ast.ghost_types.sort();
        }
        if self.package != null {
            self.check_leaks(items);
        }
        if self.lint {
            self.lint_module();
        }
        let fstr = self.package_file();
        self.errors.finalize(self.source, fstr);
    }

    fn check_leaks(self: &mut Self, items: NodeList) {
        for i in 0..items.len {
            let id = self.child(items, i);
            let n = *self.ast.at_const(id);
            switch n.kind {
                NODE_FUNCTION => self.leak_fn(id, self.ast.ext(id).function.vis),
                NODE_STRUCT | NODE_ENUM => {
                    let v = self.ast.ext(id).aggregate.vis;
                    self.leak_generics(self.ast.ext(id).aggregate.generics, v);
                    for k in 0..self.ast.ext(id).aggregate.members.len {
                        let mn = *self.ast.at_const(self.child(self.ast.ext(id).aggregate.members, k));
                        if mn.kind == NodeKind::NODE_FIELD && mn.as_data.field.vis != VIS_PRIVATE {
                            self.leak_type(mn.as_data.field.ty, pick(mn.as_data.field.vis < v, mn.as_data.field.vis, v));
                        } else if mn.kind == NodeKind::NODE_VARIANT {
                            self.leak_list(mn.as_data.variant.payload, v);
                        }
                    }
                },
                NODE_TYPE_ALIAS => {
                    self.leak_generics(n.as_data.type_alias.generics, n.as_data.type_alias.vis);
                    self.leak_type(n.as_data.type_alias.ty, n.as_data.type_alias.vis);
                },
                NODE_INTERFACE => {
                    let v = self.ast.ext(id).interface_def.vis;
                    self.leak_generics(self.ast.ext(id).interface_def.generics, v);
                    self.leak_list(self.ast.ext(id).interface_def.bounds, v);
                    for k in 0..self.ast.ext(id).interface_def.items.len {
                        let m = self.child(self.ast.ext(id).interface_def.items, k);
                        if self.ast.at_const(m).kind == NodeKind::NODE_FUNCTION {
                            self.leak_fn(m, v);
                        }
                    }
                },
                NODE_CONST => self.leak_type(n.as_data.const_def.ty, n.as_data.const_def.vis),
                NODE_EXTEND => {
                    if self.ast.ext(id).extend_def.interface_type == NODE_NONE {
                        let td = self.ast.resolution_def(self.ast.ext(id).extend_def.target_type);
                        let tv = if td.node == NODE_NONE {
                            VIS_PUB
                        } else {
                            self.pkg().decl_vis(td.module, td.node)
                        };
                        for k in 0..self.ast.ext(id).extend_def.items.len {
                            let m = self.child(self.ast.ext(id).extend_def.items, k);
                            let mn = *self.ast.at_const(m);
                            if mn.kind == NodeKind::NODE_FUNCTION {
                                self.leak_fn(
                                    m,
                                    pick(self.ast.ext(m).function.vis < tv, self.ast.ext(m).function.vis, tv),
                                );
                            } else if mn.kind == NodeKind::NODE_CONST {
                                self.leak_type(
                                    mn.as_data.const_def.ty,
                                    pick(mn.as_data.const_def.vis < tv, mn.as_data.const_def.vis, tv),
                                );
                            }
                        }
                    }
                },
                NODE_EXTERN_BLOCK => self.check_leaks(n.as_data.extern_block.items),
                _ => {},
            }
        }
    }

    fn leak_fn(self: &mut Self, f: NodeId, v: u8) {
        let fd = self.ast.ext(f).function;
        self.leak_generics(fd.generics, v);
        for k in 0..fd.params.len {
            self.leak_type(self.ast.at_const(self.child(fd.params, k)).as_data.parameter.ty, v);
        }
        self.leak_list(fd.returns, v);
        for k in 0..fd.where_clause.len {
            let wp = self.ast.at_const(self.child(fd.where_clause, k)).as_data.where_predicate;
            self.leak_type(wp.ty, v);
            self.leak_list(wp.bounds, v);
        }
    }

    fn leak_generics(self: &mut Self, gs: NodeList, v: u8) {
        for k in 0..gs.len {
            let g = self.ast.ext_gparam(self.child(gs, k));
            self.leak_list(g.bounds, v);
            self.leak_type(g.default_type, v);
            self.leak_type(g.const_type, v);
        }
    }

    fn leak_list(self: &mut Self, ts: NodeList, v: u8) {
        for k in 0..ts.len {
            self.leak_type(self.child(ts, k), v);
        }
    }

    fn leak_type(self: &mut Self, t: NodeId, v: u8) {
        if t == NODE_NONE || v < VIS_MODULE {
            return;
        }
        let n = *self.ast.at_const(t);
        switch n.kind {
            NODE_TYPE_PATH => {
                let d = self.ast.resolution_def(t);
                if d.node != NODE_NONE {
                    let pkg = self.pkg();
                    let da = pkg.module_ast_const(d.module);
                    let k = da.at_const(d.node).kind;
                    let tv = pkg.decl_vis(d.module, d.node);
                    let named = (k == NodeKind::NODE_STRUCT || k == NodeKind::NODE_ENUM || k == NodeKind::NODE_TYPE_ALIAS || k == NodeKind::NODE_INTERFACE) && da.container_of(
                        d.node,
                    ) == NODE_NONE;
                    if named && !pkg.vis_covers(self.ast.module, v, d.module, tv) {
                        let sp = n.span;
                        self.errors.emit_span(
                            dc::LESS_VISIBLE_THAN_ITEM_NAMES,
                            sp,
                            format(
                                "'{}' is less visible than the {}item that names it",
                                diag::span_str(self.source, sp.start, sp.end),
                                vis_text(v),
                            ),
                        );
                        self.errors.note(
                            format(
                                "it is {}: widen it, or narrow the item",
                                if tv < VIS_MODULE {
                                    "private to its file"
                                } else {
                                    vis_text(tv).trim()
                                },
                            ),
                        );
                    }
                }
                self.leak_list(self.ast.at_const(t).as_data.type_path.args, v);
                for k in 0..self.ast.type_bindings(t).len {
                    self.leak_type(self.ast.at_const(self.child(self.ast.type_bindings(t), k)).as_data.type_alias.ty, v);
                }
            },
            NODE_POINTER_TYPE | NODE_REFERENCE_TYPE | NODE_SLICE_TYPE | NODE_DYN_TYPE => self.leak_type(
                n.as_data.indirect_type.ty,
                v,
            ),
            NODE_TUPLE_TYPE => self.leak_list(n.as_data.array_literal.elements, v),
            NODE_ARRAY_TYPE => self.leak_type(n.as_data.array_type.element, v),
            NODE_PATTERN_TYPE => self.leak_type(n.as_data.pattern_type.base, v),
            NODE_FUNCTION_TYPE => {
                self.leak_list(n.as_data.function_type.params, v);
                self.leak_list(n.as_data.function_type.returns, v);
            },
            _ => {},
        }
    }

    pub(package) const fn has_errors(self: &Self) bool {
        return self.errors.has_errors();
    }
    pub(package) fn log_errors(self: &Self) {
        self.errors.log();
    }

    fn lint_warn_unused(self: &mut Self, what: str, name: NodeId) {
        let sp = self.name_span(name);
        if sp.end <= sp.start {
            return;
        }
        if self.source[sp.start as usize] == b'_' {
            return;
        }
        if span_is(self.source, sp, "self") || self.ast.bc_removed_name(
            self.source.slice(sp.start as usize, sp.end as usize),
        ) {
            return;
        }
        self.errors.warn_span(
            dc::UNUSED_BINDING,
            sp,
            format("unused {} '{}'", what, diag::span_str(self.source, sp.start, sp.end)),
        );
        self.errors.fix(sp.start, sp.start, 1);
    }
    // Runs unused-binding, adjacent dead-store, and unused-label lints in one pass.
    // Walks only `lint_decls` so `@platform`-dropped AST nodes are excluded; interface/conformance
    // parameters, `self`, `_`-prefixed names, and naked-function parameters are exempt.
    fn lint_module(self: &mut Self) {
        let n = self.ast.nnodes();
        let me = self.ast.module;
        let mut fl = Vector::<u8>::new();
        fl.resize_default(n);
        for arena in 0..2 {
            let sv = if arena == 1 {
                &self.ast.b.resolutions
            } else {
                &self.ast.resolutions
            };
            assert(!sv.frozen(), "resolutions are frozen during resolution");
            let base = sv.base_slice();
            for x in 0..base.len() {
                let d = base[x];
                if d.node == NODE_NONE || d.module != me {
                    continue;
                }
                let i = if arena == 1 {
                    x as NodeId | NODE_BODY
                } else {
                    x as NodeId
                };
                if i != d.node && self.ast.valid(d.node) {
                    fl.set(self.ast.dense(d.node), L_USED);
                }
            }
        }
        let items = self.ast.at_const(self.ast.root).as_data.program.items;
        for k in 0..items.len {
            let iid = self.ast.list(items)[k as usize];
            let ik = self.ast.at_const(iid).kind;
            let is_iface_ext = ik == NodeKind::NODE_EXTEND && self.ast.ext(iid).extend_def.interface_type != NODE_NONE;
            if ik != NodeKind::NODE_INTERFACE && !is_iface_ext {
                continue;
            }
            let ms = if is_iface_ext {
                self.ast.ext(iid).extend_def.items
            } else {
                self.ast.ext(iid).interface_def.items
            };
            for j in 0..ms.len {
                let mid = self.ast.list(ms)[j as usize];
                if self.ast.at_const(mid).kind != NodeKind::NODE_FUNCTION {
                    continue;
                }
                let ps = self.ast.ext(mid).function.params;
                for q in 0..ps.len {
                    let pid = self.ast.list(ps)[q as usize];
                    if self.ast.valid(pid) {
                        fl.set(self.ast.dense(pid), L_USED);
                    }
                }
            }
        }
        for i in 0..self.lint_decls.len() {
            let d = self.lint_decls[i];
            if self.ast.valid(d) {
                let k = self.ast.dense(d);
                fl.set(k, fl[k] | L_SEEN);
            }
        }
        let mut stores = Vector::<DeadStore>::new();
        let mut flows = Vector::<LabelFlow>::new();
        let mut loops = Vector::<LabelFlow>::new();
        let mut k9: usize = 1;
        while k9 < n {
            let i = self.ast.nth_id(k9);
            k9 += 1;
            let nd = *self.ast.at_const(i);
            if nd.kind == NodeKind::NODE_BLOCK {
                self.ds_block(i, &mut stores);
            } else if nd.kind == NodeKind::NODE_UNARY && nd.as_unary().op == TokenType::Ampersand {
                self.ds_exempt_borrow(&mut fl, nd.as_data.unary.operand);
            } else if nd.kind == NodeKind::NODE_CLOSURE {
                self.ds_exempt_caps(&mut fl, self.ast.ext(i).closure.captures);
            } else if nd.kind == NodeKind::NODE_BREAK || nd.kind == NodeKind::NODE_CONTINUE {
                let fl = nd.as_data.flow.label;
                if fl.end > fl.start {
                    flows.push(LabelFlow { label: fl, span: nd.span });
                }
            } else if nd.kind == NodeKind::NODE_WHILE || nd.kind == NodeKind::NODE_FOR {
                let lsp = if nd.kind == NodeKind::NODE_WHILE {
                    nd.as_data.while_stmt.label
                } else {
                    self.ast.ext(i).for_stmt.label
                };
                if lsp.end > lsp.start {
                    loops.push(LabelFlow { label: lsp, span: nd.span });
                }
            }
            if nd.kind == NodeKind::NODE_LET {
                if (fl[k9 - 1] & (L_SEEN | L_USED)) == L_SEEN && nd.as_data.let_stmt.name != NODE_NONE {
                    self.lint_warn_unused("variable", nd.as_data.let_stmt.name);
                }
            } else if nd.kind == NodeKind::NODE_FUNCTION && self.ast.ext(i).function.body != NODE_NONE && !self.ast.ext(
                i,
            ).function.is_intrinsic() && (self.ast.unsafe_claims(i) & UNSAFE_NAKED) == 0 || nd.kind == NodeKind::NODE_CLOSURE {
                let params = if nd.kind == NodeKind::NODE_CLOSURE {
                    self.ast.ext(i).closure.params
                } else {
                    self.ast.ext(i).function.params
                };
                for k in 0..params.len {
                    let pid = self.ast.list(params)[k as usize];
                    let pk = self.ast.at_const(pid).kind;
                    let pd = self.ast.dense(pid);
                    if (fl[pd] & (L_SEEN | L_USED)) == L_SEEN && pk == NodeKind::NODE_PARAMETER {
                        let pname = self.ast.at_const(pid).as_data.parameter.name;
                        self.lint_warn_unused("parameter", pname);
                    }
                }
            }
        }
        self.lint_dead_stores(&fl, &stores);
        self.lint_unused_labels(&mut flows, &loops);
    }

    // Tight dead-store scope (zero false positives): adjacent plain `=` stores to the same bare local
    // in one block where the second RHS does not read it; address-taken and captured locals are exempt.
    const fn ds_root_decl(self: &Self, id: NodeId) NodeId {
        if self.ast.at_const(id).kind != NodeKind::NODE_IDENTIFIER {
            return NODE_NONE;
        }
        let d = self.ast.resolution_def(id);
        if d.node == NODE_NONE || d.module != self.ast.module {
            return NODE_NONE;
        }
        let k = self.ast.at_const(d.node).kind;
        if k == NodeKind::NODE_LET || k == NodeKind::NODE_PARAMETER || k == NodeKind::NODE_PATTERN_NAME {
            return d.node;
        }
        return NODE_NONE;
    }

    fn ds_assign_of(self: &Self, sid: NodeId) NodeId {
        if self.ast.at_const(sid).kind != NodeKind::NODE_EXPRESSION_STATEMENT {
            return NODE_NONE;
        }
        let mut v = self.ast.at_const(sid).as_data.single.value;
        while self.ast.at_const(v).kind == NodeKind::NODE_UNARY && (self.ast.at_const(v).as_unary().op == TokenType::Move || self.ast.at_const(
            v,
        ).as_unary().op == TokenType::Unsafe) {
            v = self.ast.at_const(v).as_data.unary.operand;
        }
        if self.ast.at_const(v).kind == NodeKind::NODE_ASSIGNMENT && self.ast.at_const(v).as_binary().op == TokenType::Equal {
            return v;
        }
        return NODE_NONE;
    }

    const fn ds_decl_name(self: &Self, decl: NodeId) tok::Span {
        let dn = self.ast.at_const(decl);
        if dn.kind == NodeKind::NODE_LET {
            return self.name_span(dn.as_data.let_stmt.name);
        }
        if dn.kind == NodeKind::NODE_PARAMETER {
            return self.name_span(dn.as_data.parameter.name);
        }
        return self.name_span(dn.as_data.pattern.name);
    }

    fn ds_exempt_borrow(self: &Self, fl: &mut Vector<u8>, operand: NodeId) {
        let mut o = operand;
        loop {
            let ok = self.ast.at_const(o).kind;
            if ok == NodeKind::NODE_MEMBER && !self.ast.at_const(o).as_member().path {
                o = self.ast.at_const(o).as_data.member.object;
            } else if ok == NodeKind::NODE_INDEX {
                o = self.ast.at_const(o).as_data.index.object;
            } else if ok == NodeKind::NODE_UNARY {
                o = self.ast.at_const(o).as_data.unary.operand;
            } else {
                break;
            }
        }
        let d = self.ds_root_decl(o);
        if d != NODE_NONE {
            let k = self.ast.dense(d);
            fl.set(k, fl[k] | L_EXEMPT);
        }
    }

    fn ds_exempt_caps(self: &Self, fl: &mut Vector<u8>, caps: NodeList) {
        for c in 0..caps.len {
            let e = self.ast.list(caps)[c as usize];
            if self.ast.valid(e) {
                let k = self.ast.dense(e);
                fl.set(k, fl[k] | L_EXEMPT);
            }
            let ed = self.ast.resolution_def(e);
            if ed.node != NODE_NONE && ed.module == self.ast.module && self.ast.valid(ed.node) {
                let k = self.ast.dense(ed.node);
                fl.set(k, fl[k] | L_EXEMPT);
            }
        }
    }

    fn ds_block(self: &Self, block: NodeId, stores: &mut Vector<DeadStore>) {
        let stmts = self.ast.at_const(block).as_data.block.statements;
        // Post-parse desugared blocks hold statements with ids newer than the block itself; skip them.
        if stmts.len != 0 && self.ast.list(stmts)[0] > block {
            return;
        }
        for j in 1..stmts.len {
            let s1 = self.ast.list(stmts)[(j - 1) as usize];
            let s2 = self.ast.list(stmts)[j as usize];
            let a2 = self.ds_assign_of(s2);
            if a2 == NODE_NONE {
                continue;
            }
            let decl = self.ds_root_decl(self.ast.at_const(a2).as_data.binary.left);
            if decl == NODE_NONE {
                continue;
            }
            if self.ast.at_const(s1).kind != NodeKind::NODE_LET || s1 != decl || self.ast.at_const(s1).as_data.let_stmt.value == NODE_NONE {
                let a1 = self.ds_assign_of(s1);
                if a1 == NODE_NONE || self.ds_root_decl(self.ast.at_const(a1).as_data.binary.left) != decl {
                    continue;
                }
            }
            let bl = self.ast.at_const(a2).as_data.binary.left;
            let mut hi = self.ast.at_const(a2).as_data.binary.right;
            if hi > s2 {
                hi = s2;
            }
            let mut read = false;
            let mut k = bl + 1;
            while k <= hi {
                let d = self.ast.resolution_def(k);
                if d.node == decl && d.module == self.ast.module && k != decl {
                    read = true;
                    break;
                }
                k += 1;
            }
            if !read {
                stores.push(DeadStore { first: s1, decl: decl });
            }
        }
    }

    fn lint_dead_stores(self: &mut Self, fl: &Vector<u8>, stores: &Vector<DeadStore>) {
        for c in 0..stores.len() {
            let st = stores[c];
            if (fl[self.ast.dense(st.decl)] & L_EXEMPT) != 0 {
                continue;
            }
            let nsp = self.ds_decl_name(st.decl);
            if nsp.end <= nsp.start || self.source[nsp.start as usize] == b'_' || self.ast.bc_removed_name(
                self.source.slice(nsp.start as usize, nsp.end as usize),
            ) {
                continue;
            }
            self.errors.warn_span(
                dc::VALUE_ASSIGNED_OVERWRITTEN_BEFORE_READ,
                self.ast.at_const(st.first).span,
                format(
                    "value assigned to '{}' is overwritten before it is read",
                    diag::span_str(self.source, nsp.start, nsp.end),
                ),
            );
        }
    }

    // Sorts flows by `(label, start)` and tracks suffix-minimum span ends to match labeled loops in O((F + L) log F).
    fn lint_unused_labels(self: &mut Self, flows: &mut Vector<LabelFlow>, loops: &Vector<LabelFlow>) {
        let src = self.source;
        flows.sort_by(|a: &LabelFlow, b: &LabelFlow| label_flow_cmp(src, a.label, a.span.start, b));
        let mut least_end = Vector::<u32>::new();
        least_end.resize_default(flows.len());
        let mut i = flows.len();
        while i > 0 {
            i -= 1;
            let mut e = flows[i].span.end;
            if i + 1 < flows.len() && span_eq(src, flows[i].label, flows[i + 1].label) && least_end[i + 1] < e {
                e = least_end[i + 1];
            }
            least_end.set(i, e);
        }
        for li in 0..loops.len() {
            let lsp = loops[li].label;
            let body = loops[li].span;
            let mut lo: usize = 0;
            let mut hi = flows.len();
            while lo < hi {
                let mid = lo + (hi - lo) / 2;
                if label_flow_cmp(src, lsp, body.start, &flows[mid]) > 0 {
                    lo = mid + 1;
                } else {
                    hi = mid;
                }
            }
            let used = lo < flows.len() && span_eq(src, flows[lo].label, lsp) && least_end[lo] <= body.end;
            if !used {
                let lt = diag::span_str(self.source, lsp.start, lsp.end);
                self.errors.warn_span(dc::UNUSED_LABEL, lsp, format("unused label '{}'", lt));
            }
        }
    }
}
