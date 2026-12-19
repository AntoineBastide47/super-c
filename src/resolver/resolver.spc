// Name resolution over one module's Ast: binds every identifier/type reference to its declaring node and
// records it in the Ast's resolution table (same-module NodeId or cross-module DefId) for the typechecker
// and codegen to consume. Scopes are a flat symbol stack (not per-scope maps) with a hash index plus
// per-symbol chain links, so scope exit is a truncate + relink. Also collects closure captures onto the
// closure node and, in lint mode, runs the unused-binding / dead-store / unused-label passes.
import lexer::token as tok;
import ast::ast as *;
import module::loader as loader;
import utils::errors as diag;
import utils::diag_codes as dc;

/// Most type parameters one generic item may declare. Monomorphization stores an instance's type arguments
/// inline in fixed 8-wide arrays, so this must not exceed that width.
pub(package) const MAX_TYPE_PARAMS: u32 = 8;

/// Value vs type namespace. Stored on each Symbol so a scope-exit can recompute its index key.
pub(package) enum Namespace {
    NS_VALUE,
    NS_TYPE,
}

/// One live binding on the scope stack. 16 bytes (a power-of-2 stride for the hot linear scope scan): the
/// namespace rides in the top bit of `decl` (NodeIds are far below 2^31) so no separate `ns` byte is
/// needed. Mask `decl & 0x7FFFFFFF` for the real NodeId; `decl >> 31` recovers the Namespace.
pub(package) struct Symbol {
    pub(package) hash: u32,
    pub(package) decl: NodeId,
    pub(package) name: tok::Span,
}

/// An open closure being resolved: a value ref binding below `floor` is a CAPTURE (copied into its env by
/// codegen), collected here (deduped, discovery order) and committed to the node's `captures` at exit.
pub(package) struct ClosureScope {
    pub(package) floor: u32,
    pub(package) caps: Vector<NodeId>,
    pub(package) node: NodeId,
}

/// Single-module resolver. Mutates the module's Ast IN PLACE through a borrowed reference: the Ast
/// never leaves its `Package.modules` slot, so package-level lookups that land back on this module
/// read the live tree with no override indirection.
pub(package) struct Resolver<'a> {
    pub(package) ast: &'a mut Ast,
    pub(package) source: str<'a>,
    pub(package) symbols: Vector<Symbol>, // flat stack of live symbols across all open scopes
    pub(package) symbol_previous: Vector<u32>, // chain links parallel to symbols, encoded as index + 1
    pub(package) scope_starts: Vector<u32>, // stack of symbols.len at each scope entry
    pub(package) symbol_index: Map<u64, u32>, // (namespace, name hash) -> newest matching symbol index + 1
    pub(package) current_self: DefId, // decl 'Self' refers to inside the current interface/extension
    pub(package) cur_fn: NodeId, // the function whose body is being resolved (NODE_NONE: none)
    // The depth of ghost code around the name under resolution: a spec function or a lemma, a contract
    // clause, an `assert .. by` block, a `ghost` statement. Only ghost code names `int` and `nat`, and
    // reads or writes a ghost variable.
    ghost: u32,
    // The bindings of `ghost let` statements (their decl nodes).
    ghost_decls: Set<NodeId>,
    // The calls whose arguments are under resolution and whose callee only the type check names (a
    // method, a path): a lemma's arguments are ghost code (`Ast::ghost_refs`), innermost last.
    later_calls: Vector<NodeId>,
    // The type aliases of the open interface/extend blocks, innermost from `self_aliases_start`, for the
    // `Self::Assoc` projection.
    pub(package) self_aliases: Vector<NodeId>,
    pub(package) self_aliases_start: u32,
    pub(package) closures: Vector<ClosureScope>, // open closures, innermost last
    pub(package) cap_seen: Set<u64>, // closure depth << 32 | decl, for every capture an open closure recorded
    pub(package) package: *const loader::Package, // for resolving `import`ed module-qualified names (null = none)
    pub(package) mod_names: Vector<ModEntry>, // leading-segment module names (alias / single-segment path), import order
    pub(package) mod_index: Map<u32, u32>, // name hash -> newest `mod_names` index + 1 with that hash
    // The glob search order: each `import P as *;` module, then its transitive imports, in import order.
    // A module sits at its first position only: a later copy would repeat that probe's miss.
    pub(package) glob_mids: Vector<ModuleId>,
    pub(package) errors: diag::Errors,
    pub(package) lint: bool,
    pub(package) lint_decls: Vector<NodeId>, // lets/params declared during resolution (lint only): the unused
    // Pass walks only these, so @platform-dropped items (parsed but never resolved) can't false-positive.
    pub(package) bin_spine: Vector<NodeId>, // `resolve_expr`'s stack of left-nested binary nodes (shared by nested walks)
    pub(package) lt_owners: Vector<NodeId>, // open decls (and `for<..>` bounds) whose lifetime params are in scope
    pub(package) closure_param: bool, // resolving a closure parameter's type: the lifetimes it names are the call's
    pub(package) build_names: bool, // the module is the build-constant module: it may declare the reserved names
    pub(package) target_names: bool, // the module is std's `target`: it declares the build-constant enums
}

/// A symbol-stack lookup result: the declaring node and its 1-based stack position (0 = not found).
pub(package) struct SymLookup {
    pub(package) decl: NodeId,
    pub(package) idx: u32,
}
/// A module-qualified type split: module id (-1 = not qualified), the type-name node and its segment
/// index (0 when not qualified).
pub(package) struct ModQual {
    pub(package) mid: i32,
    pub(package) type_node: NodeId,
    pub(package) head: u32,
}
/// A leading-segment-as-module test result.
pub(package) struct ModName {
    pub(package) found: bool,
    pub(package) mid: ModuleId,
}
/// One import usable as a leading path segment (its `as` alias, or a single-segment path), resolved once
/// by scan_imports so per-reference probes never rescan the item list.
pub(package) struct ModEntry {
    pub(package) name: tok::Span,
    pub(package) mid: ModuleId,
    pub(package) previous: u32, // the entry before it with the same name hash, as index + 1 (0 = none)
    pub(package) weak: bool, // a glob import's implicit last segment: a type in scope of that name wins
}
/// A labeled `break`, `continue` or loop: its label and its own span.
pub(package) struct LabelFlow {
    pub(package) label: tok::Span,
    pub(package) span: tok::Span,
}
// Per-node lint facts (`Resolver::lint_module`), one byte per node: a resolution points at the decl, the
// resolver declared it, it is address-taken or closure-captured (exempt from the dead-store lint).
// The kind a path's qualifier reports when it names nothing (`x::y`: a type or a module).
const QUALIFIER: str<'static> = "type or module";

const L_USED: u8 = 1;
const L_SEEN: u8 = 2;
const L_EXEMPT: u8 = 4;
// A dead-store finding before the exemption test: the first of two adjacent stores to `decl`.
struct DeadStore {
    pub(package) first: NodeId,
    pub(package) decl: NodeId,
}

// Span-based helpers (no resolver state).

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

// Order a (label, start) key against a labeled flow: by label text, then by span start.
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
    /// A resolver over `ast` (mutated in place) with `package` (may be null) supplying imports.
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

    // The i-th element of `list`: refetched each call so a closure-capture commit that grows ast.children
    // never leaves a dangling base pointer mid-iteration.
    const fn child(self: &Self, list: NodeList, i: u32) NodeId {
        return self.ast.list(list)[i as usize];
    }

    const fn name_span(self: &Self, name_node: NodeId) tok::Span {
        return self.ast.at_const(name_node).as_data.name.text;
    }

    // scope stack ---------------------------------------------------------------------------------------.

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

    // Whether `decl` is a pattern name without subpatterns (a binding or a unit variant).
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
                    // A bare name in a pattern may be a unit variant (`(None, None)`), which only the
                    // scrutinee's type tells: the checker reports the name bound twice
                    // (`check_pattern_inner`), and uses resolve to the first.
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

    // Symbol-stack lookup. `idx` is the matched symbol's 1-based stack position (0 = not found), which
    // tell whether a reference inside a closure binds to a variable declared OUTSIDE it (a capture).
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

    // module-qualified resolution -----------------------------------------------------------------------.

    // Heap-join `count` name-span segments with "::". Caller frees.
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

    // The module id named by an import's path parts (its loaded "::"-joined path), or -1.
    fn import_target(self: &Self, parts: NodeList) i32 {
        if self.package == null {
            return -1;
        }
        let pkg = self.pkg();
        let ids = self.ast.list(parts);
        let buf = self.join_segs(ids, parts.len);
        return pkg.find_in(self.ast.module, &buf);
    }

    // Resolve every import ONCE, up front, which names denote modules as a single leading segment (the
    // `as` alias, or a single-segment path) and which module ids are glob-imported. name_is_module and
    // glob_lookup then probe these tables instead of rescanning the item list per reference.
    fn scan_imports(self: &mut Self) {
        if self.package == null {
            return;
        }
        let mut glob_seen = Vector::<bool>::new(); // by module id: in glob_mids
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
                    // Every module at most once: one allocation each.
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
                // The LAST segment is the default qualifier, for one segment or many: `import std::parallel
                // ::sync;` binds `sync::`, which is what an alias was otherwise needed for. An explicit
                // alias still wins, and a name already bound by an earlier import keeps it: two modules
                // whose last segment matches need an alias to tell apart, exactly as before.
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

    // True if `name` names an imported module usable as a single leading segment (via scan_imports' table).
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

    // If a type path is module-qualified (`std::string::String`, or `alias::Type`), return its module id
    // and the final segment node; otherwise mid = -1.
    fn module_qualified_type(self: &Self, parts: NodeList) ModQual {
        if self.package == null || parts.len < 2 {
            return ModQual { mid: -1, type_node: NODE_NONE, head: 0 };
        }
        let pkg = self.pkg();
        let ids = self.ast.list(parts);
        // `alias::Type`; this module's own binding wins over a package-wide path of the same one word.
        if parts.len == 2 {
            let nm = self.name_is_module(self.name_span(ids[0]));
            if nm.found {
                return ModQual { mid: nm.mid, type_node: ids[1], head: 1 };
            }
        }
        // A type in scope wins over a one-segment module path not imported under its name.
        let head_in_scope = parts.len <= 3 && self.type_in_scope(self.name_span(ids[0]));
        let buf = self.join_segs(ids, parts.len - 1); // module = every segment but the last
        let m = if parts.len == 2 && head_in_scope {
            -1
        } else {
            pkg.find_in(self.ast.module, &buf)
        };
        if m >= 0 {
            return ModQual { mid: m, type_node: ids[(parts.len - 1) as usize], head: parts.len - 1 };
        }
        // `module::Enum::Variant`: the type is the segment before the last.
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

    // Whether `name` names a type declared or imported in scope, or one a glob import brings.
    fn type_in_scope(self: &Self, name: tok::Span) bool {
        return self.sym_lookup(name, Namespace::NS_TYPE).decl != NODE_NONE || self.glob_lookup(name, true).node != NODE_NONE;
    }

    // Look up `name` among the modules this module glob-imports (via scan_imports' table): one symbol
    // probe, then one name-map probe per module. The first hit wins.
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

    // The directory this module glob-imports without an index whose files declare `name` twice, or -1.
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

    // A prelude hit, or a miss when this module does not see it (`pub(package)` std items).
    fn prelude_seen(self: &Self, hit: loader::LookupHit) loader::LookupHit {
        let pkg = self.pkg();
        if hit.node == NODE_NONE || pkg.vis_ok(self.ast.module, hit.mid, pkg.decl_vis(hit.mid, hit.node)) {
            return hit;
        }
        return loader::LookupHit { node: NODE_NONE, mid: 0 };
    }

    // `mid::name` as this module sees it (`Package::qual_lookup`).
    fn qual_hit(self: &Self, mid: ModuleId, name: tok::Span, want_type: bool, amb: &mut bool) loader::LookupHit {
        let pkg = self.pkg();
        pkg.ensure_index();
        let sym = pkg.idx().syms.find(self.source.slice(name.start as usize, name.end as usize));
        if sym == loader::SYM_NONE {
            return loader::LookupHit { node: NODE_NONE, mid: 0 };
        }
        return pkg.qual_lookup(self.ast.module, mid, sym, want_type, amb);
    }

    // Report `name`, which two files of directory module `mid` (or of one this module glob-imports) declare.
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

    // The note of a qualified miss: the item exists but this module does not see it, or it is missing.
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

    // Resolve a top-level decl `name` of module `mid` this module sees and record it (cross-module) on `ref`.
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

    // Resolve a path-member expression `id` as `<module>::<decl>` (module may be many segments). Returns
    // true if a module prefix matched (it has then handled or errored on the node).
    fn resolve_qualified_member(self: &mut Self, id: NodeId) bool {
        if self.package == null {
            return false;
        }
        let mut chain: [NodeId; 32] = [[0] = NODE_NONE]; // `::` member nodes, outermost..innermost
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
        let nn = cc + 1; // segment count: base + one per chain link
        let mut seg: [NodeId; 33] = [[0] = NODE_NONE];
        seg[0] = base;
        let mut i: u32 = 1;
        while i < nn {
            let link = chain[(nn - 1 - i) as usize];
            let mem = self.ast.at_const(link).as_data.member.member;
            seg[i as usize] = mem;
            i = i + 1;
        }
        // Join the LONGEST candidate module prefix once; every shorter prefix is a byte prefix of it, so
        // the probe loop shrinks the viewed length instead of re-joining (and re-allocating) per try. A
        // one-segment prefix is its own source span and needs no join.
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
        let mut m = nn - 1; // longest module prefix leaving >=1 trailing segment
        while m >= 1 && !done {
            // A ONE-segment prefix is this module's own import binding before it is a package path. The
            // other order lets any module anywhere hijack a local alias merely by importing a module whose
            // path is that one word: `import time;` (ffi) in one file made every `time::` elsewhere resolve
            // to it, including inside std, where the import plainly says std::time.
            let mut found: i32 = -1;
            let mut aliased = false;
            if m == 1 {
                let al = self.name_is_module(self.name_span(seg[0]));
                if al.found {
                    found = al.mid;
                    aliased = true;
                }
            }
            // A type in scope (declared, imported or glob-imported) wins over a module path not
            // imported under its name: `quat::identity()` with a glob-imported alias `quat`.
            if !aliased && (m != 1 || !self.type_in_scope(self.name_span(seg[0]))) {
                found = self.pkg().find_in(self.ast.module, full_prefix.slice(0, plen));
            }
            if found >= 0 {
                let mid = found as ModuleId;
                if nn - m == 1 {
                    // module::decl; a function (preferred) or type.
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
                    // module::Type::method; record the Type.
                    let chain1 = chain[1];
                    let tspan = self.name_span(seg[m as usize]);
                    self.resolve_module_decl(chain1, mid, tspan, true, "type");
                    handled = true;
                }
                // Deeper than module::Type::method is not supported here.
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

    // references ----------------------------------------------------------------------------------------.

    // Commit a scope-stack hit: record captures and the resolution. `idx` is the matched symbol's 1-based
    // stack position from sym_lookup.
    fn resolve_ref_hit(self: &mut Self, refn: NodeId, decl: NodeId, idx: u32, ns: Namespace) {
        // A value binding declared outside an enclosing closure is a CAPTURE. Record it on every nested
        // closure whose floor it sits below. Module-level items (functions/consts) never capture.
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

    // Whether resolved callee `c` names a lemma, also with type arguments (`l::<T>`).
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

    // A name that missed the scope stack: builtin types, then the prelude/glob fallback, else an error.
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
        // Unqualified fallback: this module's glob imports, then the std prelude (an imported name
        // shadows a prelude one, as a declaration does).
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
        // `_` as a type leaves it to inference: the type checker allows it in a local's annotation and
        // a call's type arguments only.
        if ns == Namespace::NS_TYPE && nt == "_" {
            return;
        }
        // A compiler intrinsic has no declaration, and a bare value name that a variant spells may be
        // the variant the expected type gives (`Some(x)`, `Circle(r)`): the type checker resolves both.
        if intrinsic_value_name(nt) || kind == "bare value" && self.variant_name(nt) {
            return;
        }
        if kind == QUALIFIER && self.package != null && self.prelude_module(nt) {
            // `iter::count`: the prelude's items are in scope by name; its modules are not.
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

    // Whether an enum of the package names a variant `name` (`PkgIndex::variant_names`).
    fn variant_name(self: &Self, name: str) bool {
        if self.package == null {
            return true;
        }
        let idx = self.pkg().idx();
        let s = idx.syms.find(name);
        return s != loader::SYM_NONE && idx.variant_names.contains(&s);
    }

    // Whether the std prelude holds a module named `name` (`std/<name>.spc`, loaded as `__std::<name>`).
    fn prelude_module(self: &Self, name: str) bool {
        let pkg = self.pkg();
        let mut path = String::from_str("__std::");
        path.push_str(name);
        let m = pkg.find(&path);
        return m >= 0 && pkg.modules[m as usize].prelude;
    }

    // Does this name resolve in `ns`, without committing to it or reporting if it does not? The one caller
    // is the generic-argument list, where `Foo<Bar>` is structurally ambiguous: `Bar` may name a type or a
    // const, so both readings have to be tried before either is blamed.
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

    // One generic argument, which the grammar cannot tell apart from a type. `parse_type_args` only takes a
    // bare integer literal as a const value; every other argument is parsed as a type, so `Array<i64, N>`
    // arrives here as a one-part type path whether `N` names a type or a const. Prefer the type reading, and
    // take the value reading only when the name is not a type but IS a value, which is what lets a named
    // const stand where a literal is otherwise required. A name that is neither falls through to
    // `resolve_type`, so the diagnostic still blames a missing type.
    fn resolve_generic_arg(self: &mut Self, a: NodeId) {
        // A braced argument (`Foo<{N * 2}>`, `Foo<{E::A}>`) is an expression, and its names (the
        // enclosing generic's own parameters, an enum variant's enum) resolve as in any expression.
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
            // `m::B`: a module's public constant reads like the unqualified name.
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
        // A seeded resolution (a desugar's synthesized callee or local use, re-applied by
        // init_resolutions) stands: its text is not a name.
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

    // types ---------------------------------------------------------------------------------------------.

    fn resolve_bounds(self: &mut Self, bounds: NodeList) {
        for i in 0..bounds.len {
            let cid = self.child(bounds, i);
            // A `for<'a>` bound binds its lifetimes over the bound itself.
            let lt_mark = self.lt_open(cid);
            self.resolve_type(cid);
            self.lt_owners.truncate(lt_mark as usize);
        }
    }

    /// Bring `owner`'s lifetime params into scope; returns the mark `lt_owners` truncates back to.
    fn lt_open(self: &mut Self, owner: NodeId) u32 {
        let mark = self.lt_owners.len() as u32;
        if self.ast.lifetimes_of(owner).len != 0 {
            self.lt_owners.push(owner);
        }
        return mark;
    }

    /// Report lifetime `lt` unless it is `'static`, `'_` or a lifetime param in scope.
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
                    // Every enclosing closure names it: its value holds that region.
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

    /// Declare `owner`'s lifetime params, and check their outlives bounds; returns the `lt_owners` mark.
    fn declare_lifetimes(self: &mut Self, owner: NodeId) u32 {
        let mark = self.lt_open(owner);
        let lts = self.ast.lifetimes_of(owner);
        for k in 0..lts.len {
            self.resolve_bounds(self.ast.ext(self.child(lts, k)).generic_param.bounds);
        }
        return mark;
    }

    fn declare_generics(self: &mut Self, generics: NodeList) {
        // Monomorphization carries an instance's type arguments in fixed-size arrays (`CgInst.args` /
        // `TyArgs8` in codegen), so the arity has a hard ceiling. Rejecting it here: the one place every
        // generic item declares its parameters: is what keeps those arrays from being written past.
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
            // A const-generic param is also a value, so it resolves in value position (e.g. `[T; N]`).
            if gp.is_const {
                self.declare(gp.name, gid, Namespace::NS_VALUE);
            }
            i = i + 1;
        }
        // Bounds and defaults after every parameter is in scope, so they may refer to each other.
        i = 0;
        while i < generics.len {
            let gid = self.child(generics, i);
            let gp = self.ast.ext_gparam(gid);
            self.resolve_bounds(gp.bounds);
            if gp.default_type != NODE_NONE {
                // A CONST parameter's default is a VALUE: a named constant spelled as a bare path, or
                // a braced expression, so it resolves in the value namespace, not the type one.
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
                for i in 0..tp.args.len {
                    self.resolve_generic_arg(self.child(tp.args, i));
                }
                let binds = self.ast.type_bindings(id);
                for i in 0..binds.len {
                    self.resolve_type(self.ast.at_const(self.child(binds, i)).as_data.type_alias.ty);
                }
                return;
            }
            if tp.parts.len > 0 {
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
                        // `Self::Assoc` projection: resolve to the associated type alias in scope. In a
                        // concrete extension this alias has a definition (`type Item = i32`), so the type
                        // resolves through it; in the interface it is the abstract associated type.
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
                            // A superinterface's associated type: the checker finds it through the
                            // interface's bounds (`Self` of the interface, as a bounded parameter).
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
            // A range's bounds are values; a variant's name resolves through the base type, in the checker.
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
            // A `for<'a>` function type binds its lifetimes over itself.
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

    // A struct-initializer / new target may be a bare identifier or a full type path.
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

    // A `Self` in an expression (`Self::f()`, `Self { .. }`) names the implementing type as a `Self`
    // type does.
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

    // items ---------------------------------------------------------------------------------------------.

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
                let ifs = self.ast.at_const(fid).as_data.if_stmt;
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
                // NODE_VARIANT.
                self.resolve_custom_attrs(mid);
                let vr = self.ast.at_const(mid).as_variant();
                self.declare(vr.name, mid, Namespace::NS_VALUE);
                // Explicit discriminant (NODE_NONE when absent).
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

    // Open `items`' type aliases as the innermost `Self::Assoc` frame; returns the enclosing frame's start.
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

    // The constant-expression arguments of `owner`'s attributes, in the caller's scope; with
    // `params`, the ones resolved among a function's parameters (`attr_in_params`), in its scope.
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
                    // Tuple struct: members ARE type nodes.
                    for i in 0..ag.members.len {
                        let mid = self.child(ag.members, i);
                        self.resolve_type(mid);
                    }
                } else {
                    self.resolve_members(ag.members);
                    // A ghost field's type is ghost code: it may name `int` and `nat`.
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
                // Self is in scope for the interface's OWN generics, not only its items: an operator
                // interface names it in a parameter default (`Mul<Rhs = Self>`).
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
                // `extend i32 { .. }`: a builtin target is not a name binding. Point it at the builtin's synthetic
                // core decl so this extend matches `i32` receivers like any extension.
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
                // `Self` here resolves to the extend target (alias-anchored) if it resolved, else the extend node.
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
                // Extern items resolve as top-level ones do: a struct's fields name types too.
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

    // statements ----------------------------------------------------------------------------------------.

    fn resolve_if(self: &mut Self, id: NodeId) {
        let ifd = self.ast.at_const(id).as_data.if_stmt;
        self.resolve_expr(ifd.condition);
        self.resolve_stmt(ifd.then_branch);
        // A value `if`'s `else if let` is the match the parser makes of it, an expression.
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

    // A function/closure BODY shares its parameters' scope (C semantics): a top-level `let` that
    // reuses a parameter name is a duplicate definition, not a shadow: the emitted C would be a
    // same-scope redefinition otherwise.
    // The contract clauses of `owner` (a function or a loop), in the current scope; an `ensures`
    // binder is in scope in its own clause only.
    fn resolve_contracts(self: &mut Self, owner: NodeId) {
        let (cs, ce) = self.ast.contracts_of(owner);
        self.ghost += 1;
        for i in cs..ce {
            let c = *self.ast.contracts.at(i as usize);
            // An `old` node's record: the node resolves where it stands.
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

    fn resolve_stmt(self: &mut Self, id: NodeId) {
        if id == NODE_NONE {
            return;
        }
        let kind = self.ast.at_const(id).kind;
        switch kind {
            NODE_BLOCK => {
                // `assert P by { .. }` or `calc { .. }`: a ghost block.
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
                // `ghost let`: ghost code, and its bindings are ghost variables.
                let (gs, ge) = self.ast.contracts_of(id);
                let g = (ge > gs) as u32;
                self.ghost += g;
                self.resolve_type(ld.ty);
                self.resolve_expr(ld.value);
                self.ghost -= g;
                let nmkind = self.ast.at_const(ld.name).kind;
                if nmkind == NodeKind::NODE_PATTERN_TUPLE {
                    // `let (a, b) = ..`: each element declares itself.
                    let children = self.ast.at_const(ld.name).as_data.pattern.children;
                    for i in 0..children.len {
                        let cid = self.child(children, i);
                        self.declare(cid, cid, Namespace::NS_VALUE);
                        // Back-point to the let so mutability is recoverable.
                        self.ast.set_resolution(cid, id);
                        if g != 0 {
                            self.ghost_decls.insert(cid);
                        }
                    }
                } else {
                    // Bound only after its initializer.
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
                // Template and clobbers are literals; only the operand expressions name bindings.
                let d = self.ast.ext(id).asm_stmt;
                self.resolve_expr(d.template);
                self.resolve_asm_operands(d.outputs);
                self.resolve_asm_operands(d.inputs);
                for i in 0..d.clobbers.len {
                    self.resolve_expr(self.child(d.clobbers, i));
                }
            },
            NODE_LAUNCH => {
                // Sugar marker wrapping a call: resolve the call's operand(s). The placeholder callee is
                // seeded by the HIR lowering, so it is deliberately not resolved here.
                let inner = self.ast.at_const(id).as_data.single.value;
                let args = self.ast.at_const(inner).as_data.call.args;
                for i in 0..args.len {
                    self.resolve_expr(self.child(args, i));
                }
            },
            NODE_SELECT => {
                // Sugar marker. Each arm's operation is already taken apart (a channel, a duration, or
                // nothing), so there is nothing here but ordinary expressions: plus the value-less `let`
                // the parser built for a binding arm, declared in a scope of its own so the body can use
                // the name and the next arm cannot.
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
                // Evaluated before the binding is in scope.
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
                // Sugar marker; `body` is the closure the parser built over the binding, so resolving
                // it AS a closure is what fills its captures: desugar (which runs after this pass)
                // could not. The binding is the closure's parameter, not a loop binding.
                let fr = self.ast.ext_for(id);
                self.resolve_expr(fr.iterable);
                self.resolve_expr(fr.body);
            },
            NODE_EXPRESSION_STATEMENT => {
                let v = self.ast.at_const(id).as_data.single.value;
                // `ghost x = e;`: ghost code.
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
            _ => {}, // NODE_CONTINUE and leaves: nothing to resolve
        }
    }

    // expressions ---------------------------------------------------------------------------------------.

    fn resolve_expr(self: &mut Self, id: NodeId) {
        if id == NODE_NONE {
            return;
        }
        let kind = self.ast.at_const(id).kind;
        switch kind {
            NODE_IDENTIFIER => {
                // Also covers 'self'.
                self.resolve_ref(id, id, Namespace::NS_VALUE, "bare value");
            },
            NODE_UNARY => {
                let op = self.ast.at_const(id).as_data.unary.operand;
                self.resolve_expr(op);
            },
            NODE_INTERP => {
                // Interpolating matchertext literal: hole expressions resolve like any expression;
                // the interleaved segment literals resolve to nothing.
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
                // The range is evaluated before the binding is in scope; the binding is its own decl.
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
                // A left-associative chain (`x + x + ... + x`) nests on its left operand: descend that
                // spine with a loop, then resolve the right operands innermost first (source order),
                // so the stack depth does not grow with the chain.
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
                // `Pair(1, 2)`: a callee identifier that is not a value may name a TYPE (tuple-struct
                // construction). One lookup per namespace; the hit commits directly (no re-lookup).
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
                    // A method or a path the type check names may be a lemma: its receiver and arguments
                    // are then ghost code.
                    let ck = self.ast.at_const(cd.callee).kind;
                    later = self.ghost == 0 && (ck == NodeKind::NODE_MEMBER || ck == NodeKind::NODE_GENERIC_SPECIALIZATION && self.ast.at_const(
                        self.ast.at_const(cd.callee).as_data.specialization.expression,
                    ).kind == NodeKind::NODE_MEMBER);
                    if later {
                        self.later_calls.push(id);
                    }
                    self.resolve_expr(cd.callee);
                }
                // A lemma's arguments are ghost code.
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
                        // A prelude or glob-imported generic function: `iota::<i32, 4>()`. `dangling`
                        // stays unresolved: the compiler intrinsic its std declaration documents.
                        self.resolve_ref(sp.expression, sp.expression, Namespace::NS_VALUE, "value");
                    } else {
                        self.resolve_ref(sp.expression, sp.expression, Namespace::NS_TYPE, "type");
                    }
                } else {
                    self.resolve_expr(sp.expression);
                }
                // A lemma's type arguments are ghost code (`l::<int>(x)`).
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
                // `loop { .. }` as an expression.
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
                        // designated `[index] = value`.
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
            _ => {}, // NODE_LITERAL and other leaves: nothing to resolve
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
        // A full module-PATH qualifier is resolved against the loaded modules.
        if mb.path && self.resolve_qualified_member(id) {
            return;
        }
        let obj_kind = self.ast.at_const(mb.object).kind;
        if mb.path && obj_kind == NodeKind::NODE_IDENTIFIER && span_is(self.source, self.name_span(mb.object), "Self") {
            self.resolve_self_name(mb.object);
        } else if mb.path && obj_kind == NodeKind::NODE_IDENTIFIER {
            // resolve_qualified_member already tried the identifier as an imported module name.
            self.resolve_ref(mb.object, mb.object, Namespace::NS_TYPE, QUALIFIER);
        } else {
            // Member name needs a type; deferred to the type checker.
            self.resolve_expr(mb.object);
        }
        for i in 0..mb.targs.len {
            self.resolve_generic_arg(self.child(mb.targs, i));
        }
    }

    fn resolve_sizeof(self: &mut Self, id: NodeId) {
        // `sizeof(T)`/`sizeof(x)`: a LONE identifier prefers the type namespace, then a value binding.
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
                    // A scope-stack type: commit it directly (no re-lookup).
                    self.resolve_ref_hit(v, look.decl, look.idx, Namespace::NS_TYPE);
                    return;
                }
                if self.package != null {
                    // A prelude/glob type: commit the hit found while probing.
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

    // Flat constraint/expression pairs: only the expressions resolve.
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
        // The DECLARED return type needs resolving too. Unresolved, it lowers to no type at all for
        // anything that is not a builtin, and a builtin needs no resolution, which is exactly why this
        // went unnoticed: `fn() u8` worked and `fn() SomeStruct` silently had no return type, so every
        // signature check against it (a `F: fn() T` bound, say) compared against nothing.
        for i in 0..cl.returns.len {
            self.resolve_type(self.ast.slot_type_node(self.child(cl.returns, i)));
        }
        if cl.expr_body {
            self.resolve_expr(cl.body);
        } else {
            self.resolve_block_stmts(cl.body);
        }
        // Commit the collected captures onto the closure node (discovery order, deduped).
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
        // Frees the popped ClosureScope's caps (Vector::truncate drops removed elems).
        self.closures.truncate(top);
        self.scope_exit();
    }

    // patterns ------------------------------------------------------------------------------------------.

    fn resolve_pattern(self: &mut Self, id: NodeId) {
        if id == NODE_NONE {
            return;
        }
        let kind = self.ast.at_const(id).kind;
        switch kind {
            NODE_IDENTIFIER => {
                // Shorthand struct-pattern field binding.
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
                // Alternatives bind the same names; declare the first's, and resolve every
                // alternative's constants.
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
            _ => {}, // NODE_PATTERN_WILDCARD: nothing to bind
        }
    }

    // Resolve the constants in pattern `id` (a named or qualified constant resolves as in an
    // expression) and declare nothing.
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

    // driver --------------------------------------------------------------------------------------------.

    // Top-level items are visible regardless of order, so declare them all before resolving bodies.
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
                    // Extern items name functions, consts and types as top-level ones do; only their
                    // definitions come from C.
                    self.collect_items(self.ast.at_const(id).as_data.extern_block.items);
                },
                _ => {}, // NODE_EXTEND has no module-scope name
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

    /// Resolve the whole module: imports scanned once, top-level names pre-declared (visible regardless of
    /// order), then every item; lint passes run when `lint`. Diagnostics finalize against the module's file.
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
                // Item-schedule measurement: the resolve cost of this item.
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

    // An item visible beyond its file names in its signature, field types, alias target and bounds no type
    // less visible than itself (`Package::vis_covers`). A method is at most as visible as its type; a
    // conformance's members have no visibility of their own.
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

    // Report every type `t` names that an item of visibility `v` of this module may not name.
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
                    // An associated type has its interface's or its conformance's visibility.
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

    /// True once any resolution error is recorded.
    pub(package) const fn has_errors(self: &Self) bool {
        return self.errors.has_errors();
    }
    /// Print the accumulated diagnostics to stderr.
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
        // Code the platform filter removed may hold the only use.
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
    // The three lints over one node walk: unused bindings, reported during the walk, then dead stores
    // and unused labels over what the walk collects. A decl is used when a node's resolution points at
    // it. Only lets and parameters of functions with written bodies are checked; `self` and
    // `_`-prefixed names opt out.
    fn lint_module(self: &mut Self) {
        let n = self.ast.nnodes();
        let me = self.ast.module;
        let mut fl = Vector::<u8>::new();
        fl.resize_default(n);
        // L_USED first, as plain stores: no other bit is set yet. Each arena's resolution table is one
        // flat array: init_resolutions unfroze it.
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
        // Params of interface methods (signatures, default bodies) and of `extend X as Iface`
        // conformance impls are contract-fixed: exempt them all.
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
        // Only decls the resolver declared: @platform-dropped items stay in the node pool but
        // are never resolved, and must not be reported as blanket-unused.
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
                // Not for a naked function: its assembly reads the parameters where the calling convention puts them.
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

    // Scope is deliberately tight (zero false positives): the two stores must be ADJACENT statements
    // of one block, both plain `=` to the same bare local, the second RHS must not read it, and
    // bindings that are address-taken or closure-captured anywhere are exempt (aliased reads).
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

    // `sid` peeled to a plain `place = value` assignment (through statement-position move/unsafe).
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

    // The borrowed place `operand`'s root binding can be read through the alias from anywhere.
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

    // Collect `block`'s adjacent store pairs that the dead-store lint reports unless the binding is exempt.
    fn ds_block(self: &Self, block: NodeId, stores: &mut Vector<DeadStore>) {
        let stmts = self.ast.at_const(block).as_data.block.statements;
        // A block a desugar built after parsing lists statements younger than itself: generated
        // code, not the user's stores.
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
            // first store: `let <decl> = v;` or `<decl> = v;`.
            if self.ast.at_const(s1).kind != NodeKind::NODE_LET || s1 != decl || self.ast.at_const(s1).as_data.let_stmt.value == NODE_NONE {
                let a1 = self.ds_assign_of(s1);
                if a1 == NODE_NONE || self.ds_root_decl(self.ast.at_const(a1).as_data.binary.left) != decl {
                    continue;
                }
            }
            // the second RHS must not read the binding (`x = f(x)` is a read). Nodes are in
            // post-order, so the RHS subtree is the run after the place and up to the RHS root,
            // bounded by the statement (a desugar may have re-rooted the RHS past it).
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

    // `fl`: the per-node lint facts, L_EXEMPT complete.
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

    // `flows`: the labeled `break`s and `continue`s; `loops`: the labeled loops, in node order. The flows
    // are sorted by (label, start), with the least span end from each entry to the end of its label's
    // run: a loop's label is used iff the first entry at or past (label, loop start) carries it and that
    // least end lies within the loop. O((F + L) log F).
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
