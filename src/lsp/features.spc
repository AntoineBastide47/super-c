// Package-scoped positional LSP queries: hover, go-to-definition, references, rename, completion,
// document/workspace symbols, call hierarchy, and inlay hints.
// Reads semantic tables (`types`, `resolutions`) left on module ASTs without mutating the package;
// callers map module indices to URIs and byte offsets to LSP ranges.
import lexer::token as tok;
import lexer::lexer as lex;
import lexer::token_type as ltt;
import ast::ast as *;
import module::loader as loader;
import target::table as tgt;
import typechecker::render as rnd;
import typechecker::typechecker as tc;
import std::mem::ptr;
import ir::layout as lay;
import ast::parser as par;
import lsp::text as ltext;
import doc::extract as docex;
import std::platform::fs as pfs;

/// Resolved byte span `[start, end)` inside `module` returned by go-to-definition and reference queries.
pub(package) struct Loc {
    pub(package) module: u32,
    pub(package) start: u32,
    pub(package) end: u32,
}

const fn mod_ast(p: &loader::Package, m: usize) &Ast {
    return p.modules.at(m).ast.get_ref();
}

/// Strip implicit default `Global` allocator arguments (`T<Global>` -> `T`, `T<A, Global>` -> `T<A>`)
/// from rendered LSP type strings while preserving custom allocators such as `Stack` or `Arena`.
fn elide_default_global(s: str) String {
    let mut cur = String::from_str(s);
    for _pass in 0..16 {
        let cs = cur.as_str();
        let mut next = String::with_capacity(cs.len());
        let mut i: usize = 0;
        let mut changed = false;
        while i < cs.len() {
            if i + 8 <= cs.len() && cs.slice(i, i + 8) == "<Global>" && i > 0 && ltext::ident_byte(cs[i - 1]) {
                i += 8;
                changed = true;
                continue;
            }
            if i + 9 <= cs.len() && cs.slice(i, i + 9) == ", Global>" {
                next.push_byte(b'>');
                i += 9;
                changed = true;
                continue;
            }
            next.push_byte(cs[i]);
            i += 1;
        }
        cur = next;
        if !changed {
            break;
        }
    }
    return cur;
}

fn lsp_render_type(p: &loader::Package, a: &Ast, src: str, t: TypeId, out: &mut String) {
    let mut raw = String::new();
    rnd::render_type_str(p, a, src, t, &mut raw);
    let clean = elide_default_global(&raw);
    out.push_string(&clean);
}

fn outer_type_name(rendered: str) str {
    let mut s = rendered.trim();
    while s.starts_with("&") {
        s = s.slice(1, s.len()).trim();
        if s.starts_with("mut ") {
            s = s.slice(4, s.len()).trim();
        }
    }
    let mut end: usize = 0;
    while end < s.len() && ltext::ident_byte(s[end]) {
        end += 1;
    }
    return s.slice(0, end);
}

fn expr_type_ctor_name<'a>(p: &'a loader::Package, mi: usize, a: &Ast, id: NodeId) (str<'a>, bool) {
    if id == NODE_NONE || !a.valid(id) {
        return ("", false);
    }
    let nd = a.at_const(id);
    if nd.kind == NodeKind::NODE_GENERIC_SPECIALIZATION {
        let base = nd.as_data.specialization.expression;
        let (nm, _) = expr_type_ctor_name(p, mi, a, base);
        return (nm, nd.as_data.specialization.types.len != 0);
    }
    if nd.kind == NodeKind::NODE_IDENTIFIER {
        return (name_str(p, mi, id), false);
    }
    if nd.kind == NodeKind::NODE_MEMBER && unsafe nd.as_data.member.path {
        let mem = nd.as_data.member.member;
        if mem != NODE_NONE && a.valid(mem) && a.at_const(mem).kind == NodeKind::NODE_IDENTIFIER {
            return (name_str(p, mi, mem), nd.as_data.member.targs.len != 0);
        }
    }
    return ("", false);
}

/// Return true when `let`'s initializer already explicitly names the inferred type `rendered`
/// (casts, struct literals, or `Type::<...>::ctor(...)` calls matching the outer type).
fn init_names_type(p: &loader::Package, mi: usize, a: &Ast, val: NodeId, rendered: str) bool {
    if val == NODE_NONE || !a.valid(val) {
        return false;
    }
    let nd = a.at_const(val);
    if nd.kind == NodeKind::NODE_CAST || nd.kind == NodeKind::NODE_STRUCT_INITIALIZER {
        return true;
    }
    let outer = outer_type_name(rendered);
    if outer.len() == 0 {
        return false;
    }
    let has_gen = rendered.contains("<");
    if nd.kind == NodeKind::NODE_CALL {
        let mut cal = nd.as_data.call.callee;
        if cal != NODE_NONE && a.valid(cal) && a.at_const(cal).kind == NodeKind::NODE_GENERIC_SPECIALIZATION {
            cal = a.at_const(cal).as_data.specialization.expression;
        }
        if cal != NODE_NONE && a.valid(cal) && a.at_const(cal).kind == NodeKind::NODE_MEMBER && unsafe a.at_const(cal).as_data.member.path {
            let obj = a.at_const(cal).as_data.member.object;
            let (ctor_nm, explicit_gen) = expr_type_ctor_name(p, mi, a, obj);
            if ctor_nm == outer && (!has_gen || explicit_gen) {
                return true;
            }
        }
    } else if nd.kind == NodeKind::NODE_MEMBER && unsafe nd.as_data.member.path {
        let obj = nd.as_data.member.object;
        let (ctor_nm, explicit_gen) = expr_type_ctor_name(p, mi, a, obj);
        if ctor_nm == outer && (!has_gen || explicit_gen) {
            return true;
        }
    }
    return false;
}

pub(package) fn node_at(a: &Ast, off: u32) NodeId {
    let mut best: NodeId = NODE_NONE;
    let mut blen: u32 = 0xFFFFFFFF;
    let n = a.nnodes();
    for i0 in 1..n {
        let i = a.nth_id(i0);
        let sp = a.at_const(i).span;
        if sp.start <= off && off < sp.end && sp.end - sp.start <= blen {
            best = i;
            blen = sp.end - sp.start;
        }
    }
    return best;
}

fn node_at_or_before(a: &Ast, off: u32) NodeId {
    let id = node_at(a, off);
    if id == NODE_NONE && off > 0 {
        return node_at(a, off - 1);
    }
    return id;
}

pub(package) const fn decl_name(a: &Ast, id: NodeId) NodeId {
    let n = a.at_const(id);
    if n.kind == NodeKind::NODE_FUNCTION {
        return a.ext_name(id);
    }
    if n.kind == NodeKind::NODE_STRUCT || n.kind == NodeKind::NODE_ENUM {
        return a.ext_name(id);
    }
    if n.kind == NodeKind::NODE_PARAMETER {
        return n.as_data.parameter.name;
    }
    if n.kind == NodeKind::NODE_FIELD {
        return n.as_data.field.name;
    }
    if n.kind == NodeKind::NODE_VARIANT {
        return n.as_data.variant.name;
    }
    if n.kind == NodeKind::NODE_INTERFACE {
        return a.ext_name(id);
    }
    if n.kind == NodeKind::NODE_TYPE_ALIAS {
        return n.as_data.type_alias.name;
    }
    if n.kind == NodeKind::NODE_CONST {
        return n.as_data.const_def.name;
    }
    if n.kind == NodeKind::NODE_GENERIC_PARAM {
        return a.ext_name(id);
    }
    if n.kind == NodeKind::NODE_LET {
        return n.as_data.let_stmt.name;
    }
    if n.kind == NodeKind::NODE_PATTERN_NAME || n.kind == NodeKind::NODE_IDENTIFIER {
        return id;
    }
    return NODE_NONE;
}

fn binding_name(a: &Ast, i: NodeId) NodeId {
    let n = a.at_const(i);
    if n.kind != NodeKind::NODE_PATTERN_NAME || a.resolution_def(i).node != NODE_NONE {
        return NODE_NONE;
    }
    return n.as_data.pattern.name;
}

fn is_sugar_shim(p: &loader::Package, d: DefId, src: str, sp: tok::Span) bool {
    let da = mod_ast(p, d.module as usize);
    if is_synthetic_let(da, d.node) {
        return true;
    }
    if !p.modules.at(d.module as usize).prelude || da.at_const(d.node).kind != NodeKind::NODE_FUNCTION {
        return false;
    }
    let nm = decl_name(da, d.node);
    if nm == NODE_NONE {
        return false;
    }
    let nsp = da.at_const(nm).span;
    let dsrc = p.source_of(d.module as usize);
    if nsp.end as usize > dsrc.len() || nsp.start >= nsp.end {
        return false;
    }
    if !dsrc.slice(nsp.start as usize, nsp.end as usize).starts_with("sugar_") {
        return false;
    }
    if sp.end as usize <= src.len() && sp.start < sp.end && src.slice(sp.start as usize, sp.end as usize).starts_with(
        "sugar_",
    ) {
        return false;
    }
    return true;
}

fn resolved_at(p: &loader::Package, a: &Ast, src: str, off: u32) DefId {
    let mut best = DefId { module: 0, node: NODE_NONE };
    let mut blen: u32 = 0xFFFFFFFF;
    let nn = a.nnodes();
    for i0 in 1..nn {
        let i = a.nth_id(i0);
        let sp = a.at_const(i).span;
        if sp.start <= off && off < sp.end && sp.end - sp.start <= blen {
            let d = a.resolution_def(i);
            if d.node != NODE_NONE && d.module as usize < p.modules.len() && !is_sugar_shim(p, d, src, sp) {
                best = d;
                blen = sp.end - sp.start;
            }
        }
    }
    return best;
}

pub(package) fn def_at(p: &loader::Package, mi: usize, off: u32) DefId {
    let a = mod_ast(p, mi);
    let src = p.source_of(mi);
    let mut d = resolved_at(p, a, src, off);
    if d.node == NODE_NONE && off > 0 {
        d = resolved_at(p, a, src, off - 1);
    }
    if d.node != NODE_NONE {
        return d;
    }
    let id = node_at_or_before(a, off);
    let nm = if id == NODE_NONE {
        NODE_NONE
    } else {
        decl_name(a, id)
    };
    if nm != NODE_NONE && nm != id && a.at_const(nm).span.start == a.at_const(id).span.start && a.at_const(nm).span.end == a.at_const(
        id,
    ).span.end {
        return DefId { module: mi as ModuleId, node: id };
    }
    if id != NODE_NONE {
        let n = a.nnodes();
        for i0 in 1..n {
            let i = a.nth_id(i0);
            let bn = binding_name(a, i);
            if decl_name(a, i) == id && i != id || bn != NODE_NONE && (bn == id || i == id) {
                return DefId { module: mi as ModuleId, node: i };
            }
        }
    }
    return DefId { module: 0, node: NODE_NONE };
}

pub(package) fn target_at(p: &loader::Package, mi: usize, off: u32) DefId {
    let a = mod_ast(p, mi);
    let id = node_at(a, off);
    if id != NODE_NONE {
        switch a.op_method.get(&id) {
            Some(v) => {
                return DefId { module: (*v >> 32) as ModuleId, node: (*v & 0xFFFFFFFFu64) as NodeId };
            },
            None => {},
        }
    }
    return def_at(p, mi, off);
}

/// Extract a concise hover/signature header string for declaration `d` directly from its module source.
/// Strips function bodies at `{`, trims aggregate/interface headers after generic lists, keeps `let`
/// name/type spans, and truncates safely at a UTF-8 boundary past 300 bytes.
pub(package) fn decl_signature(p: &loader::Package, d: DefId) String {
    let da = mod_ast(p, d.module as usize);
    let src = p.source_of(d.module as usize);
    let n = da.at_const(d.node);
    let s = n.span.start;
    let mut e = n.span.end;
    if n.kind == NodeKind::NODE_FUNCTION && da.ext(d.node).function.body != NODE_NONE {
        let mut k = s as usize;
        while k < e as usize && src[k] != b'{' {
            k += 1;
        }
        e = k as u32;
    } else if n.kind == NodeKind::NODE_STRUCT || n.kind == NodeKind::NODE_ENUM || n.kind == NodeKind::NODE_INTERFACE {
        let gs = decl_generics(da, d.node);
        if gs.len == 0 {
            e = da.at_const(decl_name(da, d.node)).span.end;
        } else {
            let mut k = da.at_const(da.list(gs)[(gs.len - 1) as usize]).span.end as usize;
            while k < e as usize && src[k] != b'>' {
                k += 1;
            }
            e = (k + 1) as u32;
        }
    } else if n.kind == NodeKind::NODE_LET {
        e = da.at_const(n.as_data.let_stmt.name).span.end;
        if n.as_data.let_stmt.ty != NODE_NONE {
            e = da.at_const(n.as_data.let_stmt.ty).span.end;
        }
    }
    if e as usize > src.len() {
        e = src.len() as u32;
    }
    if e > s + 300 {
        e = s + 300;
        while e > s && (src[e as usize] & 0xC0) == 0x80 {
            e -= 1;
        }
    }
    if s >= e {
        return String::new();
    }
    return String::from_str(src.slice(s as usize, e as usize).trim());
}

const fn is_eol(b: u8) bool {
    return b == b'\n' || b == b'\r';
}

const fn next_line_start(src: str, le: usize) usize {
    if le + 1 < src.len() && src[le] == b'\r' && src[le + 1] == b'\n' {
        return le + 2;
    }
    return le + 1;
}

pub(package) fn decl_doc(p: &loader::Package, d: DefId) String {
    let da = mod_ast(p, d.module as usize);
    let src = p.source_of(d.module as usize);
    let sp = da.at_const(d.node).span;
    let mut doc = docex::extract_decl_doc(src, sp.start, sp.end, false);
    return replace(&mut doc.raw, String::new());
}

// Built-in attribute hover entry mapping `@name` to its syntax signature and short description.
struct AttrDoc {
    pub(package) name: str<'static>,
    pub(package) sig: str<'static>,
    pub(package) doc: str<'static>,
}

const SPEC_WORD_DOCS: [AttrDoc; 14] = [
    AttrDoc {
        name: "requires",
        sig: "requires E",
        doc: "A precondition: each caller proves `E` at the call, and the body assumes it.",
    },
    AttrDoc {
        name: "ensures",
        sig: "ensures E\nensures |r| E",
        doc: "A postcondition: the body proves `E` at each normal return, and each caller assumes it. `r` names the result.",
    },
    AttrDoc {
        name: "decreases",
        sig: "decreases E",
        doc: "A measure: `E` is at least 0 and decreases at each recursive call or loop iteration, so the function or the loop ends.",
    },
    AttrDoc {
        name: "invariant",
        sig: "invariant E",
        doc: "On a loop: `E` holds before the loop and after each iteration. On a struct or a static: every value holds `E`.",
    },
    AttrDoc {
        name: "panics",
        sig: "panics if E",
        doc: "The function can panic only where `E` holds at its entry; its other clauses state its normal returns. A caller with contracts proves `!E`.",
    },
    AttrDoc {
        name: "spec",
        sig: "spec fn f(..) T",
        doc: "A specification function: only ghost code calls it, and no build emits it.",
    },
    AttrDoc {
        name: "lemma",
        sig: "lemma l(..) requires P ensures Q { .. }",
        doc: "A proof: its body proves `Q` from `P`, and a call gives `Q` where `P` holds. No build emits it.",
    },
    AttrDoc {
        name: "forall",
        sig: "forall i in a..b { E }",
        doc: "True when `E` holds for every `i` of the range. Only ghost code uses it.",
    },
    AttrDoc {
        name: "exists",
        sig: "exists i in a..b { E }",
        doc: "True when `E` holds for some `i` of the range. Only ghost code uses it.",
    },
    AttrDoc {
        name: "old",
        sig: "old(e)",
        doc: "The value of `e` at the function's entry. Only contracts and ghost code use it.",
    },
    AttrDoc {
        name: "assert",
        sig: "assert P by { .. };",
        doc: "The block proves `P`, and the code after it assumes `P`. Ghost code: no build runs it.",
    },
    AttrDoc {
        name: "by",
        sig: "assert P by { .. };",
        doc: "The block proves `P`, and the code after it assumes `P`. Ghost code: no build runs it.",
    },
    AttrDoc {
        name: "ghost",
        sig: "ghost let x = e;\nghost x = e;",
        doc: "Ghost state: only the proofs read it, and no build runs the statement.",
    },
    AttrDoc {
        name: "is",
        sig: "T is P",
        doc: "A pattern type: the values of `T` that match `P`. The build proves each conversion into it.",
    },
];

const KEYWORD_DOCS: [AttrDoc; 50] = [
    AttrDoc {
        name: "as",
        sig: "expr as T\nimport m as a;\nextend T as I { .. }",
        doc: "Casts a value to `T`, aliases an import, or implements interface `I` for `T`.",
    },
    AttrDoc { name: "asm", sig: "unsafe asm(\"template\", ..)", doc: "Inline or module-level assembly." },
    AttrDoc { name: "alignof", sig: "alignof(T) usize", doc: "Compile-time byte alignment of type `T`." },
    AttrDoc {
        name: "break",
        sig: "break;\nbreak 'label;\nbreak value;",
        doc: "Exits the enclosing (or labeled) loop, optionally yielding a value from a `loop` expression.",
    },
    AttrDoc {
        name: "case",
        sig: "select { case v = ch.recv() => .. }",
        doc: "Introduces an arm inside a `select` block (pattern matching uses `switch`).",
    },
    AttrDoc {
        name: "const",
        sig: "const X: T = v;\nconst fn f(..) R\n*const T",
        doc: "Declares a compile-time constant, a compile-time evaluable function, or a read-only raw pointer.",
    },
    AttrDoc {
        name: "continue",
        sig: "continue;\ncontinue 'label;",
        doc: "Skips to the next iteration of the enclosing (or labeled) loop.",
    },
    AttrDoc {
        name: "defer",
        sig: "defer stmt;\ndefer { .. }",
        doc: "Runs the statement or block when leaving the enclosing scope, in reverse order of declaration.",
    },
    AttrDoc {
        name: "do",
        sig: "do { .. } while cond;",
        doc: "Post-condition loop: executes the body once before checking `cond`.",
    },
    AttrDoc {
        name: "dyn",
        sig: "&dyn I\n&mut dyn I\nBox<dyn I>",
        doc: "Dynamic-dispatch object type for interface `I`.",
    },
    AttrDoc {
        name: "else",
        sig: "if cond { .. } else { .. }",
        doc: "Fallback branch taken when the preceding `if` condition is false.",
    },
    AttrDoc {
        name: "enum",
        sig: "enum Name { A, B(T), .. }",
        doc: "Declares a tagged sum type or C-style discriminant enum.",
    },
    AttrDoc {
        name: "extend",
        sig: "extend T { .. }\nextend T as I { .. }",
        doc: "Defines inherent methods on `T` or implements interface `I` for `T`.",
    },
    AttrDoc {
        name: "extern",
        sig: "extern \"C\" \"header.h\" { .. }",
        doc: "Declares foreign C functions, types, and globals imported from a header or library.",
    },
    AttrDoc { name: "false", sig: "false: bool", doc: "Boolean false literal." },
    AttrDoc {
        name: "fn",
        sig: "fn name(x: T) R { .. }",
        doc: "Declares a function, method, or function-type signature.",
    },
    AttrDoc { name: "for", sig: "for x in iter { .. }", doc: "Iterates over a range, slice, array, or `Iterator`." },
    AttrDoc {
        name: "if",
        sig: "if cond { .. } else { .. }\nif let Pat = expr { .. }",
        doc: "Conditional branch, usable as a statement or a value expression.",
    },
    AttrDoc {
        name: "import",
        sig: "import a::b;\nimport a::b as c;\nimport a as *;",
        doc: "Imports a module or its items into scope.",
    },
    AttrDoc {
        name: "in",
        sig: "for x in iter { .. }\nforall i in a..b { E }",
        doc: "Separates a loop or quantifier binding from its iterable or range.",
    },
    AttrDoc {
        name: "inline for",
        sig: "inline for f in .. { .. }",
        doc: "Compile-time unrolled loop: checks the body once and emits one specialized copy per element (used with reflection binders `Reflect::fields`, `Reflect::variants`, `Reflect::payloads` and constant ranges).",
    },
    AttrDoc {
        name: "interface",
        sig: "interface Name { .. }",
        doc: "Declares an interface of methods (and optional default bodies) implemented via `extend T as Name`.",
    },
    AttrDoc {
        name: "launch",
        sig: "launch || { .. };",
        doc: "Spawns a lightweight coroutine on the M:N work-stealing scheduler.",
    },
    AttrDoc {
        name: "let",
        sig: "let x = e;\nlet mut x: T = e;",
        doc: "Declares a local binding (immutable by default; add `mut` to mutate).",
    },
    AttrDoc {
        name: "loop",
        sig: "loop { .. }",
        doc: "Unconditional loop; exits via `break` (which may yield a value) or `return`.",
    },
    AttrDoc {
        name: "move",
        sig: "move x\nmove || { .. }",
        doc: "Explicitly transfers ownership of a value or forces a closure to capture by move.",
    },
    AttrDoc {
        name: "mut",
        sig: "let mut x\n&mut T\n[]mut T\n*mut T",
        doc: "Marks a binding, reference, slice, raw pointer, or static global as mutable.",
    },
    AttrDoc { name: "null", sig: "null", doc: "Null raw pointer literal (`*const T` / `*mut T`)." },
    AttrDoc {
        name: "parallel for",
        sig: "parallel for i in a..b { .. }",
        doc: "Executes loop iterations in parallel across the worker pool; each iteration runs independently.",
    },
    AttrDoc {
        name: "pub",
        sig: "pub\npub(module)\npub(package)",
        doc: "Exposes an item or member publicly (`pub`), to its directory module (`pub(module)`), or to its package (`pub(package)`).",
    },
    AttrDoc {
        name: "pub(module)",
        sig: "pub(module)",
        doc: "Exposes the item or member to sibling modules within the same directory module.",
    },
    AttrDoc {
        name: "pub(package)",
        sig: "pub(package)",
        doc: "Exposes the item or member to all modules in the current package.",
    },
    AttrDoc {
        name: "return",
        sig: "return;\nreturn expr;\nreturn a, b;",
        doc: "Returns from the current function (supports multiple return values).",
    },
    AttrDoc {
        name: "select",
        sig: "select { case v = ch.recv() => .., default => .. }",
        doc: "Waits on multiple channel operations (and optional `timeout`/`default`) and runs the first ready arm.",
    },
    AttrDoc {
        name: "self",
        sig: "self: Self\nself: &Self\nself: &mut Self",
        doc: "The receiver parameter of a method inside an `extend` or `interface` block.",
    },
    AttrDoc { name: "Self", sig: "Self", doc: "The target type of the enclosing `extend` or `interface` block." },
    AttrDoc { name: "sizeof", sig: "sizeof(T) usize", doc: "Compile-time byte size of type `T`." },
    AttrDoc {
        name: "static",
        sig: "static mut X: T = v;",
        doc: "Declares a mutable global variable with static storage duration (access requires `unsafe`).",
    },
    AttrDoc {
        name: "static_assert",
        sig: "static_assert(cond, \"msg\");",
        doc: "Evaluates `cond` at compile time and fails the build if it is false.",
    },
    AttrDoc { name: "struct", sig: "struct Name { .. }", doc: "Declares a composite product type with named fields." },
    AttrDoc {
        name: "switch",
        sig: "switch expr { Pat => .., _ => .. }",
        doc: "Pattern-matches `expr` as a statement or value expression; exhaustive on enums and booleans.",
    },
    AttrDoc { name: "true", sig: "true: bool", doc: "Boolean true literal." },
    AttrDoc {
        name: "type",
        sig: "type Alias = T;\nextern \"C\" { type Opaque; }",
        doc: "Declares a type alias or an opaque foreign C type.",
    },
    AttrDoc {
        name: "union",
        sig: "union Name { .. }",
        doc: "Declares an untagged C-compatible union whose fields share storage (field reads require `unsafe`).",
    },
    AttrDoc {
        name: "unsafe",
        sig: "unsafe { .. }\nunsafe expr",
        doc: "Enters an unsafe block or expression (raw pointer dereference, FFI calls, union reads, `static mut`).",
    },
    AttrDoc {
        name: "va_arg",
        sig: "unsafe va_arg::<T>(&mut ap)",
        doc: "Reads the next argument of type `T` from a C variadic `va_list`.",
    },
    AttrDoc { name: "va_end", sig: "unsafe va_end(&mut ap)", doc: "Ends traversal of a C variadic `va_list`." },
    AttrDoc {
        name: "va_start",
        sig: "unsafe va_start(&mut ap, last_param)",
        doc: "Initializes a C variadic `va_list` from the last named parameter.",
    },
    AttrDoc { name: "where", sig: "where T: I", doc: "Places interface bounds on generic type parameters." },
    AttrDoc {
        name: "while",
        sig: "while cond { .. }\nwhile let Pat = expr { .. }",
        doc: "Repeats the body while `cond` is true or the pattern matches.",
    },
];

const ATTR_DOCS: [AttrDoc; 47] = [
    AttrDoc {
        name: "emit_macro",
        sig: "@emit_macro",
        doc: "Also writes the generic struct or enum as a C macro, for use from plain C.",
    },
    AttrDoc {
        name: "bench",
        sig: "@bench(log_results = false)",
        doc: "A benchmark that `super-c bench` runs. `log_results = false` drops the line the runner prints.",
    },
    AttrDoc {
        name: "test",
        sig: "@test(should_panic, timeout = N)",
        doc: "A test that `super-c test` runs. `should_panic` expects a panic; `timeout` sets the limit in seconds.",
    },
    AttrDoc {
        name: "test_init",
        sig: "@test_init",
        doc: "Makes a new fixture for each test that takes one as a parameter.",
    },
    AttrDoc { name: "test_free", sig: "@test_free", doc: "Releases a fixture after each test that takes one." },
    AttrDoc { name: "blocking", sig: "@blocking", doc: "Runs the extern function on the blocking thread pool." },
    AttrDoc {
        name: "no_const",
        sig: "@no_const",
        doc: "A struct, union or enum whose values never exist at compile time, or a function that is never `const fn`.",
    },
    AttrDoc {
        name: "derive",
        sig: "@derive(I, ..)",
        doc: "Adds an empty `extend T as I {}` for each interface: the type gets the default bodies.",
    },
    AttrDoc {
        name: "reflect",
        sig: "@reflect(key, key = value, ..)",
        doc: "Adds metadata to the type's reflection descriptor. A key without a value is `true`.",
    },
    AttrDoc {
        name: "attribute",
        sig: "@attribute(targets = [Struct, Field, ..], repeatable = false)",
        doc: "Marks a `Copy`, non-union, non-extern PascalCase struct as a typed custom attribute schema that can be attached with `@Attr(...)` and read via `Reflect::*` or `TypeInfo`.",
    },
    AttrDoc {
        name: "platform",
        sig: "@platform(P)",
        doc: "Keeps the item only for the platforms `P` names: `|` is a union, `!` a negation.",
    },
    AttrDoc {
        name: "arch",
        sig: "@arch(A)",
        doc: "Keeps the item only for the instruction sets `A` names: `x86_64`, `aarch64`, `wasm32`.",
    },
    AttrDoc {
        name: "when",
        sig: "@when(C)",
        doc: "Keeps the item only where build condition `C` holds: `TEST`, `LOCKDEP`, `OVERFLOW_CHECKS` with `!`, `&&`, `||`.",
    },
    AttrDoc { name: "fmt.skip", sig: "@fmt.skip", doc: "The formatter keeps the item as written." },
    AttrDoc {
        name: "unsafe",
        sig: "@unsafe(safe, const, naked, link_section = \"name\")",
        doc: "Unverified claims. On an extern function, `safe`: callable without `unsafe`; `const`: its body models it at compile time. `naked`: the function's body is its whole machine code, `asm` statements without a prologue or epilogue. `link_section`: the function or `static mut` goes in this object-file section.",
    },
    AttrDoc {
        name: "intrinsic",
        sig: "@intrinsic(\"simd.<name>\")",
        doc: "`std` only: a function without a body. A call is the operation the name gives.",
    },
    AttrDoc {
        name: "target_feature",
        sig: "@target_feature([cpu::Feature::X, ..])",
        doc: "The function needs these CPU features: callable only where the build or the caller has them.",
    },
    AttrDoc {
        name: "simd_impl",
        sig: "@simd_impl(simd::Op::X, [cpu::Feature::Y, ..])",
        doc: "`std` only: a backend entry of vector operation `X` for these CPU features.",
    },
    AttrDoc {
        name: "tail_recurse",
        sig: "@tail_recurse",
        doc: "Every call of the function to itself must be a tail call that becomes a jump; one that cannot is an error.",
    },
    AttrDoc {
        name: "tail_call",
        sig: "@tail_call",
        doc: "Every returning call (direct, mutual, or indirect) must lower to a constant-stack tail jump; one that cannot is an error.",
    },
    AttrDoc {
        name: "prove_exhaustive",
        sig: "@prove_exhaustive",
        doc: "The build proves the function's contracts and that it cannot panic by evaluating it on every value of its parameters (at most 65536), not symbolically.",
    },
    AttrDoc {
        name: "refines",
        sig: "@refines(target)",
        doc: "Binds the function to a canonical contracted `fn` or `spec fn` with a body: the prover checks that it meets the target's contract (or equals the `spec fn` result).",
    },
    AttrDoc {
        name: "trusted",
        sig: "@trusted",
        doc: "On a spec function or a lemma without a body: its contracts are axioms that no proof checks.",
    },
    AttrDoc {
        name: "opaque",
        sig: "@opaque",
        doc: "On a spec function with a body: only the proof of a lemma whose requires or ensures call it reads the body; other proofs know a call only through lemmas.",
    },
    AttrDoc {
        name: "constant_time",
        sig: "@constant_time",
        doc: "The build checks the function's machine-level code: no branch, memory address, division or float operation depends on a `Secret` value, and it passes secrets only to `@constant_time` functions.",
    },
    AttrDoc {
        name: "associative_math",
        sig: "@associative_math",
        doc: "Lets the optimizer reassociate the function's float sums and products, so they vectorize; the rest of the build keeps its float rules.",
    },
    AttrDoc {
        name: "thread_local",
        sig: "@thread_local",
        doc: "Gives the `static mut` one object per OS thread, each starting from the initializer.",
    },
    AttrDoc { name: "inline", sig: "@inline", doc: "Asks the compiler to inline the function." },
    AttrDoc { name: "always_inline", sig: "@always_inline", doc: "Forces the compiler to inline the function." },
    AttrDoc { name: "noinline", sig: "@noinline", doc: "Prevents the compiler from inlining the function." },
    AttrDoc { name: "cold", sig: "@cold", doc: "Tells the compiler that calls to the function are rare." },
    AttrDoc { name: "noreturn", sig: "@noreturn", doc: "The function never returns." },
    AttrDoc { name: "packed", sig: "@packed", doc: "Removes the padding between the fields of the struct." },
    AttrDoc {
        name: "ordered",
        sig: "@ordered",
        doc: "On a struct, keeps its fields in their declared order in memory; on a field, keeps it and the fields before it, each `@ordered` too, in the first positions.",
    },
    AttrDoc {
        name: "owned",
        sig: "@owned",
        doc: "On a raw pointer field: while a reference to the struct lives, the buffer the field points to is reached only through the field, so the optimizer keeps it apart from other memory.",
    },
    AttrDoc { name: "used", sig: "@used", doc: "Prevents dead-code elimination of the item." },
    AttrDoc { name: "unused", sig: "@unused", doc: "Suppresses unused warnings for the item." },
    AttrDoc {
        name: "align",
        sig: "@align(N)",
        doc: "Sets the alignment: a power of two from 1 to 2^28. `N` is a constant expression of type `u32`.",
    },
    AttrDoc { name: "export", sig: "@export(\"sym\")", doc: "Gives the item exactly this C symbol name." },
    AttrDoc { name: "import", sig: "@import(\"sym\")", doc: "Binds the item to exactly this C symbol name." },
    AttrDoc {
        name: "link",
        sig: "@link(\"lib\")",
        doc: "Links the extern block's library: `-l<lib>`, or the value as written when it starts with `-`.",
    },
    AttrDoc {
        name: "value",
        sig: "@value(size, align)",
        doc: "The opaque extern type is a C register type of this size and alignment.",
    },
    AttrDoc {
        name: "layout",
        sig: "@layout(size, align)",
        doc: "The opaque extern type is a C value of this size and alignment, which the compiler checks against the header.",
    },
    AttrDoc {
        name: "reads",
        sig: "@reads(p, bytes)",
        doc: "The extern function reads only `bytes` bytes through pointer parameter `p`.",
    },
    AttrDoc {
        name: "writes",
        sig: "@writes(p, bytes)",
        doc: "The extern function writes only `bytes` bytes through pointer parameter `p`.",
    },
    AttrDoc {
        name: "lane_access",
        sig: "@lane_access",
        doc: "The extern function accesses memory lane by lane, at addresses that depend on the lane.",
    },
    AttrDoc {
        name: "caller_location",
        sig: "@caller_location",
        doc: "Marks a trailing `Caller` parameter so the compiler supplies the call site's file, line, and column when omitted.",
    },
];

const REFLECT_INTRINSICS: [AttrDoc; 15] = [
    AttrDoc {
        name: "type_info",
        sig: "Reflect::type_info::<T>() TypeInfo",
        doc: "A non-owning descriptor of `T`: name, qualified name (`Vector<i32>`), kind, size, alignment, fields, variants, `@reflect` entries, custom attributes and methods. It folds at compile time; a run-time use reads static data. An opaque FFI type has none.",
    },
    AttrDoc {
        name: "type_id",
        sig: "Reflect::type_id::<T>() u64",
        doc: "Deterministic canonical type identity hash of `T`, qualified by module path and type arguments. Matches `AttrInfo.type_id`.",
    },
    AttrDoc {
        name: "has_attr",
        sig: "Reflect::has_attr::<T, A>() bool",
        doc: "Compile-time boolean: whether type `T` carries at least one custom attribute of schema type `A`. Branches over it fold during lowering.",
    },
    AttrDoc {
        name: "attr",
        sig: "Reflect::attr::<T, A>() Option<A>",
        doc: "The first custom attribute of schema type `A` attached to type `T`, or `None`.",
    },
    AttrDoc {
        name: "attrs",
        sig: "Reflect::attrs::<T, A>() Slice<'static, A>",
        doc: "All custom attributes of schema type `A` attached to type `T`, in written order.",
    },
    AttrDoc {
        name: "fn_has_attr",
        sig: "Reflect::fn_has_attr::<A>(func) bool",
        doc: "Compile-time boolean: whether function declaration `func` carries at least one custom attribute of schema type `A`.",
    },
    AttrDoc {
        name: "fn_attr",
        sig: "Reflect::fn_attr::<A>(func) Option<A>",
        doc: "The first custom attribute of schema type `A` attached to function declaration `func`, or `None`.",
    },
    AttrDoc {
        name: "fn_attrs",
        sig: "Reflect::fn_attrs::<A>(func) Slice<'static, A>",
        doc: "All custom attributes of schema type `A` attached to function declaration `func`, in written order.",
    },
    AttrDoc {
        name: "annotated",
        sig: "Reflect::annotated::<A>() Slice<'static, AnnotatedItem<A>>",
        doc: "All top-level items across all loaded modules carrying custom attribute `A`, in deterministic canonical `(module, source_offset)` order.",
    },
    AttrDoc {
        name: "annotated_fns",
        sig: "Reflect::annotated_fns::<A, F>() Slice<'static, AnnotatedFn<A, F>>",
        doc: "All top-level functions across all loaded modules carrying custom attribute `A`, validated against function pointer type `F` and ordered canonically by `(module, source_offset)`.",
    },
    AttrDoc {
        name: "zeroed",
        sig: "unsafe Reflect::zeroed::<T>() T",
        doc: "A `T` of all-zero bytes, the value reflection constructors fill field by field. `unsafe`: zero bytes are not a valid value of every type.",
    },
    AttrDoc {
        name: "fields",
        sig: "inline for f in Reflect::fields(&v) { .. }   Reflect::fields(&a, &b)",
        doc: "The field binder of a struct, tuple or union: the body is checked once and emitted once per field, `f.value` at the field's own type. `&mut v` makes `f.value` writable; a second subject adds `f.other`.",
    },
    AttrDoc {
        name: "fields_of",
        sig: "inline for f in Reflect::fields_of::<T>() { .. }",
        doc: "The compile-time field binder of a struct or tuple type `T` inside a struct body or struct literal: generates one field or initializer per field of `T`, with `f.name` as the identifier and `f.type` as its type.",
    },
    AttrDoc {
        name: "variants",
        sig: "inline for v in Reflect::variants(&e) { .. }   Reflect::variants(&a, &b)",
        doc: "The variant binder of an enum, in declaration order: one copy of the body per variant. `v.is_active` reads the subject; a second subject adds `v.other_active`.",
    },
    AttrDoc {
        name: "payloads",
        sig: "inline for p in Reflect::payloads(v) { .. }",
        doc: "The payload binder of the active variant: it takes the variants binder itself and projects through its subjects.",
    },
];

const FIELD_BINDER_DOCS: [AttrDoc; 16] = [
    AttrDoc {
        name: "name",
        sig: "f.name: str<'static>",
        doc: "The field's name (`_0`, `_1`, .. for a tuple): a per-copy constant (or generated field identifier in a struct body / struct literal).",
    },
    AttrDoc {
        name: "type",
        sig: "f.type",
        doc: "The field's concrete type inside a struct-body or struct-literal `inline for` over `Reflect::fields_of::<T>()`.",
    },
    AttrDoc {
        name: "is_pub",
        sig: "f.is_pub: bool",
        doc: "Whether the source field is declared `pub`: a per-copy constant.",
    },
    AttrDoc { name: "index", sig: "f.index: usize", doc: "The field's position: a per-copy constant." },
    AttrDoc {
        name: "value",
        sig: "f.value",
        doc: "The field itself, at its own type: `&f.value` reaches a generic callee that monomorphizes per field; `&mut f.value` through a `&mut` subject.",
    },
    AttrDoc { name: "other", sig: "f.other", doc: "The second subject's same field (`fields(&a, &b)`), read-only." },
    AttrDoc { name: "offset", sig: "f.offset: usize", doc: "The field's byte offset in the C layout." },
    AttrDoc { name: "size", sig: "f.size: usize", doc: "The field's size in bytes (`sizeof`)." },
    AttrDoc { name: "kind", sig: "f.kind: TypeTag", doc: "The tag of the field's type." },
    AttrDoc {
        name: "has_meta",
        sig: "f.has_meta(\"key\") bool",
        doc: "Whether the declaration carries the `@reflect` entry `key` (a string literal): a per-copy constant, so an `if` over it folds.",
    },
    AttrDoc {
        name: "meta_bool",
        sig: "f.meta_bool(\"key\") bool",
        doc: "The `Bool` value of the `@reflect` entry `key` (false when missing): a per-copy constant.",
    },
    AttrDoc {
        name: "meta_int",
        sig: "f.meta_int(\"key\") i64",
        doc: "The `Int` value of the `@reflect` entry `key` (0 when missing): a per-copy constant.",
    },
    AttrDoc {
        name: "meta_str",
        sig: "f.meta_str(\"key\") str",
        doc: "The `Str` value of the `@reflect` entry `key` (\"\" when missing): a per-copy constant.",
    },
    AttrDoc {
        name: "has_attr",
        sig: "f.has_attr::<A>() bool",
        doc: "Whether the field carries a custom attribute of schema type `A`: a per-copy constant, so an `if` over it folds.",
    },
    AttrDoc {
        name: "attr",
        sig: "f.attr::<A>() Option<A>",
        doc: "The first custom attribute of schema type `A` attached to the field, or `None`.",
    },
    AttrDoc {
        name: "attrs",
        sig: "f.attrs::<A>() Slice<'static, A>",
        doc: "All custom attributes of schema type `A` attached to the field, in written order.",
    },
];

const VARIANT_BINDER_DOCS: [AttrDoc; 14] = [
    AttrDoc { name: "name", sig: "v.name: str<'static>", doc: "The variant's name: a per-copy constant." },
    AttrDoc {
        name: "index",
        sig: "v.index: usize",
        doc: "The variant's position in declaration order: a per-copy constant.",
    },
    AttrDoc { name: "tag", sig: "v.tag: i32", doc: "The variant's discriminant (its C enum constant's value)." },
    AttrDoc { name: "payload", sig: "v.payload: usize", doc: "The variant's number of payload values." },
    AttrDoc {
        name: "is_active",
        sig: "v.is_active: bool",
        doc: "Whether the subject holds this variant: the one member that reads the subject.",
    },
    AttrDoc { name: "value", sig: "v.value", doc: "The subject, seen as this variant." },
    AttrDoc {
        name: "other_active",
        sig: "v.other_active: bool",
        doc: "Whether the second subject (`variants(&a, &b)`) holds this variant.",
    },
    AttrDoc {
        name: "has_meta",
        sig: "v.has_meta(\"key\") bool",
        doc: "Whether the variant carries the `@reflect` entry `key` (a string literal): a per-copy constant.",
    },
    AttrDoc {
        name: "meta_bool",
        sig: "v.meta_bool(\"key\") bool",
        doc: "The `Bool` value of the `@reflect` entry `key` (false when missing): a per-copy constant.",
    },
    AttrDoc {
        name: "meta_int",
        sig: "v.meta_int(\"key\") i64",
        doc: "The `Int` value of the `@reflect` entry `key` (0 when missing): a per-copy constant.",
    },
    AttrDoc {
        name: "meta_str",
        sig: "v.meta_str(\"key\") str",
        doc: "The `Str` value of the `@reflect` entry `key` (\"\" when missing): a per-copy constant.",
    },
    AttrDoc {
        name: "has_attr",
        sig: "v.has_attr::<A>() bool",
        doc: "Whether the variant carries a custom attribute of schema type `A`: a per-copy constant.",
    },
    AttrDoc {
        name: "attr",
        sig: "v.attr::<A>() Option<A>",
        doc: "The first custom attribute of schema type `A` attached to the variant, or `None`.",
    },
    AttrDoc {
        name: "attrs",
        sig: "v.attrs::<A>() Slice<'static, A>",
        doc: "All custom attributes of schema type `A` attached to the variant, in written order.",
    },
];

fn reflect_doc_md(d: &AttrDoc) String {
    let mut out = String::from_str("```super-c\n");
    out.push_str(d.sig);
    out.push_str("\n```\n\n");
    out.push_str(d.doc);
    return out;
}

pub(package) fn reflect_hover(p: &loader::Package, mi: usize, off: u32) Option<String> {
    let a = mod_ast(p, mi);
    let src = p.source_of(mi);
    let id = node_at_or_before(a, off);
    if id == NODE_NONE {
        return None;
    }
    let idk = a.at_const(id).kind;
    if idk == NodeKind::NODE_FIELD_TYPE {
        let docs: []AttrDoc = FIELD_BINDER_DOCS;
        for k in 0..docs.len() {
            if docs.at(k).name == "type" {
                return Some(reflect_doc_md(docs.at(k)));
            }
        }
        return None;
    }
    if idk == NodeKind::NODE_FIELD_NAME {
        let docs: []AttrDoc = FIELD_BINDER_DOCS;
        for k in 0..docs.len() {
            if docs.at(k).name == "name" {
                return Some(reflect_doc_md(docs.at(k)));
            }
        }
        return None;
    }
    if idk != NodeKind::NODE_IDENTIFIER {
        return None;
    }
    let sp = a.at_const(id).as_data.name.text;
    let name = src.slice(sp.start as usize, sp.end as usize);
    let n = a.nnodes();
    for i0 in 1..n {
        let i = a.nth_id(i0);
        let mn = a.at_const(i);
        if mn.kind != NodeKind::NODE_MEMBER || mn.as_data.member.member != id {
            continue;
        }
        let ob = mn.as_data.member.object;
        if mn.as_member().path {
            if a.valid(ob) {
                let od = a.resolution_def(ob);
                if od.node != NODE_NONE && od.module as usize < p.modules.len() && p.modules.at(od.module as usize).prelude {
                    let oa = mod_ast(p, od.module as usize);
                    if oa.at_const(od.node).kind == NodeKind::NODE_STRUCT && name_str(
                        p,
                        od.module as usize,
                        oa.ext_name(od.node),
                    ) == "Reflect" {
                        let ins: []AttrDoc = REFLECT_INTRINSICS;
                        for k in 0..ins.len() {
                            if ins.at(k).name == name {
                                return Some(reflect_doc_md(ins.at(k)));
                            }
                        }
                    }
                }
            }
            return None;
        }
        if a.at_const(ob).kind != NodeKind::NODE_IDENTIFIER {
            return None;
        }
        let blid = a.resolution(ob);
        if blid == NODE_NONE {
            return None;
        }
        let blk = a.at_const(blid).kind;
        if blk != NodeKind::NODE_INLINE_FOR && blk != NodeKind::NODE_FIELD_FOR {
            return None;
        }
        let it = a.ext(blid).for_stmt.iterable;
        let mut vmode = false;
        if a.at_const(it).kind == NodeKind::NODE_CALL {
            let mut cl = a.at_const(it).as_data.call.callee;
            if a.at_const(cl).kind == NodeKind::NODE_MEMBER {
                cl = a.at_const(cl).as_data.member.member;
            }
            if a.at_const(cl).kind == NodeKind::NODE_IDENTIFIER {
                let csp = a.at_const(cl).as_data.name.text;
                vmode = src.slice(csp.start as usize, csp.end as usize) == "variants";
            }
        }
        let docs: []AttrDoc = if vmode {
            VARIANT_BINDER_DOCS
        } else {
            FIELD_BINDER_DOCS
        };
        for k in 0..docs.len() {
            if docs.at(k).name == name {
                return Some(reflect_doc_md(docs.at(k)));
            }
        }
        return None;
    }
    if a.resolution_def(id).node != NODE_NONE {
        return None;
    }
    let ins: []AttrDoc = REFLECT_INTRINSICS;
    for k in 0..ins.len() {
        if ins.at(k).name == name {
            return Some(reflect_doc_md(ins.at(k)));
        }
    }
    return None;
}

pub(package) fn attribute_hover(src: str, off: u32) Option<String> {
    let mut s = off as usize;
    if s < src.len() && src[s] == b'@' {
        s += 1;
    }
    while s > 0 && (ltext::ident_byte(src[s - 1]) || src[s - 1] == b'.') {
        s -= 1;
    }
    if s == 0 || src[s - 1] != b'@' {
        return None;
    }
    let mut e = s;
    while e < src.len() && (ltext::ident_byte(src[e]) || src[e] == b'.') {
        e += 1;
    }
    let name = src.slice(s, e);
    let docs: []AttrDoc = ATTR_DOCS;
    for i in 0..docs.len() {
        let d = docs.at(i);
        if d.name == name {
            return Some(reflect_doc_md(d));
        }
    }
    return None;
}

fn spec_word_hover(p: &loader::Package, mi: usize, off: u32) Option<String> {
    let a = mod_ast(p, mi);
    let src = p.source_of(mi);
    let pos = off as usize;
    if pos >= src.len() || !ltext::ident_byte(src[pos]) {
        return None;
    }
    let mut ws0 = pos;
    while ws0 > 0 && ltext::ident_byte(src[ws0 - 1]) {
        ws0 -= 1;
    }
    let mut we0 = pos + 1;
    while we0 < src.len() && ltext::ident_byte(src[we0]) {
        we0 += 1;
    }
    let cand = src.slice(ws0, we0);
    let docs: []AttrDoc = SPEC_WORD_DOCS;
    let mut doc_idx: i32 = -1;
    for k in 0..docs.len() {
        if docs.at(k).name == cand {
            doc_idx = k as i32;
            break;
        }
    }
    if doc_idx < 0 {
        return None;
    }
    let mut ws = Vector::<Tok>::new();
    spec_clause_words(a, src, &mut ws);
    let id = node_at_or_before(a, off);
    if id != NODE_NONE {
        spec_node_word(a, src, id, &mut ws);
    }
    for i in 0..ws.len() {
        let w = ws.at(i);
        if w.start <= off && off < w.end {
            return Some(reflect_doc_md(docs.at(doc_idx as usize)));
        }
    }
    return None;
}

fn keyword_doc(name: str) Option<String> {
    let docs: []AttrDoc = KEYWORD_DOCS;
    for i in 0..docs.len() {
        let d = docs.at(i);
        if d.name == name {
            return Some(reflect_doc_md(d));
        }
    }
    return None;
}

fn keyword_hover_at(src: str, off: u32, include_self: bool) Option<String> {
    let pos = off as usize;
    if pos >= src.len() || !ltext::ident_byte(src[pos]) {
        return None;
    }
    let mut ws = pos;
    while ws > 0 && ltext::ident_byte(src[ws - 1]) {
        ws -= 1;
    }
    let mut we = pos + 1;
    while we < src.len() && ltext::ident_byte(src[we]) {
        we += 1;
    }
    let word = src.slice(ws, we);
    if !include_self && (word == "self" || word == "Self") {
        return None;
    }
    let is_ctx_for = word == "inline" || word == "parallel";
    let is_ctx_vis = word == "module" || word == "package";
    if !is_ctx_for && !is_ctx_vis && !lex::is_keyword(word) {
        return None;
    }
    let mut end = we;
    if is_ctx_for {
        while end < src.len() && (src[end] == b' ' || src[end] == b'\t' || src[end] == b'\n' || src[end] == b'\r') {
            end += 1;
        }
        end += 4;
        if end > src.len() {
            end = src.len();
        }
    }
    let mut buf = String::from_str(src.slice(0, end));
    let mut lx = lex::Lexer::new(&mut buf, "");
    lx.scan_until(ws);
    let n = lx.tokens.len();
    if n == 0 {
        return None;
    }
    let last = lx.tokens[n - 1];
    if last.start() as usize != ws {
        return None;
    }
    let prev = if n >= 2 {
        lx.tokens[n - 2].kind()
    } else {
        ltt::TokenType::Eof
    };
    if prev == ltt::TokenType::At {
        return None;
    }
    let prev2 = if n >= 3 {
        lx.tokens[n - 3].kind()
    } else {
        ltt::TokenType::Eof
    };
    let key = if last.kind() == ltt::TokenType::InlineFor || last.kind() == ltt::TokenType::For && prev == ltt::TokenType::InlineFor {
        "inline for"
    } else if last.kind() == ltt::TokenType::ParallelFor || last.kind() == ltt::TokenType::For && prev == ltt::TokenType::ParallelFor {
        "parallel for"
    } else if last.kind() == ltt::TokenType::Identifier {
        if word == "module" && prev == ltt::TokenType::LeftParen && prev2 == ltt::TokenType::Pub {
            "pub(module)"
        } else if word == "package" && prev == ltt::TokenType::LeftParen && prev2 == ltt::TokenType::Pub {
            "pub(package)"
        } else {
            return None;
        }
    } else {
        word
    };
    return keyword_doc(key);
}

pub(package) fn keyword_hover(src: str, off: u32) Option<String> {
    return keyword_hover_at(src, off, true);
}

pub(package) fn hover(p: &loader::Package, mi: usize, off: u32) Option<String> {
    let src = p.source_of(mi);
    let ah = attribute_hover(src, off);
    if ah.is_some() {
        return ah;
    }
    let sh = spec_word_hover(p, mi, off);
    if sh.is_some() {
        return sh;
    }
    let a = mod_ast(p, mi);
    let id = node_at_or_before(a, off);
    if id != NODE_NONE {
        let idk = a.at_const(id).kind;
        if idk == NodeKind::NODE_FIELD_TYPE || idk == NodeKind::NODE_FIELD_NAME {
            let rh = reflect_hover(p, mi, off);
            if rh.is_some() {
                return rh;
            }
        }
        if idk == NodeKind::NODE_LITERAL || idk == NodeKind::NODE_PATTERN_LITERAL {
            return None;
        }
    }
    let kh = keyword_hover_at(src, off, false);
    if kh.is_some() {
        return kh;
    }
    if id == NODE_NONE {
        return keyword_hover_at(src, off, true);
    }
    let mut out = String::new();
    let mut t: TypeId = TYPE_NONE;
    if a.valid(id) {
        let rd = a.resolution_def(id);
        if rd.node == NODE_NONE || rd.module as usize >= p.modules.len() || !is_sugar_shim(
            p,
            rd,
            src,
            a.at_const(id).span,
        ) {
            t = a.type_of(id);
        }
    }
    let d = target_at(p, mi, off);
    if t == TYPE_NONE && d.node != NODE_NONE && d.module as usize == mi {
        let dn = a.at_const(d.node);
        if dn.kind == NodeKind::NODE_LET {
            let ls = dn.as_let();
            let lt = a.type_of(d.node);
            if lt != TYPE_NONE {
                t = lt;
            } else if ls.value != NODE_NONE && a.valid(ls.value) {
                t = a.type_of(ls.value);
            }
        }
    }
    if t != TYPE_NONE {
        let mut buf = String::new();
        let src = p.source_of(mi);
        if d.node != NODE_NONE && a.type_at(t).kind == TypeKind::TYPE_DYN && mod_ast(p, d.module as usize).at_const(
            d.node,
        ).kind == NodeKind::NODE_INTERFACE {
            rnd::render_iface_str(p, a, src, t, &mut buf);
            buf = elide_default_global(&buf);
        } else {
            lsp_render_type(p, a, src, t, &mut buf);
        }
        out.push_str("```super-c\n");
        out.push_str(&buf);
        out.push_str("\n```");
    }
    if d.node == NODE_NONE {
        let rh = reflect_hover(p, mi, off);
        if rh.is_some() {
            if out.len() != 0 {
                out.push_str("\n\n---\n");
            }
            let rs = rh.unwrap();
            out.push_string(&rs);
        }
    }
    if d.node != NODE_NONE {
        let sig = decl_signature(p, d);
        if sig.len() != 0 {
            if out.len() != 0 {
                out.push_str("\n\n---\n");
            }
            out.push_str("```super-c\n");
            out.push_string(&sig);
            out.push_str("\n```");
        }
        let ll = layout_line(p, mi, off, t, d);
        if ll.len() != 0 {
            out.push_str("\n\n");
            out.push_string(&ll);
        }
        let doc = decl_doc(p, d);
        if doc.len() != 0 {
            out.push_str("\n\n");
            out.push_string(&doc);
        }
    }
    if out.len() == 0 {
        return keyword_hover_at(src, off, true);
    }
    return Some(out);
}

fn layout_line(p: &loader::Package, mi: usize, off: u32, t: TypeId, d: DefId) String {
    let da = mod_ast(p, d.module as usize);
    let k = da.at_const(d.node).kind;
    if k != NodeKind::NODE_STRUCT && k != NodeKind::NODE_ENUM && k != NodeKind::NODE_FIELD && k != NodeKind::NODE_LET && k != NodeKind::NODE_PARAMETER && k != NodeKind::NODE_CONST && k != NodeKind::NODE_IDENTIFIER {
        return String::new();
    }
    let a = mod_ast(p, mi);
    let mut svc = lay::Svc::new(p);
    let mut l = lay::Layout { ok: false };
    let mut at: i64 = -1;
    let mut show_align = true;
    if k == NodeKind::NODE_STRUCT || k == NodeKind::NODE_ENUM {
        let it = type_naming(a, off, d);
        if it != TYPE_NONE {
            l = svc.layout(mi as ModuleId, it);
        }
        if !l.ok {
            svc.defaults = true;
            l = svc.decl_layout(d.module, d.node);
        }
    } else if k == NodeKind::NODE_FIELD {
        let ma = member_at(a, off);
        if ma != NODE_NONE {
            let mut ot = a.type_of(a.at_const(ma).as_data.member.object);
            for _ in 0..8 {
                if ot == TYPE_NONE {
                    break;
                }
                let y = *a.type_at(ot);
                if y.kind != TypeKind::TYPE_POINTER && y.kind != TypeKind::TYPE_REFERENCE {
                    break;
                }
                ot = y.as_data.elem;
            }
            if ot != TYPE_NONE {
                at = svc.field_offset(mi as ModuleId, ot, d.node);
                l = svc.layout(mi as ModuleId, a.type_of(ma));
            }
        }
        let owner = field_owner(da, d.node);
        if (at < 0 || !l.ok) && owner != NODE_NONE {
            svc.defaults = true;
            at = svc.decl_field_offset(d.module, owner, d.node);
            l = svc.layout(d.module, da.member_ty(d.node));
        }
        if at < 0 {
            return String::new();
        }
    } else if k == NodeKind::NODE_LET || k == NodeKind::NODE_PARAMETER || k == NodeKind::NODE_CONST || k == NodeKind::NODE_IDENTIFIER {
        show_align = false;
        l = if t != TYPE_NONE {
            svc.layout(mi as ModuleId, t)
        } else {
            svc.layout(d.module, da.type_of(d.node))
        };
    }
    if !l.ok {
        return String::new();
    }
    let mut out = String::from_str("```super-c\n");
    if at >= 0 {
        out.format_into("offset: {}\n", bytes(at as u64));
    }
    if show_align {
        out.format_into("size: {}\nalignment: {}\n```", bytes(l.size), bytes(l.align));
    } else {
        out.format_into("size: {}\n```", bytes(l.size));
    }
    return out;
}

fn type_naming(a: &Ast, off: u32, d: DefId) TypeId {
    let mut best = TYPE_NONE;
    let mut blen: u32 = 0xFFFFFFFF;
    let n = a.nnodes();
    for i0 in 1..n {
        let i = a.nth_id(i0);
        let sp = a.at_const(i).span;
        if sp.start > off || off > sp.end || sp.end - sp.start >= blen || !a.valid(i) {
            continue;
        }
        let t = a.type_of(i);
        if t == TYPE_NONE {
            continue;
        }
        let y = *a.type_at(t);
        let named = if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *a.instance(y.as_data.inst);
            it.module == d.module && it.decl == d.node
        } else {
            (y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM) && y.module == d.module && y.as_data.decl == d.node
        };
        if named {
            best = t;
            blen = sp.end - sp.start;
        }
    }
    return best;
}

fn member_at(a: &Ast, off: u32) NodeId {
    let n = a.nnodes();
    for i0 in 1..n {
        let i = a.nth_id(i0);
        let nd = a.at_const(i);
        if nd.kind != NodeKind::NODE_MEMBER || nd.as_member().path || !a.valid(i) || !a.valid(nd.as_data.member.object) {
            continue;
        }
        let ms = a.at_const(nd.as_data.member.member).span;
        if ms.start <= off && off <= ms.end {
            return i;
        }
    }
    return NODE_NONE;
}

fn bytes(n: u64) String {
    return format("{} {}", n, pick(n == 1, "byte", "bytes"));
}

fn field_owner(a: &Ast, fid: NodeId) NodeId {
    let items = a.at_const(a.root).as_data.program.items;
    let at = a.at_const(fid).span.start;
    for i in 0..items.len {
        let id = a.list(items)[i as usize];
        let n = a.at_const(id);
        if n.kind != NodeKind::NODE_STRUCT || at < n.span.start || at >= n.span.end {
            continue;
        }
        let ms = a.ext(id).aggregate.members;
        for j in 0..ms.len {
            if a.list(ms)[j as usize] == fid {
                return id;
            }
        }
    }
    return NODE_NONE;
}

pub(package) fn definition(p: &loader::Package, mi: usize, off: u32) Option<Loc> {
    let d = target_at(p, mi, off);
    if d.node == NODE_NONE || p.modules.at(d.module as usize).file.len() == 0 {
        return None;
    }
    let da = mod_ast(p, d.module as usize);
    let mut sp = da.at_const(d.node).span;
    let nm = decl_name(da, d.node);
    if nm != NODE_NONE {
        sp = da.at_const(nm).span;
    }
    return Some(Loc { module: d.module, start: sp.start, end: sp.end });
}

const fn ref_span(a: &Ast, i: NodeId) tok::Span {
    let n = a.at_const(i);
    if n.kind == NodeKind::NODE_MEMBER {
        return a.at_const(n.as_data.member.member).span;
    }
    if n.kind == NodeKind::NODE_TYPE_PATH {
        let parts = a.at_const(i).as_data.type_path.parts;
        if parts.len > 0 {
            return a.at_const(a.list(parts)[(parts.len - 1) as usize]).span;
        }
    }
    return n.span;
}

/// Semantic-highlighting token span with LSP token type `ty` and modifier bitmask `mods`.
pub(package) struct Tok {
    pub(package) start: u32,
    pub(package) end: u32,
    pub(package) ty: i32,
    pub(package) mods: u32,
}

// Memoized per-module set of `extend`-block method `NodeId`s used during semantic token classification.
struct MethodCache {
    pub(package) mods: Vector<u32>,
    pub(package) sets: Vector<Vector<NodeId>>,
}

fn fn_is_method(p: &loader::Package, dm: usize, id: NodeId, mc: &mut MethodCache) bool {
    let mut slot = mc.mods.len();
    for i in 0..mc.mods.len() {
        if *mc.mods.at(i) == dm as u32 {
            slot = i;
            break;
        }
    }
    if slot == mc.mods.len() {
        let a = mod_ast(p, dm);
        let mut set = Vector::<NodeId>::new();
        let items = a.at_const(a.root).as_data.program.items;
        for i in 0..items.len {
            let iid = a.list(items)[i as usize];
            if a.at_const(iid).kind != NodeKind::NODE_EXTEND {
                continue;
            }
            let eis = a.ext(iid).extend_def.items;
            for k in 0..eis.len {
                let eid = a.list(eis)[k as usize];
                if a.at_const(eid).kind != NodeKind::NODE_FUNCTION {
                    continue;
                }
                let ps = a.ext(eid).function.params;
                let mut m = true;
                if ps.len > 0 {
                    let p0 = a.list(ps)[0];
                    m = name_str(p, dm, a.at_const(p0).as_data.parameter.name) == "self";
                }
                if m {
                    set.push(eid);
                }
            }
        }
        set.sort();
        mc.mods.push(dm as u32);
        mc.sets.push(set);
    }
    return mc.sets.at(slot).binary_search(&id).is_ok();
}

fn token_type_of(p: &loader::Package, d: DefId, mc: &mut MethodCache) i32 {
    let da = mod_ast(p, d.module as usize);
    let n = da.at_const(d.node);
    if n.kind == NodeKind::NODE_FUNCTION {
        if fn_is_method(p, d.module as usize, d.node, mc) {
            return 10;
        }
        return 9;
    }
    if n.kind == NodeKind::NODE_STRUCT || n.kind == NodeKind::NODE_TYPE_ALIAS {
        return 1;
    }
    if n.kind == NodeKind::NODE_ENUM {
        return 2;
    }
    if n.kind == NodeKind::NODE_VARIANT {
        return 3;
    }
    if n.kind == NodeKind::NODE_INTERFACE {
        return 4;
    }
    if n.kind == NodeKind::NODE_GENERIC_PARAM {
        return 5;
    }
    if n.kind == NodeKind::NODE_PARAMETER {
        return 6;
    }
    if n.kind == NodeKind::NODE_LET || n.kind == NodeKind::NODE_PATTERN_NAME || n.kind == NodeKind::NODE_FOR || n.kind == NodeKind::NODE_INLINE_FOR || n.kind == NodeKind::NODE_PARALLEL_FOR || n.kind == NodeKind::NODE_IDENTIFIER {
        return 7;
    }
    if n.kind == NodeKind::NODE_FIELD {
        return 8;
    }
    if n.kind == NodeKind::NODE_CONST {
        return 7;
    }
    if n.kind == NodeKind::NODE_IMPORT {
        return 0;
    }
    return -1;
}

fn qualifier_tokens(p: &loader::Package, a: &Ast, mi: usize, i: NodeId, out: &mut Vector<Tok>) {
    let mut segs = Vector::<NodeId>::new();
    let n = a.at_const(i);
    if n.kind == NodeKind::NODE_TYPE_PATH {
        for k in 0..a.at_const(i).as_data.type_path.head {
            segs.push(a.list(a.at_const(i).as_data.type_path.parts)[k as usize]);
        }
    } else if n.kind == NodeKind::NODE_MEMBER && n.as_member().path {
        let mut o = n.as_data.member.object;
        for _ in 0..a.nnodes() {
            let on = a.at_const(o);
            if on.kind == NodeKind::NODE_IDENTIFIER {
                segs.push(o);
                break;
            }
            if on.kind != NodeKind::NODE_MEMBER || !on.as_member().path || a.resolution_def(o).node != NODE_NONE {
                return;
            }
            segs.push(on.as_data.member.member);
            o = on.as_data.member.object;
        }
        segs.reverse();
    }
    let mut prefix = String::new();
    let mut last_mod: i64 = -1;
    for k in 0..segs.len() {
        let sg = segs[k];
        if k != 0 {
            prefix.push_str("::");
        }
        prefix.push_str(name_str(p, mi, sg));
        if a.resolution_def(sg).node == NODE_NONE && (p.find_in(mi as ModuleId, &prefix) >= 0 || k == 0 && import_binds(
            p,
            a,
            mi,
            &prefix,
        )) {
            last_mod = k as i64;
        }
    }
    if last_mod >= 0 {
        for k in 0..(last_mod + 1) as usize {
            let sg = segs[k];
            if a.resolution_def(sg).node == NODE_NONE {
                let sp = a.at_const(sg).span;
                tok_push(out, sp.start, sp.end, 0, 0);
            }
        }
    }
}

fn import_binds(p: &loader::Package, a: &Ast, mi: usize, name: str) bool {
    let items = a.at_const(a.root).as_data.program.items;
    for i in 0..items.len {
        let im = a.at_const(a.list(items)[i as usize]);
        if im.kind != NodeKind::NODE_IMPORT {
            continue;
        }
        let d = im.as_import();
        let q = if d.alias != NODE_NONE {
            d.alias
        } else {
            a.list(d.path)[(d.path.len - 1) as usize]
        };
        if name_str(p, mi, q) == name {
            return true;
        }
    }
    return false;
}

const TOK_KEYWORD: i32 = 11;

fn word_tok(src: str, at: u32, w: str, out: &mut Vector<Tok>) {
    let s = at as usize;
    let e = s + w.len();
    if e > src.len() || src.slice(s, e) != w || s > 0 && ltext::ident_byte(src[s - 1]) || e < src.len() && ltext::ident_byte(
        src[e],
    ) {
        return;
    }
    tok_push(out, at, e as u32, TOK_KEYWORD, 0);
}

fn spec_clause_words(a: &Ast, src: str, out: &mut Vector<Tok>) {
    let cs = &a.contracts;
    for c in 0..cs.len() {
        let r = *cs.at(c);
        if r.kind == CT_GHOST {
            word_tok(src, r.at, "ghost", out);
        } else if r.kind == CT_PANICS {
            word_tok(src, r.at, "panics", out);
        } else if r.kind == CT_CALC {
            word_tok(src, r.at, "calc", out);
        } else if r.kind <= CT_ASSERT || r.kind == CT_TYPE_INVARIANT {
            word_tok(src, r.at, contract_word(r.kind), out);
        }
        if r.kind == CT_ASSERT && r.owner != NODE_NONE && a.valid(r.owner) {
            let mut k = a.at_const(r.owner).span.start as usize;
            while k > r.at as usize && (src[k - 1] == b' ' || src[k - 1] == b'\t' || is_eol(src[k - 1])) {
                k -= 1;
            }
            if k >= 2 {
                word_tok(src, (k - 2) as u32, "by", out);
            }
        }
    }
}

fn spec_node_word(a: &Ast, src: str, i: NodeId, out: &mut Vector<Tok>) {
    let n = a.at_const(i);
    if n.kind == NodeKind::NODE_FUNCTION {
        let f = a.ext(i).function;
        if f.is_spec() {
            word_tok(src, n.span.start, "spec", out);
        } else if f.is_lemma() {
            word_tok(src, n.span.start, "lemma", out);
        }
    } else if n.kind == NodeKind::NODE_FORALL {
        word_tok(src, n.span.start, "forall", out);
    } else if n.kind == NodeKind::NODE_EXISTS {
        word_tok(src, n.span.start, "exists", out);
    } else if n.kind == NodeKind::NODE_OLD {
        word_tok(src, n.span.start, "old", out);
    } else if n.kind == NodeKind::NODE_INLINE_FOR {
        word_tok(src, n.span.start, "inline", out);
    } else if n.kind == NodeKind::NODE_PARALLEL_FOR {
        word_tok(src, n.span.start, "parallel", out);
    } else if n.kind == NodeKind::NODE_PATTERN_TYPE {
        let mut k = a.at_const(n.as_data.pattern_type.base).span.end as usize;
        while k < src.len() && (src[k] == b' ' || src[k] == b'\t' || is_eol(src[k])) {
            k += 1;
        }
        word_tok(src, k as u32, "is", out);
    }
}

const fn one_word(src: str, t: &Tok) bool {
    for k in t.start as usize..t.end as usize {
        if !ltext::ident_byte(src[k]) && src[k] < 0x80 {
            return false;
        }
    }
    return true;
}

fn tok_push(out: &mut Vector<Tok>, start: u32, end: u32, ty: i32, mods: u32) {
    if ty < 0 || start >= end {
        return;
    }
    out.push(Tok { start: start, end: end, ty: ty, mods: mods });
}

const fn tok_cmp(a: &Tok, b: &Tok) i32 {
    if a.start != b.start {
        return a.start.cmp(&b.start);
    }
    if a.end != b.end {
        return a.end.cmp(&b.end);
    }
    if a.ty == TOK_KEYWORD != (b.ty == TOK_KEYWORD) {
        return pick(a.ty == TOK_KEYWORD, -1, 1);
    }
    if a.mods != b.mods {
        return b.mods.cmp(&a.mods);
    }
    return a.ty.cmp(&b.ty);
}

const fn is_synthetic_let(a: &Ast, id: NodeId) bool {
    let nd = a.at_const(id);
    if nd.kind != NodeKind::NODE_LET {
        return false;
    }
    let ls = nd.as_let();
    return ls.name != NODE_NONE && a.at_const(ls.name).span.start <= nd.span.start;
}

pub(package) fn semantic_tokens(p: &loader::Package, mi: usize) Vector<Tok> {
    let a = mod_ast(p, mi);
    let src = p.source_of(mi);
    let par_range = p.sugar_item(loader::SugarItem::SI_PAR_RANGE);
    let mut out = Vector::<Tok>::new();
    let mut mc = MethodCache { mods: Vector::<u32>::new(), sets: Vector::<Vector<NodeId>>::new() };
    let nn = a.nnodes();
    for i0 in 1..nn {
        let i = a.nth_id(i0);
        let d = a.resolution_def(i);
        if d.node == NODE_NONE || d.module as usize >= p.modules.len() {
            continue;
        }
        let sp = ref_span(a, i);
        if sp.start < sp.end && sp.end as usize <= src.len() {
            let w = src.slice(sp.start as usize, sp.end as usize);
            if d.node == par_range.node && d.module == par_range.module && w == "parallel" || w == "launch" || w == "select" {
                tok_push(&mut out, sp.start, sp.end, TOK_KEYWORD, 0);
                continue;
            }
        }
        let mut mods: u32 = 0;
        let da = mod_ast(p, d.module as usize);
        if is_sugar_shim(p, d, src, sp) {
            if sp.start < sp.end && sp.end as usize <= src.len() {
                let w = src.slice(sp.start as usize, sp.end as usize);
                if w == "M" || w == "print" || w == "println" || w == "eprint" || w == "eprintln" || w == "format" || w == "panic" {
                    tok_push(&mut out, sp.start, sp.end, 9, 0);
                }
            }
            continue;
        }
        let dk = da.at_const(d.node).kind;
        if dk == NodeKind::NODE_CONST {
            mods = 2;
        }
        tok_push(&mut out, sp.start, sp.end, token_type_of(p, d, &mut mc), mods);
        qualifier_tokens(p, a, mi, i, &mut out);
    }
    let n = a.nnodes();
    spec_clause_words(a, src, &mut out);
    for i0 in 1..n {
        let i = a.nth_id(i0);
        spec_node_word(a, src, i, &mut out);
        let k = a.at_const(i).kind;
        if k == NodeKind::NODE_IMPORT {
            let im = a.at_const(i).as_import();
            let plen = im.path.len as usize;
            for pk in 0..plen {
                let seg = a.list(im.path)[pk];
                let sp = a.at_const(seg).span;
                let mods: u32 = if im.alias == NODE_NONE && !im.glob && pk + 1 == plen {
                    1
                } else {
                    0
                };
                tok_push(&mut out, sp.start, sp.end, 0, mods);
            }
            if im.alias != NODE_NONE && a.at_const(im.alias).kind == NodeKind::NODE_IDENTIFIER {
                let sp = a.at_const(im.alias).span;
                tok_push(&mut out, sp.start, sp.end, 0, 1);
            }
            continue;
        }
        if k == NodeKind::NODE_FOR || k == NodeKind::NODE_INLINE_FOR || k == NodeKind::NODE_PARALLEL_FOR || k == NodeKind::NODE_FORALL || k == NodeKind::NODE_EXISTS {
            let b = a.ext(i).for_stmt.binding;
            if a.at_const(b).kind == NodeKind::NODE_IDENTIFIER {
                let bs = a.at_const(b).span;
                tok_push(&mut out, bs.start, bs.end, 7, 1);
            }
        }
        let bn = binding_name(a, i);
        if bn != NODE_NONE {
            let bs = a.at_const(bn).span;
            tok_push(&mut out, bs.start, bs.end, 7, 1);
            continue;
        }
        if is_synthetic_let(a, i) {
            continue;
        }
        let nm = decl_name(a, i);
        if nm == NODE_NONE || nm == i {
            continue;
        }
        let sp = a.at_const(nm).span;
        let mut mods: u32 = 1;
        if a.at_const(i).kind == NodeKind::NODE_CONST {
            mods = 3;
        }
        tok_push(&mut out, sp.start, sp.end, token_type_of(p, DefId { module: mi as ModuleId, node: i }, &mut mc), mods);
    }
    out.sort_by(tok_cmp);
    let mut w: usize = 0;
    for i in 0..out.len() {
        if w != 0 && out.at(w - 1).start == out.at(i).start && out.at(w - 1).end == out.at(i).end || !one_word(
            src,
            out.at(i),
        ) {
            continue;
        }
        let t = *out.at(i);
        out.set(w, t);
        w += 1;
    }
    out.truncate(w);
    return out;
}

/// Single LSP completion candidate carrying display `label`, LSP `CompletionItemKind` `kind`, and `detail`.
pub(package) struct CompItem {
    pub(package) label: String,
    pub(package) kind: i32,
    pub(package) detail: String,
}

pub(package) fn first_offers(items: &Vector<CompItem>) Vector<bool> {
    let mut order = Vector::<u32>::new();
    order.reserve(items.len());
    for i in 0..items.len() {
        order.push(i as u32);
    }
    order.sort_by(
        fn(x: &u32, y: &u32) i32 {
            let c = items.at((*x) as usize).label.cmp(&items.at((*y) as usize).label);
            if c != 0 {
                return c;
            }
            return x.cmp(y);
        },
    );
    let mut first = Vector::<bool>::new();
    first.resize_default(items.len());
    for k in 0..order.len() {
        let i = (*order.at(k)) as usize;
        if k == 0 || items.at((*order.at(k - 1)) as usize).label.as_str() != items.at(i).label.as_str() {
            first.set(i, true);
        }
    }
    return first;
}

fn comp_push(out: &mut Vector<CompItem>, label: str, kind: i32, detail: String) {
    if label.len() == 0 {
        return;
    }
    out.push(CompItem { label: String::from_str(label), kind: kind, detail: detail });
}

const fn name_str(p: &loader::Package, m: usize, name_node: NodeId) str {
    if name_node == NODE_NONE {
        return "";
    }
    let a = mod_ast(p, m);
    let k = a.at_const(name_node).kind;
    if k == NodeKind::NODE_PATTERN_NAME {
        return name_str(p, m, a.at_const(name_node).as_data.pattern.name);
    }
    if k != NodeKind::NODE_IDENTIFIER {
        return "";
    }
    let sp = a.at_const(name_node).as_data.name.text;
    let src = p.source_of(m);
    if sp.start > sp.end || sp.end as usize > src.len() {
        return "";
    }
    return src.slice(sp.start as usize, sp.end as usize);
}

const fn seen(p: &loader::Package, req: usize, m: usize, v: u8) bool {
    return req == m || v >= VIS_MODULE && p.vis_ok(req as u32, m as ModuleId, v);
}

const fn item_vis(a: &Ast, id: NodeId) u8 {
    let n = a.at_const(id);
    return switch n.kind {
        NODE_FUNCTION => a.ext(id).function.vis,
        NODE_STRUCT | NODE_ENUM => a.ext(id).aggregate.vis,
        NODE_CONST => n.as_data.const_def.vis,
        NODE_TYPE_ALIAS => n.as_data.type_alias.vis,
        NODE_INTERFACE => a.ext(id).interface_def.vis,
        _ => VIS_PRIVATE,
    };
}

fn make_scratch_ast(a: &Ast) Ast {
    let mut scratch = Ast::new(0);
    scratch.module = 0xFFFF;
    scratch.gt = a.gt;
    let nty = a.pool.len();
    for i in 0..nty {
        let _ = scratch.pool.insert_ty(*a.pool.at(i));
    }
    let nin = a.pool.ninst();
    for i in 0..nin {
        let _ = scratch.pool.insert_inst(a.pool.instance(i));
    }
    let ncl = a.pool.nclin();
    for i in 0..ncl {
        scratch.pool.clins.push(*a.pool.const_lin_at(i));
    }
    scratch.pool.simd = a.pool.simd;
    scratch.pool.mask = a.pool.mask;
    return scratch;
}

fn comp_gen_fields(p: &loader::Package, req_mod: usize, a: &Ast, ty: TypeId, out: &mut Vector<CompItem>) {
    let mut scratch = make_scratch_ast(a);
    let p_ptr = ptr::cast_mut(p);
    let mut checker = tc::TypeChecker::new(&mut scratch, "", p_ptr);
    let gi = checker.tc_gen_expand(ty, tok::Span::empty(), false);
    if gi < 0 || !checker.gen_infos[gi as usize].ok {
        return;
    }
    let src = p.source_of(req_mod);
    let nf = checker.gen_infos[gi as usize].fields.len();
    for i in 0..nf {
        let gf = checker.gen_infos[gi as usize].fields.at(i);
        if !seen(p, req_mod, gf.tmpl_mod as usize, gf.tmpl_vis) {
            continue;
        }
        if gf.src_node != NODE_NONE && !seen(p, req_mod, gf.src_mod as usize, gf.src_vis) {
            continue;
        }
        let mut tbuf = String::new();
        lsp_render_type(p, &scratch, src, gf.ty, &mut tbuf);
        let detail = format("{}: {}", gf.name.as_str(), tbuf.as_str());
        comp_push(out, &gf.name, 5, detail);
    }
}

fn comp_gen_ext_methods(p: &loader::Package, req_mod: usize, a: &Ast, ty: TypeId, out: &mut Vector<CompItem>) {
    if !p.has_gen_syntax || ty == TYPE_NONE {
        return;
    }
    let mut scratch = make_scratch_ast(a);
    let p_ptr = ptr::cast_mut(p);
    let mut checker = tc::TypeChecker::new(&mut scratch, "", p_ptr);
    let gi = checker.tc_gen_ext_expand(ty, tok::Span::empty(), false);
    if gi < 0 {
        return;
    }
    let src = p.source_of(req_mod);
    let nm = checker.gen_ext_infos[gi as usize].methods.len();
    for i in 0..nm {
        let gm = checker.gen_ext_infos[gi as usize].methods.at(i);
        if !gm.has_self || !seen(p, req_mod, gm.ext_mod as usize, gm.vis) {
            continue;
        }
        let mut rbuf = String::new();
        lsp_render_type(p, &scratch, src, gm.ret_ty, &mut rbuf);
        let detail = format("fn {}(...) {}", gm.name.as_str(), rbuf.as_str());
        comp_push(out, &gm.name, 2, detail);
    }
}

fn comp_soa_fields(p: &loader::Package, req_mod: usize, a: &Ast, elem_ty: TypeId, out: &mut Vector<CompItem>) {
    if elem_ty == TYPE_NONE {
        return;
    }
    let ey = *a.type_at(elem_ty);
    let mut dm: usize = 0;
    let mut dn = NODE_NONE;
    if ey.kind == TypeKind::TYPE_STRUCT {
        dm = ey.module as usize;
        dn = ey.as_data.decl;
    } else if ey.kind == TypeKind::TYPE_INSTANCE {
        let it = *a.instance(ey.as_data.inst);
        dm = it.module as usize;
        dn = it.decl;
    } else {
        return;
    }
    let da = mod_ast(p, dm);
    if da.at_const(dn).kind != NodeKind::NODE_STRUCT || da.ext_agg(dn).is_union {
        return;
    }
    let src = p.source_of(dm);
    let members = da.ext(dn).aggregate.members;
    for i in 0..members.len {
        let mid = da.list(members)[i as usize];
        if da.at_const(mid).kind != NodeKind::NODE_FIELD {
            continue;
        }
        let fd = da.at_const(mid).as_data.field;
        if !seen(p, req_mod, dm, fd.vis) {
            continue;
        }
        if da.at_const(fd.name).kind != NodeKind::NODE_IDENTIFIER {
            continue;
        }
        let nm = String::from_str(name_str(p, dm, fd.name));
        let mut tbuf = String::new();
        let ft = da.type_of(mid);
        if ft != TYPE_NONE {
            lsp_render_type(p, da, src, ft, &mut tbuf);
        }
        let detail = if tbuf.len() != 0 {
            format("{}: []{}", nm.as_str(), tbuf.as_str())
        } else {
            format("{}: []_", nm.as_str())
        };
        comp_push(out, &nm, 5, detail);
    }
}

fn comp_aggregate(p: &loader::Package, dm: usize, dn: NodeId, req_mod: usize, out: &mut Vector<CompItem>) {
    let da = mod_ast(p, dm);
    let n = da.at_const(dn);
    if n.kind == NodeKind::NODE_STRUCT || n.kind == NodeKind::NODE_ENUM {
        let ms = da.ext(dn).aggregate.members;
        for i in 0..ms.len {
            let mid = da.list(ms)[i as usize];
            let mk = da.at_const(mid).kind;
            if mk == NodeKind::NODE_FIELD {
                let fnm = da.at_const(mid).as_data.field.name;
                if da.at_const(fnm).kind == NodeKind::NODE_FIELD_NAME {
                    continue;
                }
                if !seen(p, req_mod, dm, da.at_const(mid).as_data.field.vis) {
                    continue;
                }
                let d = decl_signature(p, DefId { module: dm as ModuleId, node: mid });
                comp_push(out, name_str(p, dm, fnm), 5, d);
            }
        }
    }
    let exts = matching_extends(p, DefId { module: dm as ModuleId, node: dn }, false);
    for ei in 0..exts.len() {
        let ed = exts[ei];
        let mm = ed.module as usize;
        let am = mod_ast(p, mm);
        let eis = am.ext(ed.node).extend_def.items;
        for k in 0..eis.len {
            let fid = am.list(eis)[k as usize];
            if am.at_const(fid).kind != NodeKind::NODE_FUNCTION {
                continue;
            }
            if !seen(p, req_mod, mm, am.ext(fid).function.vis) {
                continue;
            }
            let sig = decl_signature(p, DefId { module: mm as ModuleId, node: fid });
            comp_push(out, name_str(p, mm, am.ext_name(fid)), 2, sig);
        }
    }
}

const fn public_item_name(p: &loader::Package, req: usize, mm: usize, iid: NodeId) str {
    let n = mod_ast(p, mm).at_const(iid);
    let v = item_vis(mod_ast(p, mm), iid);
    if v < VIS_MODULE || !seen(p, req, mm, v) {
        return "";
    }
    return switch n.kind {
        NODE_FUNCTION => name_str(p, mm, mod_ast(p, mm).ext_name(iid)),
        NODE_STRUCT | NODE_ENUM => name_str(p, mm, mod_ast(p, mm).ext_name(iid)),
        NODE_CONST => name_str(p, mm, n.as_data.const_def.name),
        NODE_TYPE_ALIAS => name_str(p, mm, n.as_data.type_alias.name),
        _ => name_str(p, mm, mod_ast(p, mm).ext_name(iid)),
    };
}

fn comp_module_publics(p: &loader::Package, req: usize, mm: usize, out: &mut Vector<CompItem>) {
    let am = mod_ast(p, mm);
    if !p.modules.at(mm).has_ast {
        return;
    }
    let items = am.at_const(am.root).as_data.program.items;
    for i in 0..items.len {
        let iid = am.list(items)[i as usize];
        if p.is_gen_synth(mm as ModuleId, iid) {
            continue;
        }
        let n = am.at_const(iid);
        let v = item_vis(am, iid);
        if v < VIS_MODULE || !seen(p, req, mm, v) {
            continue;
        }
        if n.kind == NodeKind::NODE_FUNCTION {
            comp_push(
                out,
                name_str(p, mm, am.ext_name(iid)),
                3,
                decl_signature(p, DefId { module: mm as ModuleId, node: iid }),
            );
        } else if n.kind == NodeKind::NODE_STRUCT || n.kind == NodeKind::NODE_ENUM {
            let mut kind = 22;
            if n.kind == NodeKind::NODE_ENUM {
                kind = 13;
            }
            comp_push(out, name_str(p, mm, am.ext_name(iid)), kind, String::new());
        } else if n.kind == NodeKind::NODE_CONST {
            comp_push(
                out,
                name_str(p, mm, n.as_data.const_def.name),
                21,
                decl_signature(p, DefId { module: mm as ModuleId, node: iid }),
            );
        } else if n.kind == NodeKind::NODE_TYPE_ALIAS {
            comp_push(out, name_str(p, mm, n.as_data.type_alias.name), 7, String::new());
        } else if n.kind == NodeKind::NODE_INTERFACE {
            comp_push(out, name_str(p, mm, am.ext_name(iid)), 8, String::new());
        }
    }
}

pub(package) fn complete_member(p: &loader::Package, mi: usize, off: u32) Vector<CompItem> {
    let mut out = Vector::<CompItem>::new();
    let a = mod_ast(p, mi);
    let mut mem: NodeId = NODE_NONE;
    let n = a.nnodes();
    for i0 in 1..n {
        let i = a.nth_id(i0);
        if a.at_const(i).kind != NodeKind::NODE_MEMBER {
            continue;
        }
        let mn = a.at_const(i).as_data.member.member;
        if mn == NODE_NONE {
            continue;
        }
        let sp = a.at_const(mn).span;
        if sp.start <= off && off < sp.end {
            mem = i;
            break;
        }
    }
    if mem == NODE_NONE {
        return out;
    }
    let mo = a.at_const(mem).as_data.member.object;
    if a.valid(mo) {
        let od = a.resolution_def(mo);
        if od.node != NODE_NONE && od.module as usize < p.modules.len() {
            let oa = mod_ast(p, od.module as usize);
            let ok = oa.at_const(od.node).kind;
            if ok == NodeKind::NODE_STRUCT && a.at_const(mem).as_member().path && p.modules.at(od.module as usize).prelude && name_str(
                p,
                od.module as usize,
                oa.ext_name(od.node),
            ) == "Reflect" {
                let ins: []AttrDoc = REFLECT_INTRINSICS;
                for k in 0..ins.len() {
                    let r = ins.at(k);
                    comp_push(&mut out, r.name, 3, String::from_str(r.sig));
                }
                return out;
            }
            if ok == NodeKind::NODE_ENUM {
                let ms = oa.ext(od.node).aggregate.members;
                for i in 0..ms.len {
                    let vid = oa.list(ms)[i as usize];
                    if oa.at_const(vid).kind == NodeKind::NODE_VARIANT {
                        comp_push(
                            &mut out,
                            name_str(p, od.module as usize, oa.at_const(vid).as_data.variant.name),
                            20,
                            String::new(),
                        );
                    }
                }
                comp_aggregate(p, od.module as usize, od.node, mi, &mut out);
                return out;
            }
            if ok == NodeKind::NODE_IMPORT {
                let parts = oa.at_const(od.node).as_data.import_decl.path;
                let mut mp = String::new();
                for i in 0..parts.len {
                    if i != 0 {
                        mp.push_str("::");
                    }
                    mp.push_str(name_str(p, od.module as usize, oa.list(parts)[i as usize]));
                }
                let mid = p.find_in(od.module, &mp);
                if mid >= 0 {
                    comp_module_publics(p, mi, mid as usize, &mut out);
                }
                return out;
            }
        }
    }
    if !a.valid(mo) {
        return out;
    }
    let mut t = a.type_of(mo);
    let mut guard = 0;
    while t != TYPE_NONE && guard < 8 {
        let remapped = p.gen_ty_of(t);
        if remapped != TYPE_NONE {
            t = remapped;
        }
        let y = *a.type_at(t);
        if y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_POINTER {
            t = y.as_data.elem;
            guard += 1;
            continue;
        }
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            if y.kind == TypeKind::TYPE_STRUCT && mod_ast(p, y.module as usize).ext_agg(y.as_data.decl).is_generative {
                comp_gen_fields(p, mi, a, t, &mut out);
            }
            comp_gen_ext_methods(p, mi, a, t, &mut out);
            comp_aggregate(p, y.module as usize, y.as_data.decl, mi, &mut out);
        } else if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *a.instance(y.as_data.inst);
            if mod_ast(p, it.module as usize).at_const(it.decl).kind == NodeKind::NODE_STRUCT && mod_ast(
                p,
                it.module as usize,
            ).ext_agg(it.decl).is_generative {
                comp_gen_fields(p, mi, a, t, &mut out);
            }
            comp_gen_ext_methods(p, mi, a, t, &mut out);
            let sk = p.soa_kind(it.module, it.decl);
            if (sk == loader::SOA_DYN || sk == loader::SOA_SLICE || sk == loader::SOA_SLICE_MUT) && it.n >= 1 {
                comp_soa_fields(p, mi, a, it.args[0], &mut out);
            }
            comp_aggregate(p, it.module as usize, it.decl, mi, &mut out);
        }
        break;
    }
    return out;
}

pub(package) fn complete_keywords() Vector<CompItem> {
    let mut out = Vector::<CompItem>::new();
    let kws = "as by do fn if in is asm dyn for let mut new old pub case else enum loop move null self Self spec true type break const defer false ghost lemma union where while assert exists extend extern forall import inline launch panics return select static struct switch sizeof unsafe alignof ensures va_arg va_end continue parallel requires va_start decreases interface invariant static_assert";
    let mut it = kws.split(" ");
    loop {
        let w = it.next();
        if w.is_none() {
            break;
        }
        comp_push(&mut out, w.unwrap(), 14, String::new());
    }
    for b in 0..BuiltinType::BT_COUNT as i32 {
        comp_push(&mut out, bt_name(b as BuiltinType), 14, String::new());
    }
    return out;
}

pub(package) fn item_at(p: &loader::Package, mi: usize, off: u32) bool {
    let a = mod_ast(p, mi);
    let items = a.at_const(a.root).as_data.program.items;
    for i in 0..items.len {
        let sp = a.at_const(a.list(items)[i as usize]).span;
        if sp.start <= off && off <= sp.end {
            return true;
        }
    }
    return false;
}

pub(package) fn complete_general(p: &loader::Package, mi: usize, off: u32) Vector<CompItem> {
    let mut out = complete_keywords();
    let a = mod_ast(p, mi);
    if p.modules.at(mi).has_ast {
        let items = a.at_const(a.root).as_data.program.items;
        for i in 0..items.len {
            let iid = a.list(items)[i as usize];
            let n = a.at_const(iid);
            if n.kind == NodeKind::NODE_FUNCTION {
                comp_push(
                    &mut out,
                    name_str(p, mi, a.ext_name(iid)),
                    3,
                    decl_signature(p, DefId { module: mi as ModuleId, node: iid }),
                );
            } else if n.kind == NodeKind::NODE_STRUCT || n.kind == NodeKind::NODE_ENUM {
                let mut kind = 22;
                if n.kind == NodeKind::NODE_ENUM {
                    kind = 13;
                }
                comp_push(&mut out, name_str(p, mi, a.ext_name(iid)), kind, String::new());
            } else if n.kind == NodeKind::NODE_CONST {
                comp_push(&mut out, name_str(p, mi, n.as_data.const_def.name), 21, String::new());
            } else if n.kind == NodeKind::NODE_TYPE_ALIAS {
                comp_push(&mut out, name_str(p, mi, n.as_data.type_alias.name), 7, String::new());
            } else if n.kind == NodeKind::NODE_INTERFACE {
                comp_push(&mut out, name_str(p, mi, a.ext_name(iid)), 8, String::new());
            } else if n.kind == NodeKind::NODE_IMPORT {
                let alias = n.as_data.import_decl.alias;
                let parts = n.as_data.import_decl.path;
                let mut nm = alias;
                if nm == NODE_NONE && parts.len > 0 {
                    nm = a.list(parts)[(parts.len - 1) as usize];
                }
                if nm != NODE_NONE {
                    comp_push(&mut out, name_str(p, mi, nm), 9, String::new());
                }
            }
        }
        let nn0 = a.nnodes();
        for i0 in 1..nn0 {
            let i = a.nth_id(i0);
            let nd = a.at_const(i);
            if nd.span.start > off || off > nd.span.end {
                continue;
            }
            let gs = decl_generics(a, i);
            for k in 0..gs.len {
                comp_push(
                    &mut out,
                    name_str(p, mi, a.ext(a.list(gs)[k as usize]).generic_param.name),
                    25,
                    String::new(),
                );
            }
        }
        let nn = a.nnodes();
        let mut fnode: NodeId = NODE_NONE;
        let mut flen: u32 = 0xFFFFFFFF;
        for i0 in 1..nn {
            let i = a.nth_id(i0);
            let nd = a.at_const(i);
            if nd.kind == NodeKind::NODE_FUNCTION && nd.span.start <= off && off < nd.span.end && nd.span.end - nd.span.start < flen {
                fnode = i;
                flen = nd.span.end - nd.span.start;
            }
        }
        if fnode != NODE_NONE {
            let ps = a.ext(fnode).function.params;
            for i in 0..ps.len {
                let pid = a.list(ps)[i as usize];
                let nm = a.at_const(pid).as_data.parameter.name;
                if nm != NODE_NONE {
                    comp_push(&mut out, name_str(p, mi, nm), 6, String::new());
                }
            }
            let fsp = a.at_const(fnode).span;
            for i0 in 1..nn {
                let i = a.nth_id(i0);
                let nd = a.at_const(i);
                if nd.span.start < fsp.start || nd.span.end > fsp.end {
                    continue;
                }
                if nd.kind == NodeKind::NODE_LET && nd.as_data.let_stmt.name != NODE_NONE {
                    if nd.span.start < off && binder_scope_has(a, nd.span.start, off) {
                        comp_push(&mut out, name_str(p, mi, nd.as_data.let_stmt.name), 6, String::new());
                    }
                } else if nd.kind == NodeKind::NODE_PATTERN_NAME {
                    if pattern_scope_has(a, i, off) {
                        comp_push(&mut out, name_str(p, mi, i), 6, String::new());
                    }
                } else if nd.kind == NodeKind::NODE_CLOSURE {
                    if nd.span.start <= off && off < nd.span.end {
                        let cps = a.ext(i).closure.params;
                        for k in 0..cps.len {
                            let pid = a.list(cps)[k as usize];
                            if a.at_const(pid).kind == NodeKind::NODE_PARAMETER {
                                let nm = a.at_const(pid).as_data.parameter.name;
                                if nm != NODE_NONE {
                                    comp_push(&mut out, name_str(p, mi, nm), 6, String::new());
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    for mm in 0..p.modules.len() {
        if p.modules.at(mm).prelude {
            comp_module_publics(p, mi, mm, &mut out);
        }
    }
    return out;
}

fn binder_scope_has(a: &Ast, decl_start: u32, off: u32) bool {
    let mut best: u32 = 0xFFFFFFFF;
    let mut bs: u32 = 0;
    let mut be: u32 = 0;
    let n = a.nnodes();
    for i0 in 1..n {
        let i = a.nth_id(i0);
        if a.at_const(i).kind != NodeKind::NODE_BLOCK {
            continue;
        }
        let sp = a.at_const(i).span;
        if sp.start <= decl_start && decl_start < sp.end && sp.end - sp.start < best {
            best = sp.end - sp.start;
            bs = sp.start;
            be = sp.end;
        }
    }
    if best == 0xFFFFFFFF {
        return false;
    }
    return bs <= off && off < be;
}

fn pattern_scope_has(a: &Ast, pid: NodeId, off: u32) bool {
    let psp = a.at_const(pid).span;
    let mut best: u32 = 0xFFFFFFFF;
    let mut owner: NodeId = NODE_NONE;
    let n = a.nnodes();
    for i0 in 1..n {
        let i = a.nth_id(i0);
        let k = a.at_const(i).kind;
        let scoped = k == NodeKind::NODE_MATCH_ARM || k == NodeKind::NODE_FOR || k == NodeKind::NODE_INLINE_FOR || k == NodeKind::NODE_PARALLEL_FOR || k == NodeKind::NODE_CLOSURE;
        if !scoped {
            continue;
        }
        let sp = a.at_const(i).span;
        if sp.start <= psp.start && psp.end <= sp.end && sp.end - sp.start < best {
            best = sp.end - sp.start;
            owner = i;
        }
    }
    if owner != NODE_NONE {
        let sp = a.at_const(owner).span;
        return sp.start <= off && off < sp.end;
    }
    return psp.start < off && binder_scope_has(a, psp.start, off);
}

pub(package) fn complete_attributes() Vector<CompItem> {
    let mut out = Vector::<CompItem>::new();
    let mut names = Vector::<String>::new();
    par::known_attributes(&mut names);
    for i in 0..names.len() {
        comp_push(&mut out, names.at(i).as_str(), 14, String::from_str("attribute"));
    }
    return out;
}

pub(package) fn complete_custom_attributes(p: &loader::Package, mi: usize, out: &mut Vector<CompItem>) {
    if !p.modules.at(mi).has_ast {
        return;
    }
    let a = mod_ast(p, mi);
    let items = a.at_const(a.root).as_data.program.items;
    for i in 0..items.len {
        let iid = a.list(items)[i as usize];
        if a.at_const(iid).kind == NodeKind::NODE_STRUCT && a.attr_of(iid, AttrKind::ATTR_ATTRIBUTE) != null {
            comp_push(out, name_str(p, mi, a.ext_name(iid)), 23, String::from_str("custom attribute"));
        }
    }
    let visible = visible_modules(p, mi, a, items);
    for mm in 0..p.modules.len() {
        if mm == mi || !p.modules.at(mm).has_ast || !visible[mm] {
            continue;
        }
        let am = mod_ast(p, mm);
        let its = am.at_const(am.root).as_data.program.items;
        for i in 0..its.len {
            let iid = am.list(its)[i as usize];
            if am.at_const(iid).kind == NodeKind::NODE_STRUCT && am.attr_of(iid, AttrKind::ATTR_ATTRIBUTE) != null && seen(
                p,
                mi,
                mm,
                item_vis(am, iid),
            ) {
                comp_push(out, name_str(p, mm, am.ext_name(iid)), 23, String::from_str("custom attribute"));
            }
        }
    }
}

pub(package) fn complete_attribute_schema_args() Vector<CompItem> {
    let mut out = Vector::<CompItem>::new();
    comp_push(&mut out, "targets", 5, String::from_str("targets = [...]"));
    comp_push(&mut out, "repeatable", 5, String::from_str("repeatable = true|false"));
    let tgts: [str<'static>; 12] = [
        "Struct",
        "Enum",
        "Union",
        "Field",
        "Variant",
        "Fn",
        "Method",
        "Extend",
        "Interface",
        "Const",
        "Static",
        "All",
    ];
    for i in 0..12 {
        comp_push(&mut out, tgts[i], 20, String::from_str("attribute target"));
    }
    return out;
}

pub(package) fn complete_platform_args() Vector<CompItem> {
    let mut out = Vector::<CompItem>::new();
    let names = tgt::axis_names(false);
    for i in 0..names.len() {
        comp_push(&mut out, names[i], 14, String::from_str("platform"));
    }
    return out;
}

pub(package) fn complete_arch_args() Vector<CompItem> {
    let mut out = Vector::<CompItem>::new();
    let names = tgt::axis_names(true);
    for i in 0..names.len() {
        comp_push(&mut out, names[i], 14, String::from_str("architecture"));
    }
    return out;
}

fn visible_modules(p: &loader::Package, mi: usize, a: &Ast, items: NodeList) Vector<bool> {
    let mut visible = Vector::<bool>::new();
    visible.resize_default(p.modules.len());
    for mm in 0..p.modules.len() {
        if p.modules.at(mm).prelude {
            visible[mm] = true;
        }
    }
    for i in 0..items.len {
        let iid = a.list(items)[i as usize];
        if a.at_const(iid).kind != NodeKind::NODE_IMPORT {
            continue;
        }
        let path = loader::join_parts(a, p.source_of(mi), a.at_const(iid).as_data.import_decl.path, "::");
        let target = p.find_in(mi as ModuleId, &path);
        if target >= 0 {
            visible[target as usize] = true;
        }
    }
    return visible;
}

pub(package) fn complete_interfaces(p: &loader::Package, mi: usize) Vector<CompItem> {
    let mut out = Vector::<CompItem>::new();
    if !p.modules.at(mi).has_ast {
        return out;
    }
    let a = mod_ast(p, mi);
    let items = a.at_const(a.root).as_data.program.items;
    for i in 0..items.len {
        let iid = a.list(items)[i as usize];
        if a.at_const(iid).kind == NodeKind::NODE_INTERFACE {
            comp_push(&mut out, name_str(p, mi, a.ext_name(iid)), 8, String::new());
        }
    }
    let visible = visible_modules(p, mi, a, items);
    for mm in 0..p.modules.len() {
        if mm == mi || !p.modules.at(mm).has_ast || !visible[mm] {
            continue;
        }
        let am = mod_ast(p, mm);
        let its = am.at_const(am.root).as_data.program.items;
        for i in 0..its.len {
            let iid = am.list(its)[i as usize];
            if am.at_const(iid).kind == NodeKind::NODE_INTERFACE && seen(p, mi, mm, item_vis(am, iid)) {
                comp_push(&mut out, name_str(p, mm, am.ext_name(iid)), 8, String::new());
            }
        }
    }
    return out;
}

fn scan_import_tree(dir: str, prefix: str, parent_seg: str, skip_top: bool, depth: u32, out: &mut Vector<String>) {
    if dir.len() == 0 || depth > 12 {
        return;
    }
    let opened = pfs::read_dir(dir);
    if opened.is_err() {
        return;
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
    let mut has_spc = false;
    for i in 0..names.len() {
        let nm = names.at(i).as_str();
        let mut child = String::with_capacity(dir.len() + 1 + nm.len());
        child.push_str(dir);
        if !dir.ends_with("/") {
            child.push_byte(b'/');
        }
        child.push_str(nm);
        let is_dir = switch pfs::stat(&child) {
            Ok(md) => md.kind == pfs::FileKind::Dir,
            Err(_) => false,
        };
        if is_dir {
            if skip_top && depth == 0 && (nm == "build" || nm == "target" || nm == "vendor" || nm == "tests" || nm == "bench" || nm == "examples" || nm == "docs" || nm == "node_modules" || nm == "std" || nm == "ffi") {
                continue;
            }
            let mut sub_pfx = String::with_capacity(prefix.len() + nm.len() + 2);
            sub_pfx.push_str(prefix);
            sub_pfx.push_str(nm);
            sub_pfx.push_str("::");
            scan_import_tree(&child, &sub_pfx, nm, skip_top, depth + 1, out);
        } else if nm.len() > 4 && nm.ends_with(".spc") {
            let stem = nm.slice(0, nm.len() - 4);
            if stem == "main" && prefix.len() == 0 {
                continue;
            }
            has_spc = true;
            let mut full = String::with_capacity(prefix.len() + stem.len());
            full.push_str(prefix);
            full.push_str(stem);
            out.push(full);
        }
    }
    if has_spc && parent_seg.len() != 0 && prefix.len() > 2 && prefix.ends_with("::") {
        out.push(String::from_str(prefix.slice(0, prefix.len() - 2)));
    }
}

pub(package) fn complete_import_paths(p: &loader::Package, std_dir: str, import_prefix: str) Vector<CompItem> {
    let mut all = Vector::<String>::new();
    for mm in 0..p.modules.len() {
        let path = p.modules.at(mm).path.as_str();
        if path.len() == 0 || path.starts_with("__std::") || path.starts_with("__") {
            continue;
        }
        all.push(String::from_str(path));
    }
    if std_dir.len() != 0 {
        scan_import_tree(std_dir, "std::", "std", false, 0, &mut all);
        let sr = p.std_root.as_str();
        if sr.len() != 0 {
            let mut ffi_dir = String::with_capacity(sr.len() + 4);
            ffi_dir.push_str(sr);
            if !sr.ends_with("/") {
                ffi_dir.push_byte(b'/');
            }
            ffi_dir.push_str("ffi");
            scan_import_tree(&ffi_dir, "ffi::", "ffi", false, 0, &mut all);
        }
    }
    let rd = p.root_dir.as_str();
    if rd.len() != 0 && rd != std_dir {
        scan_import_tree(rd, "", "", true, 0, &mut all);
    }
    let ad = p.alt_root.as_str();
    if ad.len() != 0 && ad != rd && ad != std_dir {
        scan_import_tree(ad, "", "", true, 0, &mut all);
    }
    all.sort();
    let mut uniq = Vector::<String>::with_capacity(all.len());
    for i in 0..all.len() {
        if uniq.len() == 0 || uniq.at(uniq.len() - 1).as_str() != all.at(i).as_str() {
            uniq.push(all.at(i).clone());
        }
    }

    let mut direct = Vector::<String>::new();
    let mut nested = Vector::<String>::new();
    let mut seen_ns = Map::<String, bool>::new();
    let mut seen_mod = Map::<String, bool>::new();
    for i in 0..uniq.len() {
        let full = uniq.at(i).as_str();
        if import_prefix.len() != 0 && !full.starts_with(import_prefix) {
            continue;
        }
        let tail = full.slice(import_prefix.len(), full.len());
        if tail.len() == 0 {
            continue;
        }
        let sep = tail.find("::");
        if sep >= 0 {
            let head = String::from_str(tail.slice(0, sep as usize));
            if !seen_ns.contains_key(&head) {
                seen_ns.insert(head.clone(), true);
                direct.push(head);
            }
            let ts = String::from_str(tail);
            if !seen_mod.contains_key(&ts) {
                seen_mod.insert(ts.clone(), true);
                nested.push(ts);
            }
        } else {
            let ts = String::from_str(tail);
            seen_mod.insert(ts.clone(), true);
            if !seen_ns.contains_key(&ts) {
                seen_ns.insert(ts.clone(), true);
                direct.push(ts);
            }
        }
    }
    direct.sort();
    nested.sort();

    let mut out = Vector::<CompItem>::with_capacity(direct.len() + nested.len());
    for i in 0..direct.len() {
        let nm = direct.at(i);
        let det = if seen_mod.contains_key(nm) {
            "module"
        } else {
            "namespace"
        };
        comp_push(&mut out, nm.as_str(), 9, String::from_str(det));
    }
    for i in 0..nested.len() {
        comp_push(&mut out, nested.at(i).as_str(), 9, String::from_str("module"));
    }
    return out;
}

pub(package) fn complete_labels(p: &loader::Package, mi: usize, off: u32) Vector<CompItem> {
    let mut out = Vector::<CompItem>::new();
    if !p.modules.at(mi).has_ast {
        return out;
    }
    let a = mod_ast(p, mi);
    let src = p.source_of(mi);
    let n = a.nnodes();
    for i0 in 1..n {
        let i = a.nth_id(i0);
        let nd = a.at_const(i);
        let mut lab = tok::Span::empty();
        if nd.kind == NodeKind::NODE_WHILE {
            lab = nd.as_data.while_stmt.label;
        } else if nd.kind == NodeKind::NODE_FOR || nd.kind == NodeKind::NODE_INLINE_FOR || nd.kind == NodeKind::NODE_PARALLEL_FOR {
            lab = a.ext(i).for_stmt.label;
        } else {
            continue;
        }
        if lab.end <= lab.start || !(nd.span.start <= off && off < nd.span.end) {
            continue;
        }
        if lab.end as usize <= src.len() {
            let mut s = lab.start as usize;
            if src[s] == b'\'' {
                s += 1;
            }
            comp_push(&mut out, src.slice(s, lab.end as usize), 14, String::from_str("label"));
        }
    }
    return out;
}

/// Document outline symbol with full span, identifier selection span, and flat `parent` index (`-1` at root).
pub(package) struct Sym {
    pub(package) name: String,
    pub(package) detail: String,
    pub(package) kind: i32,
    pub(package) start: u32,
    pub(package) end: u32,
    pub(package) sel_start: u32,
    pub(package) sel_end: u32,
    pub(package) parent: i32,
}

fn sym_push(
    p: &loader::Package,
    mi: usize,
    detail: bool,
    out: &mut Vector<Sym>,
    id: NodeId,
    nm: NodeId,
    kind: i32,
    parent: i32,
) i32 {
    let a = mod_ast(p, mi);
    let name = name_str(p, mi, nm);
    if name.len() == 0 {
        return -1;
    }
    let sp = a.at_const(id).span;
    let nsp = a.at_const(nm).span;
    out.push(
        Sym {
            name: String::from_str(name),
            detail: if detail {
                decl_signature(p, DefId { module: mi as ModuleId, node: id })
            } else {
                String::new()
            },
            kind: kind,
            start: sp.start,
            end: sp.end,
            sel_start: nsp.start,
            sel_end: nsp.end,
            parent: parent,
        },
    );
    return out.len() as i32 - 1;
}

pub(package) fn document_symbols(p: &loader::Package, mi: usize, detail: bool) Vector<Sym> {
    let mut out = Vector::<Sym>::new();
    if !p.modules.at(mi).has_ast {
        return out;
    }
    let a = mod_ast(p, mi);
    let src = p.source_of(mi);
    let items = a.at_const(a.root).as_data.program.items;
    for i in 0..items.len {
        let iid = a.list(items)[i as usize];
        let n = a.at_const(iid);
        if n.kind == NodeKind::NODE_FUNCTION {
            sym_push(p, mi, detail, &mut out, iid, a.ext_name(iid), 12, -1);
        } else if n.kind == NodeKind::NODE_STRUCT || n.kind == NodeKind::NODE_ENUM {
            let mut kind = 23;
            if n.kind == NodeKind::NODE_ENUM {
                kind = 10;
            }
            let me = sym_push(p, mi, detail, &mut out, iid, a.ext_name(iid), kind, -1);
            if me >= 0 {
                let ms = a.ext(iid).aggregate.members;
                for k in 0..ms.len {
                    let mid = a.list(ms)[k as usize];
                    let mk = a.at_const(mid).kind;
                    if mk == NodeKind::NODE_FIELD {
                        sym_push(p, mi, detail, &mut out, mid, a.at_const(mid).as_data.field.name, 8, me);
                    } else if mk == NodeKind::NODE_VARIANT {
                        sym_push(p, mi, detail, &mut out, mid, a.at_const(mid).as_data.variant.name, 22, me);
                    }
                }
            }
        } else if n.kind == NodeKind::NODE_INTERFACE {
            let me = sym_push(p, mi, detail, &mut out, iid, a.ext_name(iid), 11, -1);
            if me >= 0 {
                let ms = a.ext(iid).interface_def.items;
                for k in 0..ms.len {
                    let mid = a.list(ms)[k as usize];
                    if a.at_const(mid).kind == NodeKind::NODE_FUNCTION {
                        sym_push(p, mi, detail, &mut out, mid, a.ext_name(mid), 6, me);
                    }
                }
            }
        } else if n.kind == NodeKind::NODE_EXTEND {
            let tgt = a.ext(iid).extend_def.target_type;
            let mut label = String::from_str("extend");
            if tgt != NODE_NONE {
                let tsp = a.at_const(tgt).span;
                if tsp.end as usize <= src.len() && tsp.start < tsp.end {
                    label.push_byte(b' ');
                    label.push_str(src.slice(tsp.start as usize, tsp.end as usize));
                }
            }
            out.push(
                Sym {
                    name: label,
                    detail: String::new(),
                    kind: 3,
                    start: n.span.start,
                    end: n.span.end,
                    sel_start: n.span.start,
                    sel_end: n.span.start + 6,
                    parent: -1,
                },
            );
            let me = out.len() as i32 - 1;
            let ms = a.ext(iid).extend_def.items;
            for k in 0..ms.len {
                let mid = a.list(ms)[k as usize];
                if a.at_const(mid).kind == NodeKind::NODE_FUNCTION {
                    sym_push(p, mi, detail, &mut out, mid, a.ext_name(mid), 6, me);
                }
            }
        } else if n.kind == NodeKind::NODE_CONST {
            sym_push(p, mi, detail, &mut out, iid, n.as_data.const_def.name, 14, -1);
        } else if n.kind == NodeKind::NODE_TYPE_ALIAS {
            sym_push(p, mi, detail, &mut out, iid, n.as_data.type_alias.name, 5, -1);
        }
    }
    return out;
}

/// Workspace-symbol index entry recording a top-level declaration's name, LSP kind, module, and byte span.
pub(package) struct WsSym {
    pub(package) name: String,
    pub(package) kind: i32,
    pub(package) module: u32,
    pub(package) start: u32,
    pub(package) end: u32,
}

pub(package) const fn fuzzy_has(name: str, q: str) bool {
    if q.len() == 0 {
        return true;
    }
    if q.len() > name.len() {
        return false;
    }
    for i in 0..name.len() - q.len() + 1 {
        if ltext::ci_at(name, i, q) {
            return true;
        }
    }
    return false;
}

pub(package) fn workspace_symbols(
    p: &loader::Package,
    query: str,
    cap: usize,
    searched: &Vector<bool>,
    out: &mut Vector<WsSym>,
) {
    for mm in 0..p.modules.len() {
        if out.len() >= cap {
            return;
        }
        if !searched[mm] || !p.modules.at(mm).has_ast {
            continue;
        }
        let syms = document_symbols(p, mm, false);
        for i in 0..syms.len() {
            if out.len() >= cap {
                break;
            }
            let s = syms.at(i);
            if fuzzy_has(&s.name, query) {
                out.push(
                    WsSym { name: s.name.clone(), kind: s.kind, module: mm as u32, start: s.sel_start, end: s.sel_end },
                );
            }
        }
    }
}

/// Active call-site signature help payload listing formatted `params` and the highlighted `active` index.
pub(package) struct SigInfo {
    pub(package) label: String,
    pub(package) params: Vector<String>,
    pub(package) active: i32,
}

const fn decl_generics(a: &Ast, id: NodeId) NodeList {
    let n = a.at_const(id);
    if n.kind == NodeKind::NODE_FUNCTION {
        return a.ext(id).function.generics;
    } else if n.kind == NodeKind::NODE_STRUCT || n.kind == NodeKind::NODE_ENUM {
        return a.ext(id).aggregate.generics;
    } else if n.kind == NodeKind::NODE_INTERFACE {
        return a.ext(id).interface_def.generics;
    } else if n.kind == NodeKind::NODE_TYPE_ALIAS {
        return n.as_data.type_alias.generics;
    } else if n.kind == NodeKind::NODE_EXTEND {
        return a.ext(id).extend_def.generics;
    }
    return NodeList { start: 0, len: 0 };
}

fn generic_decl_named(p: &loader::Package, mi: usize, qual: str, name: str) DefId {
    let a = mod_ast(p, mi);
    let mut mods = Vector::<usize>::new();
    if qual.len() == 0 {
        mods.push(mi);
        for mm in 0..p.modules.len() {
            if mm != mi && p.modules.at(mm).prelude {
                mods.push(mm);
            }
        }
    } else {
        let items = a.at_const(a.root).as_data.program.items;
        for i in 0..items.len {
            let n = a.at_const(a.list(items)[i as usize]);
            if n.kind != NodeKind::NODE_IMPORT || n.as_data.import_decl.path.len == 0 {
                continue;
            }
            let parts = n.as_data.import_decl.path;
            let mut nm = n.as_data.import_decl.alias;
            if nm == NODE_NONE {
                nm = a.list(parts)[(parts.len - 1) as usize];
            }
            if name_str(p, mi, nm) != qual {
                continue;
            }
            let path = loader::join_parts(a, p.source_of(mi), parts, "::");
            let target = p.find_in(mi as ModuleId, &path);
            if target >= 0 {
                mods.push(target as usize);
            }
        }
    }
    for k in 0..mods.len() {
        let mm = mods[k];
        if !p.modules.at(mm).has_ast {
            continue;
        }
        let am = mod_ast(p, mm);
        let items = am.at_const(am.root).as_data.program.items;
        for i in 0..items.len {
            let iid = am.list(items)[i as usize];
            if decl_generics(am, iid).len != 0 && seen(p, mi, mm, item_vis(am, iid)) && name_str(
                p,
                mm,
                decl_name(am, iid),
            ) == name {
                return DefId { module: mm as ModuleId, node: iid };
            }
        }
    }
    return DefId { module: 0, node: NODE_NONE };
}

const TARG_SCAN: usize = 1024;

pub(package) fn type_args_help(p: &loader::Package, mi: usize, off: u32) Option<SigInfo> {
    let src = p.source_of(mi);
    if off as usize > src.len() {
        return None;
    }
    let mut i = off as usize;
    let mut angle: u32 = 0;
    let mut nest: u32 = 0;
    let mut commas: i32 = 0;
    let mut lt: usize = 0;
    let mut found = false;
    let lim = if i > TARG_SCAN {
        i - TARG_SCAN
    } else {
        0
    };
    while i > lim && !found {
        i -= 1;
        let c = src[i];
        if c == b'>' {
            angle += 1;
        } else if c == b'<' {
            if angle == 0 && nest == 0 {
                found = true;
                lt = i;
            } else if angle != 0 {
                angle -= 1;
            }
        } else if c == b')' || c == b']' || c == b'}' {
            nest += 1;
        } else if c == b'(' || c == b'[' || c == b'{' {
            if nest == 0 {
                return None;
            }
            nest -= 1;
        } else if c == b';' {
            return None;
        } else if c == b',' && angle == 0 && nest == 0 {
            commas += 1;
        }
    }
    if !found || lt > 0 && src[lt - 1] == b'<' {
        return None;
    }
    let mut e = lt;
    while e > 0 && (src[e - 1] == b' ' || src[e - 1] == b'\t') {
        e -= 1;
    }
    if e >= 2 && src[e - 1] == b':' && src[e - 2] == b':' {
        e -= 2;
    }
    let mut b = e;
    while b > 0 && ltext::ident_byte(src[b - 1]) {
        b -= 1;
    }
    if b == e {
        return None;
    }
    let mut qual = "";
    if b >= 3 && src[b - 1] == b':' && src[b - 2] == b':' {
        let mut qb = b - 2;
        while qb > 0 && ltext::ident_byte(src[qb - 1]) {
            qb -= 1;
        }
        qual = src.slice(qb, b - 2);
    }
    let d = generic_decl_named(p, mi, qual, src.slice(b, e));
    if d.node == NODE_NONE {
        return None;
    }
    let da = mod_ast(p, d.module as usize);
    let dsrc = p.source_of(d.module as usize);
    let gs = decl_generics(da, d.node);
    let mut params = Vector::<String>::new();
    for k in 0..gs.len {
        let sp = da.at_const(da.list(gs)[k as usize]).span;
        params.push(String::from_str(dsrc.slice(sp.start as usize, sp.end as usize)));
    }
    let active = pick(commas as usize >= params.len(), params.len() as i32 - 1, commas);
    return Some(SigInfo { label: decl_signature(p, d), params: params, active: active });
}

pub(package) fn signature_help(p: &loader::Package, mi: usize, off: u32) Option<SigInfo> {
    let ta = type_args_help(p, mi, off);
    if ta.is_some() {
        return ta;
    }
    let a = mod_ast(p, mi);
    let mut call: NodeId = NODE_NONE;
    let mut blen: u32 = 0xFFFFFFFF;
    let n = a.nnodes();
    for i0 in 1..n {
        let i = a.nth_id(i0);
        let nd = a.at_const(i);
        if nd.kind != NodeKind::NODE_CALL {
            continue;
        }
        if nd.span.start <= off && off <= nd.span.end && nd.span.end - nd.span.start <= blen {
            call = i;
            blen = nd.span.end - nd.span.start;
        }
    }
    if call == NODE_NONE {
        return None;
    }
    let callee = a.at_const(call).as_data.call.callee;
    if !a.valid(callee) {
        return None;
    }
    let d = a.resolution_def(callee);
    if d.node == NODE_NONE || d.module as usize >= p.modules.len() {
        return None;
    }
    let da = mod_ast(p, d.module as usize);
    if da.at_const(d.node).kind != NodeKind::NODE_FUNCTION {
        return None;
    }
    let dsrc = p.source_of(d.module as usize);
    let mut params = Vector::<String>::new();
    let ps = da.ext(d.node).function.params;
    let mut skip_self = false;
    if ps.len > 0 && a.at_const(callee).kind == NodeKind::NODE_MEMBER {
        let p0 = da.list(ps)[0];
        if name_str(p, d.module as usize, da.at_const(p0).as_data.parameter.name) == "self" {
            skip_self = true;
        }
    }
    for i in 0..ps.len {
        if i == 0 && skip_self {
            continue;
        }
        let pid = da.list(ps)[i as usize];
        let sp = da.at_const(pid).span;
        if sp.start < sp.end && sp.end as usize <= dsrc.len() {
            params.push(String::from_str(dsrc.slice(sp.start as usize, sp.end as usize)));
        }
    }
    let args = a.at_const(call).as_data.call.args;
    let mut active: i32 = 0;
    for i in 0..args.len {
        let asp = a.at_const(a.list(args)[i as usize]).span;
        if asp.end < off {
            active += 1;
        }
    }
    if params.len() != 0 && active as usize >= params.len() {
        active = params.len() as i32 - 1;
    }
    return Some(SigInfo { label: decl_signature(p, d), params: params, active: active });
}

pub(package) fn document_highlights(p: &loader::Package, mi: usize, off: u32) Vector<Loc> {
    let d = def_at(p, mi, off);
    let mut out = Vector::<Loc>::new();
    if d.node == NODE_NONE {
        return out;
    }
    refs_in_module(p, d, mi, &mut out);
    if d.module as usize == mi {
        push_decl_name(p, d, &mut out);
    }
    return out;
}

pub(package) fn type_definition(p: &loader::Package, mi: usize, off: u32) Option<Loc> {
    let a = mod_ast(p, mi);
    let id = node_at_or_before(a, off);
    if id == NODE_NONE || !a.valid(id) {
        return None;
    }
    let mut t = a.type_of(id);
    let mut guard = 0;
    while t != TYPE_NONE && guard < 8 {
        let remapped = p.gen_ty_of(t);
        if remapped != TYPE_NONE {
            t = remapped;
        }
        let y = *a.type_at(t);
        if y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_POINTER {
            t = y.as_data.elem;
            guard += 1;
            continue;
        }
        let mut dm: usize = 0;
        let mut dn: NodeId = NODE_NONE;
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            dm = y.module as usize;
            dn = y.as_data.decl;
        } else if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *a.instance(y.as_data.inst);
            dm = it.module as usize;
            dn = it.decl;
        }
        if dn == NODE_NONE || dm >= p.modules.len() {
            return None;
        }
        let da = mod_ast(p, dm);
        let nm = decl_name(da, dn);
        let mut sp = da.at_const(dn).span;
        if nm != NODE_NONE {
            sp = da.at_const(nm).span;
        }
        return Some(Loc { module: dm as u32, start: sp.start, end: sp.end });
    }
    return None;
}

fn owning_container(p: &loader::Package, im: usize, fnid: NodeId, want_iface: bool) NodeId {
    let a = mod_ast(p, im);
    let want = if want_iface {
        NodeKind::NODE_INTERFACE
    } else {
        NodeKind::NODE_EXTEND
    };
    let items = a.at_const(a.root).as_data.program.items;
    for i in 0..items.len {
        let iid = a.list(items)[i as usize];
        if a.at_const(iid).kind != want {
            continue;
        }
        let ms = if want_iface {
            a.ext(iid).interface_def.items
        } else {
            a.ext(iid).extend_def.items
        };
        for k in 0..ms.len {
            if a.list(ms)[k as usize] == fnid {
                return iid;
            }
        }
    }
    return NODE_NONE;
}

fn matching_extends(p: &loader::Package, def: DefId, by_iface: bool) Vector<DefId> {
    let mut out = Vector::<DefId>::new();
    for mm in 0..p.modules.len() {
        if !p.modules.at(mm).has_ast {
            continue;
        }
        let am = mod_ast(p, mm);
        let items = am.at_const(am.root).as_data.program.items;
        for i in 0..items.len {
            let iid = am.list(items)[i as usize];
            if am.at_const(iid).kind != NodeKind::NODE_EXTEND {
                continue;
            }
            let ed = am.ext_extend(iid);
            let ty = if by_iface {
                ed.interface_type
            } else {
                ed.target_type
            };
            if ty == NODE_NONE || !am.valid(ty) {
                continue;
            }
            let idf = am.resolution_def(ty);
            if idf.module == def.module && idf.node == def.node {
                out.push(DefId { module: mm as ModuleId, node: iid });
            }
        }
    }
    return out;
}

pub(package) fn implementations(p: &loader::Package, mi: usize, off: u32) Vector<Loc> {
    let mut out = Vector::<Loc>::new();
    let d = target_at(p, mi, off);
    if d.node == NODE_NONE {
        return out;
    }
    let dm = d.module as usize;
    let da = mod_ast(p, dm);
    let dk = da.at_const(d.node).kind;
    let mut iface = DefId { module: 0, node: NODE_NONE };
    let mut method_name = "";
    if dk == NodeKind::NODE_INTERFACE {
        iface = d;
    } else if dk == NodeKind::NODE_FUNCTION {
        let own = owning_container(p, dm, d.node, true);
        if own == NODE_NONE {
            return out;
        }
        iface = DefId { module: d.module, node: own };
        method_name = name_str(p, dm, da.ext_name(d.node));
    } else {
        return out;
    }
    let exts = matching_extends(p, iface, true);
    for ei in 0..exts.len() {
        let ex = exts.at(ei);
        let mm = ex.module as usize;
        let am = mod_ast(p, mm);
        let iid = ex.node;
        if method_name.len() == 0 {
            let tgt = am.ext(iid).extend_def.target_type;
            let sp = if tgt != NODE_NONE {
                am.at_const(tgt).span
            } else {
                am.at_const(iid).span
            };
            out.push(Loc { module: mm as u32, start: sp.start, end: sp.end });
        } else {
            let ms = am.ext(iid).extend_def.items;
            for k in 0..ms.len {
                let fid = am.list(ms)[k as usize];
                if am.at_const(fid).kind != NodeKind::NODE_FUNCTION {
                    continue;
                }
                if name_str(p, mm, am.ext_name(fid)) == method_name {
                    let sp = am.at_const(am.ext_name(fid)).span;
                    out.push(Loc { module: mm as u32, start: sp.start, end: sp.end });
                }
            }
        }
    }
    return out;
}

pub(package) fn folding_ranges(p: &loader::Package, mi: usize) Vector<Loc> {
    let mut out = Vector::<Loc>::new();
    let src = p.source_of(mi);
    if p.modules.at(mi).has_ast {
        let a = mod_ast(p, mi);
        let n = a.nnodes();
        for i0 in 1..n {
            let i = a.nth_id(i0);
            let nd = a.at_const(i);
            let k = nd.kind;
            let foldable = k == NodeKind::NODE_BLOCK || k == NodeKind::NODE_STRUCT || k == NodeKind::NODE_ENUM || k == NodeKind::NODE_INTERFACE || k == NodeKind::NODE_EXTEND || k == NodeKind::NODE_MATCH;
            if !foldable {
                continue;
            }
            let mut multiline = false;
            let mut q = nd.span.start as usize;
            while q < nd.span.end as usize && q < src.len() {
                if is_eol(src[q]) {
                    multiline = true;
                    break;
                }
                q += 1;
            }
            if multiline {
                out.push(Loc { module: mi as u32, start: nd.span.start, end: nd.span.end });
            }
        }
    }
    let mut i: usize = 0;
    let mut run_start: i64 = -1;
    let mut run_lines = 0;
    let mut last_end: usize = 0;
    while i < src.len() {
        let mut le = i;
        while le < src.len() && !is_eol(src[le]) {
            le += 1;
        }
        let line = src.slice(i, le).trim();
        if line.starts_with("//") {
            if run_start < 0 {
                run_start = i as i64;
                run_lines = 0;
            }
            run_lines += 1;
            last_end = le;
        } else {
            if run_start >= 0 && run_lines >= 2 {
                out.push(Loc { module: mi as u32, start: run_start as u32, end: last_end as u32 });
            }
            run_start = -1;
        }
        i = next_line_start(src, le);
    }
    if run_start >= 0 && run_lines >= 2 {
        out.push(Loc { module: mi as u32, start: run_start as u32, end: last_end as u32 });
    }
    return out;
}

pub(package) fn selection_ranges(p: &loader::Package, mi: usize, off: u32) Vector<Loc> {
    let mut out = Vector::<Loc>::new();
    if !p.modules.at(mi).has_ast {
        return out;
    }
    let a = mod_ast(p, mi);
    let n = a.nnodes();
    let mut spans = Vector::<u64>::new();
    for i0 in 1..n {
        let i = a.nth_id(i0);
        let sp = a.at_const(i).span;
        if sp.start <= off && off < sp.end {
            spans.push((sp.end - sp.start) as u64 << 32 | sp.start as u64);
        }
    }
    spans.sort();
    let mut prev_s: u32 = 0xFFFFFFFF;
    let mut prev_e: u32 = 0xFFFFFFFF;
    for i in 0..spans.len() {
        if out.len() >= 32 {
            break;
        }
        let v = *spans.at(i);
        let s = (v & 0xFFFFFFFF) as u32;
        let e = s + (v >> 32) as u32;
        if s == prev_s && e == prev_e {
            continue;
        }
        if prev_s != 0xFFFFFFFF && (s > prev_s || e < prev_e) {
            continue;
        }
        out.push(Loc { module: mi as u32, start: s, end: e });
        prev_s = s;
        prev_e = e;
    }
    return out;
}

/// Inlay type/parameter hint anchored at byte offset `off` in the current module.
pub(package) struct Hint {
    pub(package) off: u32,
    pub(package) label: String,
}

pub(package) fn inlay_hints(p: &loader::Package, mi: usize, start: u32, end: u32) Vector<Hint> {
    let mut out = Vector::<Hint>::new();
    if !p.modules.at(mi).has_ast {
        return out;
    }
    let a = mod_ast(p, mi);
    let n = a.nnodes();
    for i0 in 1..n {
        let i = a.nth_id(i0);
        let nd = a.at_const(i);
        if nd.kind != NodeKind::NODE_LET {
            continue;
        }
        let ls = nd.as_let();
        if ls.ty != NODE_NONE || ls.value == NODE_NONE || ls.name == NODE_NONE {
            continue;
        }
        let name_sp = a.at_const(ls.name).span;
        if name_sp.start <= nd.span.start || name_sp.end >= nd.span.end {
            continue;
        }
        if nd.span.start < start || nd.span.start >= end {
            continue;
        }
        if !a.valid(ls.value) {
            continue;
        }
        let t = a.type_of(ls.value);
        if t == TYPE_NONE {
            continue;
        }
        let buf = elide_default_global(rnd::type_str_of(p, a, p.source_of(mi), t).as_str());
        let rendered = buf.as_str();
        if rendered.len() == 0 || rendered.len() > 60 {
            continue;
        }
        if init_names_type(p, mi, a, ls.value, rendered) {
            continue;
        }
        let mut label = String::from_str(": ");
        label.push_str(rendered);
        out.push(Hint { off: a.at_const(ls.name).span.end, label: label });
    }
    return out;
}

/// Cross-root symbol identity key `(file, kind, name)` used to match definitions across independent LSP roots.
pub(package) struct SymKey {
    pub(package) file: String,
    pub(package) kind: u8,
    pub(package) name: String,
}

extend SymKey as Free {
    pub fn free(self: &mut Self) {
        self.file.free();
        self.name.free();
    }
}

pub(package) fn sym_key(p: &loader::Package, d: DefId) Option<SymKey> {
    if d.node == NODE_NONE || d.module as usize >= p.modules.len() {
        return None;
    }
    let da = mod_ast(p, d.module as usize);
    let nm = decl_name(da, d.node);
    if nm == NODE_NONE {
        return None;
    }
    let name = name_str(p, d.module as usize, nm);
    if name.len() == 0 {
        return None;
    }
    return Some(
        SymKey {
            file: p.modules.at(d.module as usize).file.clone(),
            kind: da.at_const(d.node).kind as u8,
            name: String::from_str(name),
        },
    );
}

pub(package) fn find_decl_by_key(p: &loader::Package, mi: usize, kind: u8, name: str) NodeId {
    let a = mod_ast(p, mi);
    let n = a.nnodes();
    for i0 in 1..n {
        let i = a.nth_id(i0);
        if a.at_const(i).kind as u8 != kind {
            continue;
        }
        let nm = decl_name(a, i);
        if nm == NODE_NONE || nm == i {
            continue;
        }
        if name_str(p, mi, nm) == name {
            return i;
        }
    }
    return NODE_NONE;
}

const fn loc_span_cmp(a: &Loc, b: &Loc) i32 {
    if a.start != b.start {
        return a.start.cmp(&b.start);
    }
    return a.end.cmp(&b.end);
}

fn refs_in_module(p: &loader::Package, d: DefId, mm: usize, out: &mut Vector<Loc>) {
    if !p.modules.at(mm).has_ast {
        return;
    }
    let am = mod_ast(p, mm);
    let mut hits = Vector::<Loc>::new();
    let nn = am.nnodes();
    for i0 in 1..nn {
        let i = am.nth_id(i0);
        let r = am.resolution_def(i);
        if r.module == d.module && r.node == d.node {
            let sp = ref_span(am, i);
            hits.push(Loc { module: mm as u32, start: sp.start, end: sp.end });
        }
    }
    hits.sort_by(loc_span_cmp);
    for k in 0..hits.len() {
        if k > 0 && loc_span_cmp(hits.at(k - 1), hits.at(k)) == 0 {
            continue;
        }
        out.push(*hits.at(k));
    }
}

fn push_decl_name(p: &loader::Package, d: DefId, out: &mut Vector<Loc>) {
    let da = mod_ast(p, d.module as usize);
    let nm = decl_name(da, d.node);
    if nm != NODE_NONE {
        let sp = da.at_const(nm).span;
        out.push(Loc { module: d.module, start: sp.start, end: sp.end });
    }
}

const fn mod_refers_def(p: &loader::Package, mm: usize, d: DefId) bool {
    if mm >= p.def_refs.len() {
        return true;
    }
    let v = p.def_refs.at(mm);
    let want = d.module as u64 << 32 | d.node as u64;
    let mut a: usize = 0;
    let mut b: usize = v.len();
    while a < b {
        let mid = (a + b) / 2;
        if v.at(mid).key < want {
            a = mid + 1;
        } else {
            b = mid;
        }
    }
    return a < v.len() && v.at(a).key == want;
}

pub(package) fn references_of_def(p: &loader::Package, d: DefId, include_decl: bool) Vector<Loc> {
    let mut out = Vector::<Loc>::new();
    if d.node == NODE_NONE {
        return out;
    }
    let dm = d.module as usize;
    if Ast::in_body(d.node) {
        if dm < p.modules.len() && p.modules.at(dm).file.len() != 0 {
            refs_in_module(p, d, dm, &mut out);
        }
    } else {
        for mm in 0..p.modules.len() {
            if p.modules.at(mm).file.len() != 0 && (mm == dm || mod_refers_def(p, mm, d)) {
                refs_in_module(p, d, mm, &mut out);
            }
        }
    }
    if include_decl && dm < p.modules.len() && p.modules.at(dm).file.len() != 0 {
        push_decl_name(p, d, &mut out);
    }
    return out;
}

pub(package) fn cursor_ref_span(p: &loader::Package, mi: usize, off: u32) Option<Loc> {
    let d = def_at(p, mi, off);
    if d.node == NODE_NONE {
        return None;
    }
    let a = mod_ast(p, mi);
    let mut best: u32 = 0xFFFFFFFF;
    let mut hit = tok::Span::empty();
    let nn = a.nnodes();
    for i0 in 1..nn {
        let i = a.nth_id(i0);
        let r = a.resolution_def(i);
        if r.module != d.module || r.node != d.node {
            continue;
        }
        let sp = ref_span(a, i);
        if sp.start <= off && off < sp.end && sp.end - sp.start < best {
            best = sp.end - sp.start;
            hit = sp;
        }
    }
    if best == 0xFFFFFFFF && d.module as usize == mi {
        let nm = decl_name(a, d.node);
        if nm != NODE_NONE {
            let sp = a.at_const(nm).span;
            if sp.start <= off && off <= sp.end {
                hit = sp;
                best = 0;
            }
        }
    }
    if best == 0xFFFFFFFF {
        return None;
    }
    return Some(Loc { module: mi as u32, start: hit.start, end: hit.end });
}

fn push_unique_def(out: &mut Vector<DefId>, cand: DefId) {
    for q in 0..out.len() {
        if out.at(q).module == cand.module && out.at(q).node == cand.node {
            return;
        }
    }
    out.push(cand);
}

pub(package) fn related_decls(p: &loader::Package, d: DefId, out: &mut Vector<DefId>) {
    out.push(d);
    if d.node == NODE_NONE || d.module as usize >= p.modules.len() {
        return;
    }
    let dm = d.module as usize;
    let da = mod_ast(p, dm);
    if da.at_const(d.node).kind != NodeKind::NODE_FUNCTION {
        return;
    }
    let mut iface = DefId { module: 0, node: NODE_NONE };
    let own_if = owning_container(p, dm, d.node, true);
    if own_if != NODE_NONE {
        iface = DefId { module: d.module, node: own_if };
    } else {
        let ext = owning_container(p, dm, d.node, false);
        if ext != NODE_NONE {
            let it = da.ext(ext).extend_def.interface_type;
            if it != NODE_NONE && da.valid(it) {
                let idf = da.resolution_def(it);
                if idf.node != NODE_NONE {
                    iface = idf;
                }
            }
        }
    }
    if iface.node == NODE_NONE {
        return;
    }
    let name = name_str(p, dm, da.ext_name(d.node));
    let ia = mod_ast(p, iface.module as usize);
    if ia.at_const(iface.node).kind == NodeKind::NODE_INTERFACE {
        let ms = ia.ext(iface.node).interface_def.items;
        for k in 0..ms.len {
            let fid = ia.list(ms)[k as usize];
            if ia.at_const(fid).kind == NodeKind::NODE_FUNCTION && name_str(p, iface.module as usize, ia.ext_name(fid)) == name {
                push_unique_def(out, DefId { module: iface.module, node: fid });
            }
        }
    }
    let exts = matching_extends(p, iface, true);
    for ei in 0..exts.len() {
        let ex = exts.at(ei);
        let mm = ex.module as usize;
        let am = mod_ast(p, mm);
        let ms = am.ext(ex.node).extend_def.items;
        for k in 0..ms.len {
            let fid = am.list(ms)[k as usize];
            if am.at_const(fid).kind == NodeKind::NODE_FUNCTION && name_str(p, mm, am.ext_name(fid)) == name {
                push_unique_def(out, DefId { module: mm as ModuleId, node: fid });
            }
        }
    }
}

fn is_top_level(a: &Ast, iid: NodeId) bool {
    let items = a.at_const(a.root).as_data.program.items;
    for i in 0..items.len {
        if a.list(items)[i as usize] == iid {
            return true;
        }
    }
    return false;
}

pub(package) fn rename_conflict(p: &loader::Package, d: DefId, new_name: str) String {
    if d.node == NODE_NONE || d.module as usize >= p.modules.len() {
        return String::new();
    }
    let dm = d.module as usize;
    let a = mod_ast(p, dm);
    let k = a.at_const(d.node).kind;
    if is_top_level(a, d.node) {
        let items = a.at_const(a.root).as_data.program.items;
        for i in 0..items.len {
            let iid = a.list(items)[i as usize];
            if iid == d.node {
                continue;
            }
            let nm = decl_name(a, iid);
            if nm != NODE_NONE && name_str(p, dm, nm) == new_name {
                return String::from_str("a declaration with that name already exists in this module");
            }
        }
        return String::new();
    }
    if k == NodeKind::NODE_FIELD || k == NodeKind::NODE_VARIANT {
        let n = a.nnodes();
        for i0 in 1..n {
            let i = a.nth_id(i0);
            let nd = a.at_const(i);
            if nd.kind != NodeKind::NODE_STRUCT && nd.kind != NodeKind::NODE_ENUM {
                continue;
            }
            let ms = a.ext(i).aggregate.members;
            let mut mine = false;
            for q in 0..ms.len {
                if a.list(ms)[q as usize] == d.node {
                    mine = true;
                }
            }
            if !mine {
                continue;
            }
            for q in 0..ms.len {
                let mid = a.list(ms)[q as usize];
                if mid == d.node {
                    continue;
                }
                let nm = decl_name(a, mid);
                if nm != NODE_NONE && name_str(p, dm, nm) == new_name {
                    return String::from_str("a member with that name already exists on this type");
                }
            }
            return String::new();
        }
        return String::new();
    }
    if k == NodeKind::NODE_FUNCTION {
        let ext = owning_container(p, dm, d.node, false);
        if ext != NODE_NONE {
            let tgt = a.ext(ext).extend_def.target_type;
            if tgt != NODE_NONE && a.valid(tgt) {
                let td = a.resolution_def(tgt);
                if td.node != NODE_NONE {
                    let exts = matching_extends(p, td, false);
                    for ei in 0..exts.len() {
                        let ex = exts.at(ei);
                        let mm = ex.module as usize;
                        let am = mod_ast(p, mm);
                        let ms = am.ext(ex.node).extend_def.items;
                        for q in 0..ms.len {
                            let fid = am.list(ms)[q as usize];
                            if fid == d.node && mm == dm {
                                continue;
                            }
                            if am.at_const(fid).kind == NodeKind::NODE_FUNCTION && name_str(p, mm, am.ext_name(fid)) == new_name {
                                return String::from_str("a method with that name already exists on this type");
                            }
                        }
                    }
                }
            }
            return String::new();
        }
    }
    if k == NodeKind::NODE_LET || k == NodeKind::NODE_PATTERN_NAME || k == NodeKind::NODE_PARAMETER {
        let dsp = a.at_const(d.node).span;
        let n = a.nnodes();
        let mut fnode: NodeId = NODE_NONE;
        let mut flen: u32 = 0xFFFFFFFF;
        for i0 in 1..n {
            let i = a.nth_id(i0);
            let nd = a.at_const(i);
            if nd.kind == NodeKind::NODE_FUNCTION && nd.span.start <= dsp.start && dsp.end <= nd.span.end && nd.span.end - nd.span.start < flen {
                fnode = i;
                flen = nd.span.end - nd.span.start;
            }
        }
        if fnode != NODE_NONE {
            let fsp = a.at_const(fnode).span;
            for i0 in 1..n {
                let i = a.nth_id(i0);
                if i == d.node {
                    continue;
                }
                let nd = a.at_const(i);
                if nd.span.start < fsp.start || nd.span.end > fsp.end {
                    continue;
                }
                let is_binder = nd.kind == NodeKind::NODE_LET || nd.kind == NodeKind::NODE_PATTERN_NAME || nd.kind == NodeKind::NODE_PARAMETER;
                if !is_binder {
                    continue;
                }
                let nm = decl_name(a, i);
                if nm != NODE_NONE && name_str(p, dm, nm) == new_name {
                    return String::from_str(
                        "the new name would collide with or shadow another binding in this function",
                    );
                }
            }
        }
    }
    return String::new();
}

pub(package) fn enclosing_function(p: &loader::Package, mi: usize, off: u32) NodeId {
    let fns = body_functions(p, mi);
    return enclosing_in(&fns, off);
}

/// Function declaration node paired with its source byte span for call-hierarchy containment queries.
pub(package) struct FnSpan {
    pub(package) node: NodeId,
    pub(package) start: u32,
    pub(package) end: u32,
}

pub(package) fn body_functions(p: &loader::Package, mi: usize) Vector<FnSpan> {
    let mut out = Vector::<FnSpan>::new();
    if !p.modules.at(mi).has_ast {
        return out;
    }
    let a = mod_ast(p, mi);
    let n = a.nnodes();
    for i0 in 1..n {
        let i = a.nth_id(i0);
        let nd = a.at_const(i);
        if nd.kind == NodeKind::NODE_FUNCTION && a.ext(i).function.body != NODE_NONE {
            out.push(FnSpan { node: i, start: nd.span.start, end: nd.span.end });
        }
    }
    return out;
}

pub(package) const fn enclosing_in(fns: &Vector<FnSpan>, off: u32) NodeId {
    let mut best = NODE_NONE;
    let mut blen: u32 = 0xFFFFFFFF;
    for k in 0..fns.len() {
        let f = fns.at(k);
        if f.start <= off && off < f.end && f.end - f.start < blen {
            best = f.node;
            blen = f.end - f.start;
        }
    }
    return best;
}

/// Resolved outgoing call expression span pointing at `callee` for LSP call hierarchy.
pub(package) struct CallSite {
    pub(package) callee: DefId,
    pub(package) start: u32,
    pub(package) end: u32,
}

pub(package) fn calls_in(p: &loader::Package, mi: usize, fnid: NodeId) Vector<CallSite> {
    let mut out = Vector::<CallSite>::new();
    let a = mod_ast(p, mi);
    let fsp = a.at_const(fnid).span;
    let n = a.nnodes();
    for i0 in 1..n {
        let i = a.nth_id(i0);
        let nd = a.at_const(i);
        if nd.kind != NodeKind::NODE_CALL || nd.span.start < fsp.start || nd.span.end > fsp.end {
            continue;
        }
        let mut callee = nd.as_data.call.callee;
        if callee == NODE_NONE {
            continue;
        }
        if a.at_const(callee).kind == NodeKind::NODE_GENERIC_SPECIALIZATION {
            callee = a.at_const(callee).as_data.specialization.expression;
        }
        if callee == NODE_NONE || !a.valid(callee) {
            continue;
        }
        let d = a.resolution_def(callee);
        if d.node == NODE_NONE {
            continue;
        }
        let da = mod_ast(p, d.module as usize);
        if da.at_const(d.node).kind != NodeKind::NODE_FUNCTION {
            continue;
        }
        let sp = a.at_const(callee).span;
        out.push(CallSite { callee: d, start: sp.start, end: sp.end });
    }
    return out;
}

/// Public symbol name and canonical module import `path` cached for auto-import code actions.
pub(package) struct ExportSym {
    pub(package) name: String,
    pub(package) path: String,
}

pub(package) fn import_exports(p: &loader::Package, only_lint: bool) Vector<ExportSym> {
    let mut out = Vector::<ExportSym>::new();
    let nmods = p.modules.len();
    for mm in 0..nmods {
        if p.modules.at(mm).prelude || !p.modules.at(mm).has_ast || p.modules.at(mm).path.len() == 0 {
            continue;
        }
        if only_lint && (mm >= p.lint_set.len() || !p.lint_set[mm]) {
            continue;
        }
        let am = mod_ast(p, mm);
        let items = am.at_const(am.root).as_data.program.items;
        for i in 0..items.len {
            let nm = public_item_name(p, nmods, mm, am.list(items)[i as usize]);
            if nm.len() != 0 {
                out.push(ExportSym { name: String::from_str(nm), path: p.modules.at(mm).path.clone() });
            }
        }
    }
    return out;
}

pub(package) fn import_candidates(p: &loader::Package, mi: usize, name: str) Vector<String> {
    let mut out = Vector::<String>::new();
    for mm in 0..p.modules.len() {
        if mm == mi || p.modules.at(mm).prelude || !p.modules.at(mm).has_ast {
            continue;
        }
        if p.modules.at(mm).path.len() == 0 {
            continue;
        }
        let am = mod_ast(p, mm);
        let items = am.at_const(am.root).as_data.program.items;
        for i in 0..items.len {
            if public_item_name(p, mi, mm, am.list(items)[i as usize]) == name {
                out.push(p.modules.at(mm).path.clone());
                break;
            }
        }
    }
    return out;
}

pub(package) fn import_insert_at(p: &loader::Package, mi: usize) u32 {
    let src = p.source_of(mi);
    let mut at: u32 = 0;
    let mut i: usize = 0;
    while i < src.len() {
        let mut e = i;
        while e < src.len() && !is_eol(src[e]) {
            e += 1;
        }
        if src.slice(i, e).trim().starts_with("import ") {
            at = if e < src.len() {
                next_line_start(src, e) as u32
            } else {
                e as u32
            };
        }
        i = next_line_start(src, e);
    }
    return at;
}

/// Source insertion offset and generated method-stub text for "implement missing interface methods" actions.
pub(package) struct StubIns {
    pub(package) at: u32,
    pub(package) text: String,
}

extend StubIns as Free {
    pub fn free(self: &mut Self) {
        self.text.free();
    }
}

pub(package) fn iface_stub(p: &loader::Package, mi: usize, off: u32, method_name: str) Option<StubIns> {
    let none = Option::<StubIns>::None;
    if !p.modules.at(mi).has_ast {
        return none;
    }
    let a = mod_ast(p, mi);
    let n = a.nnodes();
    let mut ext = NODE_NONE;
    let mut blen: u32 = 0xFFFFFFFF;
    for i0 in 1..n {
        let i = a.nth_id(i0);
        let nd = a.at_const(i);
        if nd.kind != NodeKind::NODE_EXTEND {
            continue;
        }
        if nd.span.start <= off && off < nd.span.end && nd.span.end - nd.span.start < blen {
            ext = i;
            blen = nd.span.end - nd.span.start;
        }
    }
    if ext == NODE_NONE {
        return none;
    }
    let it = a.ext(ext).extend_def.interface_type;
    if it == NODE_NONE || !a.valid(it) {
        return none;
    }
    let idf = a.resolution_def(it);
    if idf.node == NODE_NONE {
        return none;
    }
    let ia = mod_ast(p, idf.module as usize);
    if ia.at_const(idf.node).kind != NodeKind::NODE_INTERFACE {
        return none;
    }
    let isrc = p.source_of(idf.module as usize);
    let ms = ia.ext(idf.node).interface_def.items;
    for k in 0..ms.len {
        let fid = ia.list(ms)[k as usize];
        if ia.at_const(fid).kind != NodeKind::NODE_FUNCTION {
            continue;
        }
        if name_str(p, idf.module as usize, ia.ext_name(fid)) != method_name {
            continue;
        }
        let sp = ia.at_const(fid).span;
        let mut sig = String::from_str(isrc.slice(sp.start as usize, sp.end as usize));
        while sig.len() != 0 && (sig.as_str()[sig.len() - 1] == b';' || sig.as_str()[sig.len() - 1] == b' ' || sig.as_str()[sig.len() - 1] == b'\n') {
            sig.truncate(sig.len() - 1);
        }
        let mut text = String::from_str("\n    ");
        text.push_string(&sig);
        text.push_str(" {\n        panic(\"todo: implement\");\n    }\n");
        let esp = a.at_const(ext).span;
        if esp.end == 0 {
            return none;
        }
        return Some(StubIns { at: esp.end - 1, text: text });
    }
    return none;
}

pub(package) fn extend_relations(p: &loader::Package, d: DefId, up: bool) Vector<Loc> {
    let mut out = Vector::<Loc>::new();
    for mm in 0..p.modules.len() {
        if !p.modules.at(mm).has_ast {
            continue;
        }
        let am = mod_ast(p, mm);
        let items = am.at_const(am.root).as_data.program.items;
        for i in 0..items.len {
            let iid = am.list(items)[i as usize];
            if am.at_const(iid).kind != NodeKind::NODE_EXTEND {
                continue;
            }
            let tgt = am.ext(iid).extend_def.target_type;
            let it = am.ext(iid).extend_def.interface_type;
            if tgt == NODE_NONE || it == NODE_NONE || !am.valid(tgt) || !am.valid(it) {
                continue;
            }
            let (mine, other) = if up {
                (tgt, it)
            } else {
                (it, tgt)
            };
            let md = am.resolution_def(mine);
            if md.module != d.module || md.node != d.node {
                continue;
            }
            let od = am.resolution_def(other);
            if od.node == NODE_NONE {
                continue;
            }
            let oa = mod_ast(p, od.module as usize);
            let on = oa.at_const(od.node);
            let nm = if up && on.kind == NodeKind::NODE_INTERFACE {
                oa.ext_name(od.node)
            } else if !up && (on.kind == NodeKind::NODE_STRUCT || on.kind == NodeKind::NODE_ENUM) {
                oa.ext_name(od.node)
            } else {
                NODE_NONE
            };
            if nm == NODE_NONE {
                continue;
            }
            let sp = oa.at_const(nm).span;
            out.push(Loc { module: od.module, start: sp.start, end: sp.end });
        }
    }
    return out;
}

pub(package) fn valid_ident(nm: str) bool {
    if nm.len() == 0 {
        return false;
    }
    let mut s = String::from_str(nm);
    let mut lx = lex::Lexer::new(&mut s, "<rename>");
    lx.scan_tokens();
    if lx.has_errors() {
        return false;
    }
    let toks = lx.take_tokens();
    return toks.len() == 2 && toks.at(0).kind() == ltt::TokenType::Identifier;
}
