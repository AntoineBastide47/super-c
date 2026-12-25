// Syntax tree, token stream, formatting, workspace text edits, and structured source builder.
// Consumes raw source text or Session files; produces navigable SyntaxTrees and parser-checked WorkspaceEdits.
// Node and Token handles borrow their SyntaxTree and address source text by half-open UTF-8 byte ranges [start, end).

import lexer::lexer as lex;
import lexer::token as tok;
import lexer::token_type as tt;
import ast::ast as *;
import ast::parser as par;
import utils::errors as diag;
import driver::util as dutil;
import api::errors as *;
import api::source as *;
import api::session as ses;

/// Half-open UTF-8 byte span `[start, end)` within a source file.
pub struct TextRange {
    /// Inclusive UTF-8 byte offset of the span start.
    pub start: u32,
    /// Exclusive UTF-8 byte offset of the span end (`start <= end`).
    pub end: u32,
}

extend TextRange as Copy {}

/// Public classification of a parsed `Node`, mapped from internal parser `NodeKind` values.
@derive(Eq, Format)
pub enum SyntaxKind {
    /// Parser error recovery placeholder node.
    Error,
    /// Root compilation-unit node containing top-level module items.
    Program,
    /// Simple or qualified identifier reference.
    Identifier,
    /// Integer, float, boolean, character, or string literal expression.
    Literal,
    /// Function or method declaration (`fn`).
    Function,
    /// Formal parameter declaration inside a function or closure signature.
    Parameter,
    /// Struct or union aggregate type declaration.
    Struct,
    /// Named field declaration inside a struct or union.
    Field,
    /// Algebraic enum type declaration.
    Enum,
    /// Variant declaration inside an enum.
    Variant,
    /// Interface (trait) declaration.
    Interface,
    /// `extend` inherent or interface implementation block.
    Extend,
    /// Type alias declaration (`type Name = ...`).
    TypeAlias,
    /// Compile-time `const` or global `static mut` declaration.
    Const,
    /// Compile-time `static_assert(...)` item or statement.
    StaticAssert,
    /// Foreign FFI `extern` declaration block.
    ExternBlock,
    /// Module `import` declaration.
    Import,
    /// Generic type, lifetime, or const parameter declaration.
    GenericParam,
    /// Single `where` clause constraint predicate.
    WherePredicate,
    /// Named type path with optional generic arguments.
    TypePath,
    /// Raw pointer type (`*const T` or `*mut T`).
    PointerType,
    /// Borrowed reference type (`&T` or `&mut T`).
    ReferenceType,
    /// Dynamically sized slice type (`[]T`).
    SliceType,
    /// Fixed-length array type (`[T; N]`).
    ArrayType,
    /// Function pointer or callable type (`fn(...) R`).
    FunctionType,
    /// Trait object type (`dyn Interface`).
    DynType,
    /// Brace-delimited statement/expression block (`{ ... }`).
    Block,
    /// Local variable binding statement (`let ... = ...;`).
    Let,
    /// `return` control-flow statement.
    Return,
    /// `break` loop-exit statement.
    Break,
    /// `continue` loop-next statement.
    Continue,
    /// Scope-exit `defer` statement.
    Defer,
    /// Inline assembly expression/statement (`asm`).
    Asm,
    /// Conditional `if` / `else` expression or statement.
    If,
    /// `while` or `while let` loop statement.
    While,
    /// `for` iterator or range loop statement.
    For,
    /// Expression evaluated as a statement terminated by `;`.
    ExpressionStatement,
    /// Prefix unary operator expression (`-`, `!`, `*`, `&`, etc.).
    Unary,
    /// Infix binary operator expression.
    Binary,
    /// Simple or compound assignment expression (`=`, `+=`, etc.).
    Assignment,
    /// Function or method call expression.
    Call,
    /// Closure expression (`|...| ...`).
    Closure,
    /// Subscript indexing expression (`a[i]`).
    Index,
    /// Field or method member access (`x.f`).
    Member,
    /// Explicit type conversion expression (`x as T`).
    Cast,
    /// Turbofish generic specialization expression (`f::<T>`).
    GenericSpecialization,
    /// `switch` pattern-matching expression.
    Match,
    /// Single `pattern => body` arm inside a `switch`.
    MatchArm,
    /// Compile-time `sizeof(T)` query expression.
    Sizeof,
    /// Compile-time `alignof(T)` query expression.
    Alignof,
    /// Variadic argument intrinsic expression (`va_arg`, etc.).
    VaExpr,
    /// Array literal or repeat initializer (`[a, b]` or `[v; N]`).
    ArrayLiteral,
    /// Struct or union literal initializer (`T { field: val }`).
    StructInitializer,
    /// Single `field: expr` initializer inside a struct literal.
    FieldInitializer,
    /// Wildcard match pattern (`_`).
    PatternWildcard,
    /// Literal constant match pattern.
    PatternLiteral,
    /// Variable-binding match pattern.
    PatternName,
    /// Tuple destructuring pattern (`(a, b)`).
    PatternTuple,
    /// Struct or enum-variant destructuring pattern.
    PatternStruct,
    /// Single field binding inside a struct pattern.
    PatternField,
    /// Inclusive or exclusive range match pattern (`lo..hi`, `lo..=hi`).
    PatternRange,
    /// Alternation match pattern (`p1 | p2`).
    PatternOr,
    /// Range expression (`lo..hi` or `lo..=hi`).
    Range,
    /// Tuple value expression (`(a, b)`).
    Tuple,
    /// Tuple type syntax (`(A, B)`).
    TupleType,
    /// Named lifetime annotation (`'a`).
    Lifetime,
    /// Structured concurrency `launch` expression.
    Launch,
    /// Multi-channel `select` expression.
    Select,
    /// Single arm inside a `select` expression.
    SelectArm,
    /// Compile-time unrolled `inline for` loop.
    InlineFor,
    /// Data-parallel `parallel for` loop.
    ParallelFor,
    /// Format/string interpolation expression segment.
    Interpolation,
    /// Refinement or pattern-typed type annotation.
    PatternType,
    /// Verification universal quantifier (`forall`).
    Forall,
    /// Verification existential quantifier (`exists`).
    Exists,
    /// Verification pre-state expression (`old(e)`).
    Old,
    /// Slice destructuring pattern (`[a, .., b]`).
    PatternSlice,
    /// Rest subpattern (`..`) inside tuple, slice, or struct patterns.
    PatternRest,
    /// Boolean pattern-test expression (`matches(x, pat)`).
    Matches,
}

/// Public classification of a lexed `Token`, including comments and doc-comments.
@derive(Eq, Format)
pub enum TokenKind {
    /// Non-keyword identifier token.
    Ident,
    /// Reserved language keyword token.
    Keyword,
    /// Loop label or lifetime token (`'name`).
    Label,
    /// Integer numeric literal token.
    Int,
    /// Floating-point numeric literal token.
    Float,
    /// Character or byte literal token.
    Char,
    /// String or raw string literal token.
    String,
    /// Operator or delimiter punctuation token.
    Punct,
    /// Non-doc line (`//`) or block (`/* ... */`) comment trivia token.
    Comment,
    /// Documentation line (`///`) or block (`/** ... */`) comment trivia token.
    DocComment,
}

/// Lexer or parser diagnostic recorded while constructing a `SyntaxTree`.
pub struct SyntaxError {
    /// UTF-8 byte span of the offending token or syntax region.
    pub range: TextRange,
    /// Human-readable error message, with any attached `= note:` lines appended.
    pub message: String,
}

const NONE: u32 = 0xFFFFFFFF;

/// Parsed syntax tree and full trivia-preserving token stream for one source file.
pub struct SyntaxTree {
    path: String,
    text: String,
    tokens: Vector<tok::Token>,
    ast: Ast,
    nodes: Vector<NodeId>,
    ends: Vector<u32>,
    parents: Vector<u32>,
    pos: Vector<u32>,
    errors: Vector<SyntaxError>,
}

fn take_errors(e: &diag::Errors, out: &mut Vector<SyntaxError>) {
    for k in 0..e.errors.len() {
        let d = e.errors.at(k);
        let mut m = String::from_str(&d.msg);
        if d.note_head != diag::NOTE_NONE {
            m.push_str("\n= note: ");
            m.push_str(&e.note_pool.at(d.note_head as usize).text);
        }
        out.push(SyntaxError { range: TextRange { start: d.start, end: d.start + d.len }, message: m });
    }
}

const fn is_comment(k: tt::TokenType) bool {
    return k == tt::TokenType::LineComment || k == tt::TokenType::BlockComment || k == tt::TokenType::DocLineComment || k == tt::TokenType::DocBlockComment;
}

extend SyntaxTree {
    /// Lexes and parses `text` (labeled `path`) without expanding `@derive` attributes.
    ///
    /// Preserves comments in `tokens()` and collects all lexer and parser errors in `errors()`.
    pub fn parse(path: str, text: str) SyntaxTree {
        let mut src = String::with_capacity(text.len() + lex::SOURCE_PAD);
        src.push_str(text);
        src.pad_nul(lex::SOURCE_PAD);
        let mut errors = Vector::<SyntaxError>::new();
        let mut all = Vector::<tok::Token>::new();
        {
            let mut lx = lex::Lexer::new(&mut src, path);
            lx.keep_trivia = true;
            lx.scan_tokens();
            take_errors(&lx.errors, &mut errors);
            all = lx.take_tokens();
        }
        let mut sig = Vector::<tok::Token>::with_capacity(all.len());
        let mut toks = Vector::<tok::Token>::with_capacity(all.len());
        for i in 0..all.len() {
            let t = all[i];
            if !is_comment(t.kind()) {
                sig.push(t);
            }
            if t.kind() != tt::TokenType::Eof {
                toks.push(t);
            }
        }
        let mut ps = par::Parser::new(sig, &src, path);
        ps.expand_derive = false;
        ps.build_ast();
        take_errors(&ps.errors, &mut errors);
        let ast = ps.take_ast();
        let mut t = SyntaxTree { path: String::from_str(path), text: src, tokens: toks, ast: ast, errors: errors };
        t.shape();
        return t;
    }

    // Build a preorder node array (`nodes`), subtree end offsets (`ends`), and parent links (`parents`)
    // by sorting AST spans outermost-first and maintaining an enclosing-span stack.
    fn shape(self: &mut Self) {
        let n = self.ast.nnodes();
        let mut ids = Vector::<NodeId>::with_capacity(n);
        for k in 1..n {
            ids.push(self.ast.nth_id(k));
        }
        let len = self.text.len() as u32;
        let a = &self.ast;
        ids.sort_by(|x: &NodeId, y: &NodeId| node_order(a, len, *x, *y));
        self.pos.resize_default(n);
        self.parents.reserve(ids.len());
        self.ends.resize_default(ids.len());
        let mut stack = Vector::<u32>::new();
        for i in 0..ids.len() {
            let r = node_range(a, len, ids[i]);
            while stack.len() != 0 {
                let top = stack[stack.len() - 1];
                let tr = node_range(a, len, ids[top as usize]);
                if tr.start <= r.start && r.end <= tr.end {
                    break;
                }
                self.ends[top as usize] = i as u32;
                let _ = stack.pop();
            }
            self.parents.push(
                if stack.len() == 0 {
                    NONE
                } else {
                    stack[stack.len() - 1]
                },
            );
            stack.push(i as u32);
            self.pos[a.dense(ids[i])] = i as u32;
        }
        for k in 0..stack.len() {
            self.ends[stack[k] as usize] = ids.len() as u32;
        }
        self.nodes = ids;
    }

    /// File path label supplied to `parse`.
    pub const fn path(self: &Self) str {
        return self.path.as_str();
    }

    /// Original source text of the parsed file (excluding lexer NUL padding).
    pub const fn text(self: &Self) str {
        return self.text.as_str();
    }

    /// Root `Program` node spanning the entire source file.
    pub const fn root(self: &Self) Node {
        return Node { t: self, i: 0 };
    }

    /// Looks up a node by its dense preorder `id`, or `None` if out of range.
    pub const fn node(self: &Self, id: u32) Option<Node> {
        if id as usize >= self.nodes.len() {
            return None;
        }
        return Some(Node { t: self, i: id });
    }

    /// All lexer and parser errors encountered while parsing this tree.
    pub const fn errors(self: &Self) Slice<SyntaxError> {
        return self.errors.as_slice();
    }

    /// Reports whether parsing succeeded with zero lexer or parser errors.
    pub const fn is_valid(self: &Self) bool {
        return self.errors.len() == 0;
    }

    /// Iterator over every token in the file (including comments, excluding EOF).
    pub const fn tokens(self: &Self) Tokens {
        return Tokens { t: self, at: 0, end: self.tokens.len() as u32 };
    }

    /// Returns the token whose half-open byte range covers `off`, if any.
    pub const fn token_at(self: &Self, off: u32) Option<Token> {
        let k = self.first_token_from(off);
        if k < self.tokens.len() && self.tokens[k].start() <= off && off < self.tokens[k].end() {
            return Some(Token { t: self, i: k as u32 });
        }
        return None;
    }

    const fn first_token_from(self: &Self, off: u32) usize {
        let mut lo: usize = 0;
        let mut hi = self.tokens.len();
        while lo < hi {
            let mid = (lo + hi) / 2;
            if self.tokens[mid].end() <= off {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        return lo;
    }

    /// Returns the innermost syntax node covering byte offset `off`, falling back to `root()`.
    pub fn node_at(self: &Self, off: u32) Node {
        let mut cur: u32 = 0;
        for _ in 0..self.nodes.len() {
            let mut next = NONE;
            let mut c = cur + 1;
            while c < self.ends[cur as usize] {
                let r = self.range_of(c);
                if r.start <= off && off < r.end {
                    next = c;
                    break;
                }
                c = self.ends[c as usize];
            }
            if next == NONE {
                break;
            }
            cur = next;
        }
        return Node { t: self, i: cur };
    }

    fn range_of(self: &Self, i: u32) TextRange {
        return node_range(&self.ast, self.text.len() as u32, self.nodes[i as usize]);
    }

    fn view(self: &Self, id: NodeId) Option<Node> {
        if id == NODE_NONE {
            return None;
        }
        return Some(Node { t: self, i: self.pos[self.ast.dense(id)] });
    }
}

fn node_range(a: &Ast, len: u32, id: NodeId) TextRange {
    let n = a.at_const(id);
    if n.kind == NodeKind::NODE_PROGRAM {
        return TextRange { start: 0, end: len };
    }
    let s = n.span.start.min(len);
    return TextRange { start: s, end: n.span.end.min(len).max(s) };
}

// Order nodes for preorder tree reconstruction: earlier start, then longer end.
// On identical spans, non-body nodes precede body nodes and higher NodeIds precede lower so parent
// wrapper nodes (allocated after their inner children) appear before their children in the DFS stack.
fn node_order(a: &Ast, len: u32, x: NodeId, y: NodeId) i32 {
    let rx = node_range(a, len, x);
    let ry = node_range(a, len, y);
    if rx.start != ry.start {
        return if rx.start < ry.start {
            -1
        } else {
            1
        };
    }
    if rx.end != ry.end {
        return if rx.end > ry.end {
            -1
        } else {
            1
        };
    }
    let bx = Ast::in_body(x);
    let by = Ast::in_body(y);
    if bx != by {
        return if by {
            -1
        } else {
            1
        };
    }
    return if x > y {
        -1
    } else if x < y {
        1
    } else {
        0
    };
}

/// Borrowed handle to a node inside a `SyntaxTree`.
pub struct Node<'t> {
    t: &'t SyntaxTree,
    i: u32,
}

extend<'t> Node<'t> as Copy {}

extend<'t> Node<'t> {
    fn ast_node(self: &Self) &'t ast::Node {
        return self.t.ast.at_const(self.t.nodes[self.i as usize]);
    }

    fn ast_ext(self: &Self) &'t ast::NodeExt {
        return self.t.ast.ext(self.t.nodes[self.i as usize]);
    }

    /// Syntactic kind of this node.
    pub fn kind(self: &Self) SyntaxKind {
        return kind_of(self.ast_node().kind);
    }

    /// Half-open UTF-8 byte range covered by this node.
    pub fn range(self: &Self) TextRange {
        return self.t.range_of(self.i);
    }

    /// Source slice covered by this node's byte range.
    pub fn text(self: &Self) str<'t> {
        let r = self.range();
        return self.t.text.as_str().slice(r.start as usize, r.end as usize);
    }

    /// Enclosing parent node, or `None` for the root `Program` node.
    pub const fn parent(self: &Self) Option<Node<'t>> {
        let p = self.t.parents[self.i as usize];
        if p == NONE {
            return None;
        }
        return Some(Node { t: self.t, i: p });
    }

    /// Iterator over direct child nodes in source order.
    pub const fn children(self: &Self) Children<'t> {
        return Children { t: self.t, at: self.i + 1, end: self.t.ends[self.i as usize] };
    }

    /// Iterator over all strict descendant nodes in preorder.
    pub const fn descendants(self: &Self) Descendants<'t> {
        return Descendants { t: self.t, at: self.i + 1, end: self.t.ends[self.i as usize] };
    }

    /// Iterator over all tokens strictly contained within this node's byte range.
    pub fn tokens(self: &Self) Tokens<'t> {
        let r = self.range();
        let mut k = self.t.first_token_from(r.start);
        while k < self.t.tokens.len() && self.t.tokens[k].start() < r.start {
            k += 1;
        }
        let mut e = k;
        while e < self.t.tokens.len() && self.t.tokens[e].end() <= r.end {
            e += 1;
        }
        return Tokens { t: self.t, at: k as u32, end: e as u32 };
    }

    /// Declared name node for named declarations (`fn`, `struct`, `enum`, `let`, etc.), if present.
    pub fn name(self: &Self) Option<Node<'t>> {
        let n = self.ast_node();
        let id = switch n.kind {
            NODE_FUNCTION => self.ast_ext().function.name,
            NODE_STRUCT | NODE_ENUM => self.ast_ext().aggregate.name,
            NODE_PARAMETER => n.as_data.parameter.name,
            NODE_FIELD => n.as_data.field.name,
            NODE_VARIANT => n.as_data.variant.name,
            NODE_INTERFACE => self.ast_ext().interface_def.name,
            NODE_TYPE_ALIAS => n.as_data.type_alias.name,
            NODE_CONST => n.as_data.const_def.name,
            NODE_LET => n.as_data.let_stmt.name,
            _ => NODE_NONE,
        };
        return self.t.view(id);
    }

    /// Dense preorder identifier valid for lookup via `SyntaxTree::node`.
    pub const fn id(self: &Self) u32 {
        return self.i;
    }

    /// Downcasts this node to a typed `FnSyntax` view when `kind() == SyntaxKind::Function`.
    pub fn as_fn(self: &Self) Option<FnSyntax<'t>> {
        if self.ast_node().kind != NodeKind::NODE_FUNCTION {
            return None;
        }
        return Some(FnSyntax { n: *self });
    }

    /// Downcasts this node to a typed `AggregateSyntax` view when it is a `struct`, `union`, or `enum`.
    pub fn as_aggregate(self: &Self) Option<AggregateSyntax<'t>> {
        let k = self.ast_node().kind;
        if k != NodeKind::NODE_STRUCT && k != NodeKind::NODE_ENUM {
            return None;
        }
        return Some(AggregateSyntax { n: *self });
    }

    /// Downcasts this node to a typed `ImportSyntax` view when `kind() == SyntaxKind::Import`.
    pub fn as_import(self: &Self) Option<ImportSyntax<'t>> {
        if self.ast_node().kind != NodeKind::NODE_IMPORT {
            return None;
        }
        return Some(ImportSyntax { n: *self });
    }

    /// Downcasts this node to a typed `CallSyntax` view when `kind() == SyntaxKind::Call`.
    pub fn as_call(self: &Self) Option<CallSyntax<'t>> {
        if self.ast_node().kind != NodeKind::NODE_CALL {
            return None;
        }
        return Some(CallSyntax { n: *self });
    }

    /// Downcasts this node to a typed `LetSyntax` view when `kind() == SyntaxKind::Let`.
    pub fn as_let(self: &Self) Option<LetSyntax<'t>> {
        if self.ast_node().kind != NodeKind::NODE_LET {
            return None;
        }
        return Some(LetSyntax { n: *self });
    }

    const fn list(self: &Self, l: NodeList) NodeIter<'t> {
        return NodeIter { t: self.t, ids: self.t.ast.list(l), at: 0 };
    }
}

/// Typed syntax view over a `Function` declaration node.
pub struct FnSyntax<'t> {
    n: Node<'t>,
}

extend<'t> FnSyntax<'t> {
    /// Underlying untyped `Node`.
    pub const fn node(self: &Self) Node<'t> {
        return self.n;
    }

    /// Function name identifier node, if present.
    pub fn name(self: &Self) Option<Node<'t>> {
        return self.n.name();
    }

    /// Iterator over generic type and lifetime parameter nodes.
    pub fn generics(self: &Self) NodeIter<'t> {
        return self.n.list(self.n.ast_ext().function.generics);
    }

    /// Iterator over parameter nodes.
    pub fn params(self: &Self) NodeIter<'t> {
        return self.n.list(self.n.ast_ext().function.params);
    }

    /// Iterator over return type nodes.
    pub fn returns(self: &Self) NodeIter<'t> {
        return self.n.list(self.n.ast_ext().function.returns);
    }

    /// Function body block node, or `None` for bodyless prototypes.
    pub fn body(self: &Self) Option<Node<'t>> {
        return self.n.t.view(self.n.ast_ext().function.body);
    }
}

extend<'t> Node<'t> {
    /// Explicit type annotation node for `Parameter`, `Field`, or `Let` nodes, if present.
    pub fn ty(self: &Self) Option<Node<'t>> {
        let n = self.ast_node();
        let id = switch n.kind {
            NODE_PARAMETER => n.as_data.parameter.ty,
            NODE_FIELD => n.as_data.field.ty,
            NODE_LET => n.as_data.let_stmt.ty,
            _ => NODE_NONE,
        };
        return self.t.view(id);
    }
}

/// Typed syntax view over a `Struct`, `union`, or `Enum` declaration node.
pub struct AggregateSyntax<'t> {
    n: Node<'t>,
}

extend<'t> AggregateSyntax<'t> {
    /// Underlying untyped `Node`.
    pub const fn node(self: &Self) Node<'t> {
        return self.n;
    }

    /// Declared type name node, if present.
    pub fn name(self: &Self) Option<Node<'t>> {
        return self.n.name();
    }

    /// Iterator over field or variant member nodes.
    pub fn members(self: &Self) NodeIter<'t> {
        return self.n.list(self.n.ast_ext().aggregate.members);
    }

    /// Reports whether this aggregate was declared as a `union`.
    pub fn is_union(self: &Self) bool {
        // Safety: `Node::as_aggregate` restricts construction to `NODE_STRUCT` / `NODE_ENUM`,
        // where `NodeExt.aggregate` is the active union member.
        return unsafe self.n.ast_ext().aggregate.is_union;
    }
}

/// Typed syntax view over an `Import` declaration node.
pub struct ImportSyntax<'t> {
    n: Node<'t>,
}

extend<'t> ImportSyntax<'t> {
    /// Underlying untyped `Node`.
    pub const fn node(self: &Self) Node<'t> {
        return self.n;
    }

    /// Iterator over path segment identifier nodes.
    pub fn path(self: &Self) NodeIter<'t> {
        return self.n.list(self.n.ast_node().as_data.import_decl.path);
    }

    /// Optional `as <alias>` identifier node.
    pub fn alias(self: &Self) Option<Node<'t>> {
        return self.n.t.view(self.n.ast_node().as_data.import_decl.alias);
    }

    /// Reports whether this is a glob (`as *`) import.
    pub fn is_glob(self: &Self) bool {
        return self.n.ast_node().as_import().glob;
    }
}

/// Typed syntax view over a `Call` expression node.
pub struct CallSyntax<'t> {
    n: Node<'t>,
}

extend<'t> CallSyntax<'t> {
    /// Underlying untyped `Node`.
    pub const fn node(self: &Self) Node<'t> {
        return self.n;
    }

    /// Callee expression node, if present.
    pub fn callee(self: &Self) Option<Node<'t>> {
        return self.n.t.view(self.n.ast_node().as_data.call.callee);
    }

    /// Iterator over call argument expression nodes.
    pub fn args(self: &Self) NodeIter<'t> {
        return self.n.list(self.n.ast_node().as_data.call.args);
    }
}

/// Typed syntax view over a `Let` binding statement node.
pub struct LetSyntax<'t> {
    n: Node<'t>,
}

extend<'t> LetSyntax<'t> {
    /// Underlying untyped `Node`.
    pub const fn node(self: &Self) Node<'t> {
        return self.n;
    }

    /// Binding pattern or identifier node, if present.
    pub fn pattern(self: &Self) Option<Node<'t>> {
        return self.n.name();
    }

    /// Optional type annotation node.
    pub fn ty(self: &Self) Option<Node<'t>> {
        return self.n.ty();
    }

    /// Optional initializer expression node.
    pub fn value(self: &Self) Option<Node<'t>> {
        return self.n.t.view(self.n.ast_node().as_data.let_stmt.value);
    }

    /// Reports whether the binding includes the `mut` qualifier.
    pub fn is_mutable(self: &Self) bool {
        return self.n.ast_node().as_let().is_mutable;
    }
}

/// Iterator over an AST node list exposed by typed syntax views.
pub struct NodeIter<'t> {
    t: &'t SyntaxTree,
    ids: []'t NodeId,
    at: u32,
}

extend<'t> NodeIter<'t> as Iterator<Node<'t>> {
    /// Yields the next non-empty node in the list.
    pub fn next(self: &mut Self) Option<Node<'t>> {
        while self.at as usize < self.ids.len() {
            let id = self.ids[self.at as usize];
            self.at += 1;
            if id != NODE_NONE {
                return self.t.view(id);
            }
        }
        return None;
    }

    /// Returns `(0, Some(remaining))` because list slots may contain `NODE_NONE`.
    pub fn size_hint(self: &Self) (usize, Option<usize>) {
        return (0, Option::<usize>::Some(self.ids.len() - self.at as usize));
    }
}

/// Iterator over the direct child nodes of a `Node` in source order.
pub struct Children<'t> {
    t: &'t SyntaxTree,
    at: u32,
    end: u32,
}

extend<'t> Children<'t> as Iterator<Node<'t>> {
    /// Yields the next direct child node by advancing past its subtree end index.
    pub fn next(self: &mut Self) Option<Node<'t>> {
        if self.at >= self.end {
            return None;
        }
        let i = self.at;
        self.at = self.t.ends[i as usize];
        return Some(Node { t: self.t, i: i });
    }
}

/// Preorder iterator over all strict descendants of a `Node`.
pub struct Descendants<'t> {
    t: &'t SyntaxTree,
    at: u32,
    end: u32,
}

extend<'t> Descendants<'t> as Iterator<Node<'t>> {
    /// Yields the next descendant node in preorder.
    pub fn next(self: &mut Self) Option<Node<'t>> {
        if self.at >= self.end {
            return None;
        }
        self.at += 1;
        return Some(Node { t: self.t, i: self.at - 1 });
    }

    /// Exact remaining descendant count.
    pub fn size_hint(self: &Self) (usize, Option<usize>) {
        let n = (self.end - self.at) as usize;
        return (n, Option::<usize>::Some(n));
    }
}

/// Borrowed handle to a single token inside a `SyntaxTree`.
pub struct Token<'t> {
    t: &'t SyntaxTree,
    i: u32,
}

extend<'t> Token<'t> as Copy {}

extend<'t> Token<'t> {
    /// Public token category.
    pub const fn kind(self: &Self) TokenKind {
        return token_kind(self.t.tokens[self.i as usize].kind());
    }

    /// Half-open UTF-8 byte span of this token.
    pub const fn range(self: &Self) TextRange {
        let k = self.t.tokens[self.i as usize];
        return TextRange { start: k.start(), end: k.end() };
    }

    /// Source slice of this token.
    pub const fn text(self: &Self) str<'t> {
        let k = self.t.tokens[self.i as usize];
        return self.t.text.as_str().slice(k.start() as usize, k.end() as usize);
    }

    /// Innermost syntax node covering this token's start offset.
    pub fn parent(self: &Self) Node<'t> {
        return self.t.node_at(self.range().start);
    }
}

/// Iterator over a contiguous slice of `Token` handles in source order.
pub struct Tokens<'t> {
    t: &'t SyntaxTree,
    at: u32,
    end: u32,
}

extend<'t> Tokens<'t> as Iterator<Token<'t>> {
    /// Yields the next token in source order.
    pub fn next(self: &mut Self) Option<Token<'t>> {
        if self.at >= self.end {
            return None;
        }
        self.at += 1;
        return Some(Token { t: self.t, i: self.at - 1 });
    }

    /// Exact remaining token count.
    pub fn size_hint(self: &Self) (usize, Option<usize>) {
        let n = (self.end - self.at) as usize;
        return (n, Option::<usize>::Some(n));
    }
}

pub(package) const fn kind_of(k: NodeKind) SyntaxKind {
    return switch k {
        NODE_NONE_KIND => Error,
        NODE_PROGRAM => Program,
        NODE_IDENTIFIER => Identifier,
        NODE_LITERAL => Literal,
        NODE_FUNCTION => Function,
        NODE_PARAMETER => Parameter,
        NODE_STRUCT => Struct,
        NODE_FIELD => Field,
        NODE_ENUM => Enum,
        NODE_VARIANT => Variant,
        NODE_INTERFACE => Interface,
        NODE_EXTEND => Extend,
        NODE_TYPE_ALIAS => TypeAlias,
        NODE_CONST => Const,
        NODE_STATIC_ASSERT => StaticAssert,
        NODE_EXTERN_BLOCK => ExternBlock,
        NODE_IMPORT => Import,
        NODE_GENERIC_PARAM => GenericParam,
        NODE_WHERE_PREDICATE => WherePredicate,
        NODE_TYPE_PATH => TypePath,
        NODE_POINTER_TYPE => PointerType,
        NODE_REFERENCE_TYPE => ReferenceType,
        NODE_SLICE_TYPE => SliceType,
        NODE_ARRAY_TYPE => ArrayType,
        NODE_FUNCTION_TYPE => FunctionType,
        NODE_DYN_TYPE => DynType,
        NODE_BLOCK => Block,
        NODE_LET => Let,
        NODE_RETURN => Return,
        NODE_BREAK => Break,
        NODE_CONTINUE => Continue,
        NODE_DEFER => Defer,
        NODE_ASM => Asm,
        NODE_IF => If,
        NODE_WHILE => While,
        NODE_FOR => For,
        NODE_EXPRESSION_STATEMENT => ExpressionStatement,
        NODE_UNARY => Unary,
        NODE_BINARY => Binary,
        NODE_ASSIGNMENT => Assignment,
        NODE_CALL => Call,
        NODE_CLOSURE => Closure,
        NODE_INDEX => Index,
        NODE_MEMBER => Member,
        NODE_CAST => Cast,
        NODE_GENERIC_SPECIALIZATION => GenericSpecialization,
        NODE_MATCH => Match,
        NODE_MATCH_ARM => MatchArm,
        NODE_SIZEOF => Sizeof,
        NODE_ALIGNOF => Alignof,
        NODE_VA_EXPR => VaExpr,
        NODE_ARRAY_LITERAL => ArrayLiteral,
        NODE_STRUCT_INITIALIZER => StructInitializer,
        NODE_FIELD_INITIALIZER => FieldInitializer,
        NODE_PATTERN_WILDCARD => PatternWildcard,
        NODE_PATTERN_LITERAL => PatternLiteral,
        NODE_PATTERN_NAME => PatternName,
        NODE_PATTERN_TUPLE => PatternTuple,
        NODE_PATTERN_STRUCT => PatternStruct,
        NODE_PATTERN_FIELD => PatternField,
        NODE_PATTERN_RANGE => PatternRange,
        NODE_PATTERN_OR => PatternOr,
        NODE_RANGE => Range,
        NODE_TUPLE => Tuple,
        NODE_TUPLE_TYPE => TupleType,
        NODE_LIFETIME => Lifetime,
        NODE_LAUNCH => Launch,
        NODE_SELECT => Select,
        NODE_SELECT_ARM => SelectArm,
        NODE_INLINE_FOR => InlineFor,
        NODE_PARALLEL_FOR => ParallelFor,
        NODE_INTERP => Interpolation,
        NODE_PATTERN_TYPE => PatternType,
        NODE_FORALL => Forall,
        NODE_EXISTS => Exists,
        NODE_OLD => Old,
        NODE_BOOL_TYPE => TypePath,
        NODE_FIELD_FOR => InlineFor,
        NODE_FIELD_IF => If,
        NODE_FIELD_TYPE => TypePath,
        NODE_FIELD_NAME => Identifier,
        NODE_PATTERN_SLICE => PatternSlice,
        NODE_PATTERN_REST => PatternRest,
        NODE_MATCHES => Matches,
    };
}

const fn token_kind(k: tt::TokenType) TokenKind {
    return switch k {
        Identifier => Ident,
        Label => TokenKind::Label,
        IntegerLiteral => Int,
        FloatLiteral => Float,
        CharacterLiteral | ByteCharacterLiteral => Char,
        StringLiteral | RawStringLiteral | ByteStringLiteral | MatchertextLiteral | MatchertextBegin | MatchertextMid | MatchertextEnd => String,
        LineComment | BlockComment => Comment,
        DocLineComment | DocBlockComment => DocComment,
        As | Import | Break | Case | Const | Continue | Defer | Asm | Do | Dyn | Else | Enum | Extern | False | Fn | For | If | Extend | In | Let | Loop | Switch | Move | Mut | Null | Pub | Sizeof | Alignof | Return | SelfLower | SelfUpper | Struct | Interface | True | Type | Union | Unsafe | Where | While | Underscore | Static | StaticAssert | VaStart | VaArg | VaEnd | Launch | Select | InlineFor | ParallelFor => Keyword,
        _ => Punct,
    };
}

/// Parses the current text of `path` as held by `s` (buffer override or file provider).
///
/// Errors: `InvalidArgument` if `path` does not exist in `s`.
pub fn tree_of(s: &mut ses::Session, path: str) Result<SyntaxTree, ApiError> {
    let t = s.text(path)?;
    if t.is_none() {
        return Err(ApiError::at(Code::InvalidArgument, "no such file", path, 0, 0));
    }
    return Ok(SyntaxTree::parse(path, t.unwrap().as_str()));
}

/// Formats `text` (labeled `path`) to canonical Super-C layout at target line `width` (120 by default).
///
/// Errors: `ParseFailed` with the first lexer or parser error when `text` cannot be parsed.
pub fn format_file(path: str, text: str, width: u32) Result<String, ApiError> {
    let mut src = String::from_str(text);
    let mut out = String::new();
    let mut errs = diag::Errors::new();
    if !dutil::format_quiet(&mut src, path, width as i32, &mut out, &mut errs) {
        let mut e = ApiError::at(Code::ParseFailed, "the text does not format", path, 0, 0);
        if errs.errors.len() != 0 {
            let d = errs.errors.at(0);
            e.message = d.msg.clone();
            e.start = d.start;
            e.end = d.start + d.len;
        }
        return Err(e);
    }
    return Ok(out);
}

/// Single half-open byte-range replacement `[start, end) -> text` in one file.
pub struct TextEdit {
    /// UTF-8 path of the file receiving this replacement.
    pub file: String,
    /// Inclusive UTF-8 byte offset of the replaced range start.
    pub start: u32,
    /// Exclusive UTF-8 byte offset of the replaced range end.
    pub end: u32,
    /// Replacement UTF-8 text inserted in place of `[start, end)`.
    pub text: String,
}

/// Multi-file batch of `TextEdit`s with optional per-file version preconditions.
pub struct WorkspaceEdit {
    /// Individual byte-range replacements across one or more files.
    pub edits: Vector<TextEdit>,
    /// Optimistic per-file buffer versions checked against `Session::version` before applying.
    pub versions: Vector<FileVersion>,
}

/// Expected file version precondition checked against `Session::version`.
pub struct FileVersion {
    /// UTF-8 path of the guarded file.
    pub file: String,
    /// Required buffer version returned by `Session::version` (`-1` requires the file to be unopened).
    pub version: i64,
}

/// Resulting full file contents produced by `WorkspaceEdit::preview`.
pub struct EditedFile {
    /// UTF-8 path of the modified file.
    pub file: String,
    /// Complete post-edit UTF-8 source text validated for syntax consistency.
    pub text: String,
}

extend WorkspaceEdit {
    /// Creates an empty `WorkspaceEdit`.
    pub fn new() WorkspaceEdit {
        return WorkspaceEdit { edits: Vector::<TextEdit>::new(), versions: Vector::<FileVersion>::new() };
    }

    /// Appends a replacement of byte range `[start, end)` in `file` with `text`.
    pub fn replace(self: &mut Self, file: str, start: u32, end: u32, text: str) {
        self.edits.push(TextEdit { file: String::from_str(file), start: start, end: end, text: String::from_str(text) });
    }

    /// Requires `Session::version(file)` to equal `version` when previewing or applying this edit.
    pub fn expect(self: &mut Self, file: str, version: i64) {
        self.versions.push(FileVersion { file: String::from_str(file), version: version });
    }

    fn changes(self: &Self, s: &mut ses::Session) Result<Vector<ses::Change>, ApiError> {
        let mut out = Vector::<ses::Change>::new();
        for i in 0..self.edits.len() {
            let e = &self.edits[i];
            let mut k: usize = 0;
            while k < out.len() && out[k].path.as_str() != e.file.as_str() {
                k += 1;
            }
            if k == out.len() {
                let mut v: i64 = -1;
                for j in 0..self.versions.len() {
                    if self.versions[j].file.as_str() == e.file.as_str() {
                        v = self.versions[j].version;
                    }
                }
                out.push(ses::Change { path: e.file.clone(), edits: Vector::<Edit>::new(), expected_version: v });
            }
            out.index_mut(k).edits.push(Edit { start: e.start, end: e.end, text: e.text.clone() });
        }
        for j in 0..self.versions.len() {
            let f = self.versions[j].file.as_str();
            if s.version(f) != self.versions[j].version {
                return Err(ApiError::at(Code::InvalidArgument, "the file is not at the expected version", f, 0, 0));
            }
        }
        return Ok(out);
    }

    /// Computes post-edit file texts in first-edit file order without mutating `s`.
    ///
    /// Errors: `InvalidArgument` on missing files, version mismatches, or overlapping edits;
    /// `VerificationFailed` if a previously valid file fails to parse after the edit.
    pub fn preview(self: &Self, s: &mut ses::Session) Result<Vector<EditedFile>, ApiError> {
        let cs = self.changes(s)?;
        let mut out = Vector::<EditedFile>::with_capacity(cs.len());
        for i in 0..cs.len() {
            let path = cs[i].path.as_str();
            let cur = switch s.text(path)? {
                Some(t) => t,
                None => {
                    return Err(ApiError::at(Code::InvalidArgument, "no such file", path, 0, 0));
                },
            };
            let mut next = String::new();
            if let Err(e) = apply_edits(&cur, &cs[i].edits, &mut next) {
                let mut ee = e;
                ee.file = String::from_str(path);
                return Err(ee);
            }
            let after = SyntaxTree::parse(path, &next);
            if !after.is_valid() && SyntaxTree::parse(path, &cur).is_valid() {
                let r = after.errors[0].range;
                return Err(ApiError::at(Code::VerificationFailed, &after.errors[0].message, path, r.start, r.end));
            }
            out.push(EditedFile { file: String::from_str(path), text: next });
        }
        return Ok(out);
    }

    /// Validates via `preview`, then applies all resulting file texts atomically and returns the new revision.
    pub fn apply(self: &Self, s: &mut ses::Session) Result<u64, ApiError> {
        let files = self.preview(s)?;
        let mut cs = Vector::<ses::Change>::with_capacity(files.len());
        for i in 0..files.len() {
            let mut v: i64 = -1;
            for j in 0..self.versions.len() {
                if self.versions[j].file.as_str() == files[i].file.as_str() {
                    v = self.versions[j].version;
                }
            }
            cs.push(
                ses::Change {
                    path: files[i].file.clone(),
                    edits: Vector::<Edit>::new(),
                    replace: true,
                    text: files[i].text.clone(),
                    expected_version: v,
                },
            );
        }
        return s.apply(&cs);
    }
}

/// Line-oriented Super-C source generator with 4-space block indentation and parser-checked `finish`.
pub struct Builder {
    out: String,
    depth: u32,
}

extend Builder {
    /// Creates an empty `Builder` at indentation depth 0.
    pub fn new() Builder {
        return Builder { out: String::new(), depth: 0 };
    }

    /// Appends `text` followed by a newline at the current indentation depth.
    pub fn line(self: &mut Self, text: str) {
        for _ in 0..self.depth {
            self.out.push_str("    ");
        }
        self.out.push_str(text);
        self.out.push_byte(b'\n');
    }

    /// Appends `head {` at the current indentation and increments block depth by 1.
    pub fn open(self: &mut Self, head: str) {
        for _ in 0..self.depth {
            self.out.push_str("    ");
        }
        self.out.push_str(head);
        self.out.push_str(" {\n");
        self.depth += 1;
    }

    /// Decrements block depth (clamped at 0) and appends `}`.
    pub fn close(self: &mut Self) {
        if self.depth != 0 {
            self.depth -= 1;
        }
        self.line("}");
    }

    /// Raw unvalidated text accumulated so far.
    pub const fn text(self: &Self) str {
        return self.out.as_str();
    }

    /// Parses and formats the accumulated source at width 120.
    ///
    /// Errors: `ParseFailed` if any block remains open or the generated source fails to parse.
    pub fn finish(self: &Self) Result<String, ApiError> {
        if self.depth != 0 {
            return Err(ApiError::new(Code::ParseFailed, "a block is still open"));
        }
        return format_file("<generated>", &self.out, 120);
    }
}
