// Unit and integration tests for `doc::strip` (comment inventory, excuse heuristics, stripping,
// JSONL output), `doc::doctest` (snippet wrapping and live compiler execution of run/no_run/
// compile_fail/ignore blocks), and `driver::lint_doc` (private `///`, missing `pub` docs,
// broken intra-doc links, and missing module headers).
import doc::doctest as dt;
import doc::extract as dex;
import doc::strip as st;
import driver::lint_doc as ldoc;
import driver_shim as shim;
import lexer::lexer as lex;
import lexer::token_type as ltt;
import module::loader as loader;
import tests::cli_harness as cli;
import utils::diag_codes as dc;
import utils::errors as diag;

const fn count_warn_code(errs: &diag::Errors, code: u16) usize {
    let mut n: usize = 0;
    for i in 0..errs.warns.len() {
        if errs.warns.at(i).code == code {
            n += 1;
        }
    }
    return n;
}

// ---- doc::strip tests -----------------------------------------------------------------------

@test
fn strip_inventory_and_excuses() {
    let src = M"(// Module header describing the widget.
// Second header line.

/// Public widget doc.
pub struct Widget {
    pub id: u32, // trailing field note
}

// HACK: temporary workaround for now
fn helper() i32 {
    /* inline kludge */
    let url = "https://example.com // not a comment";
    let raw = M"(/* also not a comment */ // still literal)";
    return (url.len() + raw.len()) as i32;
}
)";
    let recs = st::inventory_source("widget.spc", src);
    assert_eq(recs.len(), 6);

    assert_eq(recs.at(0).kind, st::COMMENT_LINE);
    assert_eq(recs.at(0).placement, st::PLACE_MODULE_HEADER);
    assert_eq(recs.at(0).line, 1);
    assert_eq(recs.at(0).col, 1);
    assert(!recs.at(0).maybe_excuse);

    assert_eq(recs.at(1).placement, st::PLACE_MODULE_HEADER);
    assert_eq(recs.at(1).line, 2);

    assert_eq(recs.at(2).kind, st::COMMENT_DOC_LINE);
    assert_eq(recs.at(2).placement, st::PLACE_DECL);
    assert(!recs.at(2).maybe_excuse);

    assert_eq(recs.at(3).kind, st::COMMENT_LINE);
    assert_eq(recs.at(3).placement, st::PLACE_DECL);

    assert_eq(recs.at(4).kind, st::COMMENT_LINE);
    assert_eq(recs.at(4).placement, st::PLACE_DECL);
    assert(recs.at(4).maybe_excuse, "HACK/temporary workaround/for now flagged");

    assert_eq(recs.at(5).kind, st::COMMENT_BLOCK);
    assert_eq(recs.at(5).placement, st::PLACE_INLINE);
    assert(recs.at(5).maybe_excuse, "kludge flagged");
}

@test
fn strip_preserves_literals_and_modes() {
    let src = M"(// Module header.

/// Keep me when keep_triple is true.
pub fn demo() i32 {
    // Internal body note.
    let s = "http://x /* y */"; // trailing
    let m = M"(
// literal line 1


/* literal block */
)";
    let/*inline*/x = 1;
    return (s.len() + m.len()) as i32 + x;
}
)";

    // Full strip: removes header, triple-slash, and plain comments; preserves string & matchertext.
    let full = st::strip_source(src, false, false);
    assert(!full.as_str().contains("Module header"), "header removed");
    assert(!full.as_str().contains("Keep me"), "triple removed");
    assert(!full.as_str().contains("Internal body note"), "body note removed");
    assert(!full.as_str().contains("trailing"), "trailing comment removed");
    assert(!full.as_str().contains("/*inline*/"), "inline block comment removed");
    assert(full.as_str().contains("http://x /* y */"), "string literal preserved");
    assert(full.as_str().contains("// literal line 1\n\n\n/* literal block */"), "matchertext preserved verbatim");
    assert(full.as_str().contains("let x = 1;"), "adjacent tokens separated cleanly");

    // Keep triple + keep module header: strips only plain non-header comments.
    let kept = st::strip_source(src, true, true);
    assert(kept.as_str().contains("// Module header."), "header kept");
    assert(kept.as_str().contains("/// Keep me when keep_triple is true."), "triple kept");
    assert(!kept.as_str().contains("Internal body note"), "body comment stripped");
    assert(!kept.as_str().contains("trailing"), "trailing comment stripped");
    assert(!kept.as_str().contains("/*inline*/"), "inline block comment stripped");
}

@test
fn strip_collapses_blank_lines_and_jsonl_escapes() {
    let src = "fn a() {}\n\n// c1\n\n// c2\n\nfn b() {}\n";
    let stripped = st::strip_source(src, false, false);
    assert_eq(stripped.as_str(), "fn a() {}\n\nfn b() {}\n");

    let mut recs = Vector::<st::CommentRecord>::new();
    recs.push(
        st::CommentRecord {
            file: String::from_str("dir/a\"b\\c.spc"),
            line: 3,
            col: 5,
            start: 10,
            end: 25,
            kind: st::COMMENT_LINE,
            placement: st::PLACE_INLINE,
            maybe_excuse: true,
            text: String::from_str("// TODO:\t\"fix\"\n"),
        },
    );
    let jsonl = st::format_inventory_jsonl(&recs);
    assert(jsonl.as_str().contains("\"file\":\"dir/a\\\"b\\\\c.spc\""));
    assert(jsonl.as_str().contains("\"kind\":\"line\""));
    assert(jsonl.as_str().contains("\"placement\":\"inline\""));
    assert(jsonl.as_str().contains("\"maybe_excuse\":true"));
    assert(jsonl.as_str().contains("\"text\":\"// TODO:\\t\\\"fix\\\"\\n\""));
    assert(jsonl.as_str().ends_with("\n"));
}

fn non_comment_tokens(src: str) Vector<String> {
    let mut buf = String::from_str(src);
    let mut lx = lex::Lexer::new(&mut buf, "<cmp>");
    lx.scan_tokens();
    let toks = lx.take_tokens();
    let mut out = Vector::<String>::new();
    for i in 0..toks.len() {
        let t = *toks.at(i);
        if t.kind() == ltt::TokenType::Eof {
            break;
        }
        out.push(String::from_str(src.slice(t.start() as usize, t.end() as usize)));
    }
    return out;
}

@test
fn strip_tool_in_place_and_token_equivalence() {
    let p = cli::proj_new();
    let orig = M"(// Header line.

/// Public doc.
@inline
pub fn calc(a: i32, /* mid */ b: i32) i32 {
    // Body note.
    let s = "http://example.com /* keep */"; // trailing
    return a + b + s.len() as i32;
}
)";
    p.mkfile("calc.spc", orig);
    let path = format("{}/calc.spc", p.dir());
    let mut files = Vector::<String>::new();
    files.push(path.clone());

    let rc = st::run_comment_tool(&files, true, true, true, true, false);
    assert_eq(rc, 0);
    let after = loader::read_file(&path).unwrap();
    assert(after.as_str().contains("// Header line."));
    assert(after.as_str().contains("/// Public doc."));
    assert(!after.as_str().contains("/* mid */"));
    assert(!after.as_str().contains("Body note"));
    assert(!after.as_str().contains("trailing"));
    assert(after.as_str().contains("http://example.com /* keep */"));

    // Stripped source must lex to the exact same sequence of non-comment tokens.
    let t_before = non_comment_tokens(orig);
    let t_after = non_comment_tokens(&after);
    assert_eq(t_before.len(), t_after.len());
    for i in 0..t_before.len() {
        assert_eq(t_before.at(i).as_str(), t_after.at(i).as_str());
    }
}

// ---- doc::doctest tests ---------------------------------------------------------------------

@test
fn doctest_wrap_variants() {
    // 1. Snippet with `fn main` is kept intact, with optional auto_import prepended once.
    let with_main = "fn main() i32 {\n    return 0;\n}\n";
    let w1 = dt::wrap_doctest_source(with_main, "std::math");
    assert(w1.as_str().starts_with("import std::math;\nfn main() i32 {"));

    let already_imp = "import std::math;\nfn main() i32 {\n    return 0;\n}\n";
    let w2 = dt::wrap_doctest_source(already_imp, "std::math");
    assert_eq(w2.as_str(), already_imp);

    // 2. Bare snippet without `fn main`: leading imports hoisted, body wrapped in `fn main() i32`.
    let bare = "import std::math;\nlet x = 2 + 2;\nassert_eq(x, 4);\n";
    let w3 = dt::wrap_doctest_source(bare, "");
    assert(w3.as_str().starts_with("import std::math;\nfn main() i32 {\n"));
    assert(w3.as_str().contains("    let x = 2 + 2;\n    assert_eq(x, 4);\n    return 0;\n}\n"));

    // 2b. Top-level declaration without `fn main` stays at module scope with stub `fn main() i32`.
    let top_fn = "fn sign(x: i32) i32 {\n    return x;\n}\n";
    let w4 = dt::wrap_doctest_source(top_fn, "");
    assert(w4.as_str().starts_with("fn sign(x: i32) i32 {\n"));
    assert(w4.as_str().ends_with("\nfn main() i32 {\n    return 0;\n}\n"));

    // 2c. Statement-valid `unsafe` block and local `const` still wrap inside `fn main() i32`.
    let local_const = "const N: i32 = 4;\nassert_eq(N, 4);\n";
    let w5 = dt::wrap_doctest_source(local_const, "");
    assert(w5.as_str().starts_with("fn main() i32 {\n    const N: i32 = 4;\n"));
    let unsafe_blk = "unsafe {\n    let x = 1;\n}\n";
    let w6 = dt::wrap_doctest_source(unsafe_blk, "");
    assert(w6.as_str().starts_with("fn main() i32 {\n    unsafe {\n"));

    // 3. Hidden `# ` setup lines parsed via `doc::extract` are preserved in executable `code`.
    let md = "```superc\n# let hidden = 40;\nlet v = hidden + 2;\nassert_eq(v, 42);\n```\n";
    let cases = dt::extract_doctests("guide.md", md);
    assert_eq(cases.len(), 1);
    assert_eq(cases.at(0).kind, dex::FENCE_RUN);
    assert(cases.at(0).code.as_str().contains("let hidden = 40;\n"));
    assert(!cases.at(0).code.as_str().contains("# "));
}

@test
fn doctest_live_execution() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile(
        "sample.spc",
        M"(// Sample module with executable doc-tests.

/// Adds two integers.
/// ```superc
/// # let base = 10;
/// let sum = base + 32;
/// assert_eq(sum, 42);
/// ```
///
/// Compile-only block that would panic if executed:
/// ```superc,no_run
/// panic("must not run in no_run");
/// ```
///
/// Expected compile failure:
/// ```superc,compile_fail
/// let bad: i32 = "not an int";
/// ```
///
/// Ignored block:
/// ```superc,ignore
/// this is not even valid syntax @@@
/// ```
pub fn add(a: i32, b: i32) i32 {
    return a + b;
}
)",
    );
    let spc_path = format("{}/sample.spc", p.dir());
    let mut files = Vector::<String>::new();
    files.push(spc_path);

    let (rc, summary) = dt::run_doctests(cli::superc_path(), &files, "std");
    assert_eq(rc, 0);
    assert_eq(summary.passed, 3);
    assert_eq(summary.failed, 0);
    assert_eq(summary.ignored, 1);

    // Negative cases: failing runtime assertion + compile_fail that unexpectedly compiles.
    p.mkfile(
        "failing.md",
        M"(# Failing doctests

```superc
assert(false, "intentional failure");
```

```superc,compile_fail
let ok: i32 = 1;
assert_eq(ok, 1);
```
)",
    );
    let md_path = format("{}/failing.md", p.dir());
    let mut bad_files = Vector::<String>::new();
    bad_files.push(md_path);
    let (bad_rc, bad_sum) = dt::run_doctests(cli::superc_path(), &bad_files, "");
    assert_eq(bad_rc, 1);
    assert_eq(bad_sum.passed, 0);
    assert_eq(bad_sum.failed, 2);
    assert_eq(bad_sum.ignored, 0);
}

// ---- driver::lint_doc tests -----------------------------------------------------------------

fn lint_doc_source(src: str, require_pub_docs: bool) diag::Errors {
    let mut pkg = loader::Package::new();
    pkg.add_source_module(src, unsafe shim::sc_host_platform());
    let mut errs = diag::Errors::new();
    ldoc::check_module(&pkg, 0, &mut errs, require_pub_docs);
    return errs;
}

@test
fn lint_doc_flags_all_four_diagnostics() {
    let bad = M"(pub struct UndocStruct {
    pub x: i32,
}

pub union UndocUnion {
    pub a: i32,
    pub b: u32,
}

pub enum UndocEnum {
    A,
}

pub interface UndocIface {
    fn ping(self: &Self) i32;
}

pub type UndocAlias = i32;

pub const UNDOC_CONST: i32 = 1;

pub fn undoc_fn() i32 {
    return 0;
}

extend UndocStruct {
    pub fn undoc_method(self: &Self) i32 {
        return self.x;
    }

    /// Private method doc should warn.
    fn priv_method(self: &Self) i32 {
        return self.x;
    }
}

/// Private function doc should warn and link [`TotallyMissingSymbol`] is broken.
fn priv_fn() i32 {
    return 0;
}

/// Public doc referencing [`UndocStruct`] (ok) and [`GhostType::nope`] (broken).
pub fn linked_fn() i32 {
    return 0;
}

pub fn main() i32 {
    return 0;
}
)";
    let errs = lint_doc_source(bad, true);
    assert_eq(count_warn_code(&errs, dc::DOC_MISSING_MODULE_HEADER), 1);
    assert_eq(count_warn_code(&errs, dc::DOC_MISSING_PUB), 12);
    assert_eq(count_warn_code(&errs, dc::DOC_PRIVATE_ITEM), 2);
    assert_eq(count_warn_code(&errs, dc::DOC_BROKEN_LINK), 2);

    // When `require_pub_docs` is false, only private `///` and broken links fire.
    let errs_relaxed = lint_doc_source(bad, false);
    assert_eq(count_warn_code(&errs_relaxed, dc::DOC_MISSING_MODULE_HEADER), 0);
    assert_eq(count_warn_code(&errs_relaxed, dc::DOC_MISSING_PUB), 0);
    assert_eq(count_warn_code(&errs_relaxed, dc::DOC_PRIVATE_ITEM), 2);
    assert_eq(count_warn_code(&errs_relaxed, dc::DOC_BROKEN_LINK), 2);
}

@test
fn lint_doc_silent_on_clean_module() {
    let clean = M"(// Clean module header describing the API.

/// A well-documented point using [`i32`] coordinates.
@derive(Copy)
pub struct Point {
    /// Horizontal coordinate.
    pub x: i32,
    /// Vertical coordinate.
    pub y: i32,
    invariant self.x >= 0 || self.x < 0;
}

/// Cardinal directions.
pub enum Dir {
    /// Positive X direction.
    East,
    /// Negative X direction.
    West,
}

/// Package-internal doc comment is allowed on `pub(package)`.
pub(package) const PKG_LIMIT: i32 = 10;

// `pub(package)` without `///` is not flagged by `DOC_MISSING_PUB`.
pub(package) fn pkg_helper() i32 {
    return PKG_LIMIT;
}

/// Interface for measurable shapes.
pub interface Measure {
    /// Returns the magnitude of [`Self`].
    fn mag(self: &Self) i32;
}

extend Point {
    /// Creates a new [`Point`] with [`Point::x`] and [`Point::y`].
    pub fn make(x: i32, y: i32) Point {
        return Point { x: x, y: y };
    }

    // Private helper uses plain `//`, not `///`.
    fn sum(self: &Self) i32 {
        return self.x + self.y;
    }
}

extend Point as Measure {
    pub fn mag(self: &Self) i32 {
        return self.sum();
    }
}

/// Formats a [`Point`] into a [`String`] via [`Point::make`].
pub fn describe() String {
    let p = Point::make(1, 2);
    return format("{}", p.mag());
}

pub fn main() i32 {
    return describe().len() as i32 - 1;
}
)";
    let errs = lint_doc_source(clean, true);
    assert_eq(errs.warns.len(), 0);
}
