// `super-c lsp` integration: drives the server as a subprocess over a framed JSON-RPC session file and
// asserts on the raw responses: initialize capabilities, publishDiagnostics for a type error, the
// error clearing after a fixing didChange, and a clean shutdown/exit. Also covers the cross-module
// regression behind the server itself: a struct embedding loader::Package by value compiles (its
// builtin_decls array length is an enum-cast const evaluated pre-typecheck).
import tests::cli_harness as cli;
import stdio;
import stdlib;
import std::platform::fs;
import std::platform::process;
import module::loader as loader;
import lsp::json as json;
import lsp::text as text;
import lsp::features as feat;
import ast::parser as par;
import lexer::lexer as lex;

// Attribute hover reads the source text: the '@', any byte of a dotted name, and the byte after it
// all hit; an argument, an unknown name and a name without '@' do not.
@test
fn attribute_hover_positions() {
    let src = "@fmt.skip\n@intrinsic(\"simd.eq\")\n@nope\nfn test() {}\n";
    let h = feat::attribute_hover(src, 0).unwrap();
    assert(h.as_str().starts_with("```super-c\n@fmt.skip\n```\n\n"), "the '@' documents the dotted name");
    assert(
        feat::attribute_hover("@align(4)\nstruct S {}\n", 1).unwrap().as_str().starts_with("```super-c\n@align(N)\n```"),
        "'@align' documents itself",
    );
    assert(feat::attribute_hover(src, 5).is_some());
    assert(feat::attribute_hover(src, 9).is_some());
    assert(feat::attribute_hover(src, 22).is_none());
    assert(feat::attribute_hover(src, 15).unwrap().as_str().contains("@intrinsic"));
    assert(feat::attribute_hover(src, 34).is_none());
    assert(feat::attribute_hover(src, 41).is_none());
}

// Every attribute the parser accepts has hover documentation.
@test
fn attribute_hover_covers_parser_inventory() {
    let mut names = Vector::<String>::new();
    par::known_attributes(&mut names);
    for i in 0..names.len() {
        let mut src = String::from_str("@");
        src.push_string(names.at(i));
        assert(feat::attribute_hover(&src, 1).is_some(), "an attribute has no hover documentation");
    }
}

// Every reserved lexer keyword plus `inline for`, `parallel for`, `pub(module)`, and `pub(package)`
// has hover documentation; comments, strings, attributes, and plain identifiers do not.
@test
fn keyword_hover_covers_lexer_inventory() {
    let kws: []lex::Keyword = lex::SHORT_KEYWORDS;
    for i in 0..lex::KEYWORD_COUNT {
        let w = kws[i].text;
        assert(feat::keyword_hover(w, 0).is_some(), w);
    }
    assert(feat::keyword_hover("interface", 0).is_some(), "interface");
    assert(feat::keyword_hover("static_assert", 0).is_some(), "static_assert");
    let inl = "inline for f in Reflect::fields(v) {}";
    let hi = feat::keyword_hover(inl, 0).unwrap();
    assert(hi.as_str().contains("inline for"), "inline in inline for");
    let hf = feat::keyword_hover(inl, 7).unwrap();
    assert(hf.as_str().contains("inline for"), "for in inline for");
    let par_src = "parallel for i in 0..4 {}";
    let hp = feat::keyword_hover(par_src, 0).unwrap();
    assert(hp.as_str().contains("parallel for"), "parallel in parallel for");
    let hpf = feat::keyword_hover(par_src, 9).unwrap();
    assert(hpf.as_str().contains("parallel for"), "for in parallel for");
    assert(feat::keyword_hover("import std::parallel;", 12).is_none(), "std::parallel is not parallel for");
    assert(feat::keyword_hover("let inline = 1;", 4).is_none(), "identifier inline is not inline for");
    assert(feat::keyword_hover("pub(module) fn f() {}", 4).unwrap().as_str().contains("pub(module)"));
    assert(feat::keyword_hover("pub(package) fn f() {}", 4).unwrap().as_str().contains("pub(package)"));
    assert(feat::keyword_hover("// return inline for\n", 3).is_none(), "keyword inside line comment");
    assert(feat::keyword_hover("/* return */", 3).is_none(), "keyword inside block comment");
    assert(feat::keyword_hover("let s = \"return\";", 9).is_none(), "keyword inside string literal");
    assert(feat::keyword_hover("@unsafe(safe)\n", 1).is_none(), "attribute name is not keyword hover");
}

const MAIN_ERR: str = "fn main() i32 {\n    let x: i32 = \"hello\";\n    return x;\n}\n";
const MAIN_OK: str = "fn main() i32 {\n    let x: i32 = 42;\n    return x;\n}\n";

fn frame(out: &mut String, body: &String) {
    out.format_into("Content-Length: {}\r\n\r\n", body.len());
    out.push_string(body);
}

// Run `super-c lsp` over the session written to <root>/session.bin, capturing stdout and stderr into
// <root>/out.txt and <root>/err.txt. No shell: the runner binds the three files itself.
fn lsp_run(root: str) i32 {
    let mut cmd = String::new();
    cmd.push_str("\"");
    cmd.push_str(cli::superc_path());
    cmd.push_str("\" lsp");
    let mut inp = String::from_str(root);
    inp.push_str("/session.bin");
    let mut outp = String::from_str(root);
    outp.push_str("/out.txt");
    let mut errp = String::from_str(root);
    errp.push_str("/err.txt");
    return cli::run_with(cmd.cstr(), inp.cstr(), outp.cstr(), errp.cstr(), "");
}

// Count non-overlapping occurrences of `needle` in `hay`.
const fn count(hay: str, needle: str) usize {
    let mut n: usize = 0;
    let mut i: usize = 0;
    while i + needle.len() <= hay.len() {
        if hay.slice(i, i + needle.len()) == needle {
            n += 1;
            i += needle.len();
        } else {
            i += 1;
        }
    }
    return n;
}

@test
fn lsp_diagnostics_lifecycle() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", MAIN_ERR);
    let root = p.dir();

    let mut ses = String::new();
    let mut b = String::from_str(
        "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{\"rootUri\":\"file://",
    );
    b.push_str(root);
    b.push_str("\"}}");
    frame(&mut ses, &b);
    b.clear();
    b.push_str("{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}");
    frame(&mut ses, &b);
    b.clear();
    b.push_str(
        "{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{\"textDocument\":{\"uri\":\"file://",
    );
    b.push_str(root);
    b.push_str("/src/main.spc\",\"languageId\":\"super-c\",\"version\":1,\"text\":");
    json::dump_escaped(MAIN_ERR, &mut b);
    b.push_str("}}}");
    frame(&mut ses, &b);
    b.clear();
    b.push_str(
        "{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{\"textDocument\":{\"uri\":\"file://",
    );
    b.push_str(root);
    b.push_str("/src/main.spc\",\"version\":2},\"contentChanges\":[{\"text\":");
    json::dump_escaped(MAIN_OK, &mut b);
    b.push_str("}]}}");
    frame(&mut ses, &b);
    b.clear();
    b.push_str("{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"shutdown\",\"params\":null}");
    frame(&mut ses, &b);
    b.clear();
    b.push_str("{\"jsonrpc\":\"2.0\",\"method\":\"exit\"}");
    frame(&mut ses, &b);
    p.mkfile("session.bin", &ses);

    let rc = lsp_run(root);
    // Exit after shutdown = success.
    assert_eq(rc, 0);

    let mut op = String::from_str(root);
    op.push_str("/out.txt");
    let out_opt = loader::read_file(&op);
    assert(out_opt.is_some());
    let out = out_opt.unwrap();
    let o = out.as_str();
    assert(o.contains("\"hoverProvider\":true"));
    assert(o.contains("\"serverInfo\":{\"name\":\"super-c lsp\""));
    // The on-disk revision publishes the type error at `initialized` (whole-workspace round), the
    // identical opened revision once more; the fixed revision must not re-publish it.
    assert_eq(count(o, "mismatched types: expected 'i32', found 'str'"), 2 as usize);
    assert(count(o, "textDocument/publishDiagnostics") >= 2);
    assert(o.contains("\"severity\":1"));
    assert(o.contains("{\"jsonrpc\":\"2.0\",\"id\":2,\"result\":null}"));
}

// An import that does not resolve is a published diagnostic, and the server writes nothing about it to
// stderr.
@test
fn lsp_load_errors_are_diagnostics_only() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", "import lib::absent;\n\nfn main() i32 {\n    return 0;\n}\n");
    let root = p.dir();
    let mut ses = String::new();
    let mut b = String::from_str(
        "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{\"rootUri\":\"file://",
    );
    b.push_str(root);
    b.push_str("\"}}");
    frame(&mut ses, &b);
    b.clear();
    b.push_str("{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}");
    frame(&mut ses, &b);
    b.clear();
    b.push_str("{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"shutdown\",\"params\":null}");
    frame(&mut ses, &b);
    b.clear();
    b.push_str("{\"jsonrpc\":\"2.0\",\"method\":\"exit\"}");
    frame(&mut ses, &b);
    p.mkfile("session.bin", &ses);
    assert_eq(lsp_run(root), 0);
    let mut op = String::from_str(root);
    op.push_str("/out.txt");
    let out = loader::read_file(&op).unwrap();
    assert(out.as_str().contains("cannot open module 'lib::absent'"), out.as_str());
    let mut ep = String::from_str(root);
    ep.push_str("/err.txt");
    let err = loader::read_file(&ep).unwrap();
    assert(!err.as_str().contains("cannot open module"), err.as_str());
}

// The code the build settings remove (a gated-out item with its visibility modifier, a branch not taken)
// is published to an open document as a hint tagged Unnecessary, which the client fades: once, also for
// a document outside the manifest's closure, which the workspace batch holds too.
@test
fn lsp_inactive_code_fades() {
    let src = "@when(LOCKDEP)\nfn race_only() {}\n\nfn main() i32 {\n    if LOCKDEP {\n        return 1;\n    }\n    return 0;\n}\n";
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", src);
    let extra = "@when(LOCKDEP)\npub fn x() {}\n";
    p.mkfile("src/extra.spc", extra);
    let root = p.dir();
    let mut ses = String::new();
    let mut b = String::new();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{{\"rootUri\":\"file://{}\"}}}}",
        root,
    );
    frame(&mut ses, &b);
    b.clear();
    b.push_str("{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}");
    frame(&mut ses, &b);
    b.clear();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{{\"textDocument\":{{\"uri\":\"file://{}/src/main.spc\",\"languageId\":\"super-c\",\"version\":1,\"text\":",
        root,
    );
    json::dump_escaped(src, &mut b);
    b.push_str("}}}");
    frame(&mut ses, &b);
    b.clear();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{{\"textDocument\":{{\"uri\":\"file://{}/src/extra.spc\",\"languageId\":\"super-c\",\"version\":1,\"text\":",
        root,
    );
    json::dump_escaped(extra, &mut b);
    b.push_str("}}}");
    frame(&mut ses, &b);
    b.clear();
    b.push_str("{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"shutdown\",\"params\":null}");
    frame(&mut ses, &b);
    b.clear();
    b.push_str("{\"jsonrpc\":\"2.0\",\"method\":\"exit\"}");
    frame(&mut ses, &b);
    p.mkfile("session.bin", &ses);
    assert_eq(lsp_run(root), 0);
    let out = loader::read_file(format("{}/out.txt", root).as_str()).unwrap();
    let o = out.as_str();
    // The item `fn race_only() {}` (line 1) and the branch `{ return 1; }` (lines 4 to 6).
    assert(
        o.contains(
            "{\"range\":{\"start\":{\"line\":1,\"character\":0},\"end\":{\"line\":1,\"character\":17}},\"severity\":4",
        ),
    );
    assert(
        o.contains(
            "{\"range\":{\"start\":{\"line\":4,\"character\":15},\"end\":{\"line\":6,\"character\":5}},\"severity\":4",
        ),
    );
    assert(o.contains("\"tags\":[1]"));
    // `pub fn x() {}` with its `pub`, once per publication of extra.spc.
    let xr = "{\"range\":{\"start\":{\"line\":1,\"character\":0},\"end\":{\"line\":1,\"character\":13}},\"severity\":4";
    assert(count(o, xr) >= 1);
    assert_eq(count(o, xr), count(o, "/src/extra.spc\""));
    assert(!o.contains("\"severity\":1"));
}

@test
fn lsp_unknown_method_and_bad_json() {
    let p = cli::proj_new();
    let root = p.dir();
    let mut ses = String::new();
    let mut b = String::from_str(
        "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{\"rootUri\":\"file://",
    );
    b.push_str(root);
    b.push_str("\"}}");
    frame(&mut ses, &b);
    b.clear();
    b.push_str("{\"jsonrpc\":\"2.0\",\"id\":7,\"method\":\"workspace/nonsense\",\"params\":{}}");
    frame(&mut ses, &b);
    b.clear();
    b.push_str("{not json");
    frame(&mut ses, &b);
    b.clear();
    b.push_str("{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"shutdown\",\"params\":null}");
    frame(&mut ses, &b);
    b.clear();
    b.push_str("{\"jsonrpc\":\"2.0\",\"method\":\"exit\"}");
    frame(&mut ses, &b);
    p.mkfile("session.bin", &ses);

    let rc = lsp_run(root);
    assert_eq(rc, 0);

    let mut op = String::from_str(root);
    op.push_str("/out.txt");
    let out = loader::read_file(&op).unwrap();
    let o = out.as_str();
    assert(o.contains("\"id\":7,\"error\":{\"code\":-32601"));
    assert(o.contains("-32700"));
}

const UTIL_SRC: str = "// A 2D point.\npub struct Point {\n    pub x: i32, // horizontal component\n    pub y: i32,\n}\n\nextend Point {\n    // The squared Euclidean norm.\n    pub fn norm2(self: &Point) i32 {\n        return self.x * self.x + self.y * self.y;\n    }\n}\n";
const MAIN_PT: str = "import util;\n\nfn main() i32 {\n    let p = util::Point { x: 3, y: 4 };\n    let n = p.norm2();\n    return n - 25;\n}\n";

@test
fn lsp_positional_features() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/util.spc", UTIL_SRC);
    p.mkfile("src/main.spc", MAIN_PT);
    let root = p.dir();

    let mut ses = String::new();
    let mut b = String::from_str(
        "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{\"rootUri\":\"file://",
    );
    b.push_str(root);
    b.push_str("\"}}");
    frame(&mut ses, &b);
    b.clear();
    b.push_str(
        "{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{\"textDocument\":{\"uri\":\"file://",
    );
    b.push_str(root);
    b.push_str("/src/main.spc\",\"languageId\":\"super-c\",\"version\":1,\"text\":");
    json::dump_escaped(MAIN_PT, &mut b);
    b.push_str("}}}");
    frame(&mut ses, &b);
    // Hover on `p` receiver (line 4 "let n = p.norm2()" -> char 12).
    b.clear();
    b.push_str(
        "{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/hover\",\"params\":{\"textDocument\":{\"uri\":\"file://",
    );
    b.push_str(root);
    b.push_str("/src/main.spc\"},\"position\":{\"line\":4,\"character\":12}}}");
    frame(&mut ses, &b);
    // Definition of norm2 (line 4, char 15) -> util.spc method name.
    b.clear();
    b.push_str(
        "{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"textDocument/definition\",\"params\":{\"textDocument\":{\"uri\":\"file://",
    );
    b.push_str(root);
    b.push_str("/src/main.spc\"},\"position\":{\"line\":4,\"character\":15}}}");
    frame(&mut ses, &b);
    // Hover on the `x` field initializer: the field's trailing same-line comment is its doc.
    b.clear();
    b.push_str(
        "{\"jsonrpc\":\"2.0\",\"id\":22,\"method\":\"textDocument/hover\",\"params\":{\"textDocument\":{\"uri\":\"file://",
    );
    b.push_str(root);
    b.push_str("/src/main.spc\"},\"position\":{\"line\":3,\"character\":26}}}");
    frame(&mut ses, &b);
    // hover on norm2's `self` parameter (util.spc is in the package without being open): the fn
    // docs must NOT leak onto it.
    b.clear();
    b.push_str(
        "{\"jsonrpc\":\"2.0\",\"id\":21,\"method\":\"textDocument/hover\",\"params\":{\"textDocument\":{\"uri\":\"file://",
    );
    b.push_str(root);
    b.push_str("/src/util.spc\"},\"position\":{\"line\":8,\"character\":20}}}");
    frame(&mut ses, &b);
    // Hover on norm2 itself: the doc comment above the method must travel into the hover.
    b.clear();
    b.push_str(
        "{\"jsonrpc\":\"2.0\",\"id\":20,\"method\":\"textDocument/hover\",\"params\":{\"textDocument\":{\"uri\":\"file://",
    );
    b.push_str(root);
    b.push_str("/src/main.spc\"},\"position\":{\"line\":4,\"character\":15}}}");
    frame(&mut ses, &b);
    // Rename Point (line 3, char 19) -> Pt: edits must be the bare name, never the util:: prefix.
    b.clear();
    b.push_str(
        "{\"jsonrpc\":\"2.0\",\"id\":4,\"method\":\"textDocument/rename\",\"params\":{\"textDocument\":{\"uri\":\"file://",
    );
    b.push_str(root);
    b.push_str("/src/main.spc\"},\"position\":{\"line\":3,\"character\":19},\"newName\":\"Pt\"}}");
    frame(&mut ses, &b);
    // Renaming to a keyword must fail.
    b.clear();
    b.push_str(
        "{\"jsonrpc\":\"2.0\",\"id\":5,\"method\":\"textDocument/rename\",\"params\":{\"textDocument\":{\"uri\":\"file://",
    );
    b.push_str(root);
    b.push_str("/src/main.spc\"},\"position\":{\"line\":3,\"character\":19},\"newName\":\"while\"}}");
    frame(&mut ses, &b);
    b.clear();
    b.push_str("{\"jsonrpc\":\"2.0\",\"id\":6,\"method\":\"shutdown\",\"params\":null}");
    frame(&mut ses, &b);
    b.clear();
    b.push_str("{\"jsonrpc\":\"2.0\",\"method\":\"exit\"}");
    frame(&mut ses, &b);
    p.mkfile("session.bin", &ses);

    let rc = lsp_run(root);
    assert_eq(rc, 0);

    let mut op = String::from_str(root);
    op.push_str("/out.txt");
    let out = loader::read_file(&op).unwrap();
    let o = out.as_str();
    // Hover: the receiver's rendered type.
    assert(o.contains("```super-c\\nPoint\\n```"));
    // The doc appears in norm2's hover (id 20) and ONLY there: the param hover (id 21) must not
    // inherit it.
    assert_eq(count(o, "The squared Euclidean norm."), 1 as usize);
    // The field's trailing comment travels into hover.
    assert(o.contains("horizontal component"));
    // Norm2 def site.
    assert(o.contains("/src/util.spc\",\"range\":{\"start\":{\"line\":8,\"character\":11}"));
    // The rename touches both files with the bare name span (line 3 char 18..23 in main).
    assert(
        o.contains(
            "\"range\":{\"start\":{\"line\":3,\"character\":18},\"end\":{\"line\":3,\"character\":23}},\"newText\":\"Pt\"",
        ),
    );
    assert(o.contains("/src/util.spc\":[{\"range\""));
    assert(o.contains("\"id\":5,\"error\":{\"code\":-32803"));
}

// Member completion after `.` runs a probe build (the buffer does not parse mid-edit); formatting
// returns no edits for an already-canonical file; semantic tokens deliver a data array.
const MAIN_DOT: str = "import util;\n\nfn main() i32 {\n    let p = util::Point { x: 3, y: 4 };\n    p.\n    let n = 1;\n    return n;\n}\n";

@test
fn lsp_completion_formatting_tokens() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/util.spc", UTIL_SRC);
    p.mkfile("src/main.spc", MAIN_PT);
    let root = p.dir();

    let mut ses = String::new();
    let mut b = String::from_str(
        "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{\"rootUri\":\"file://",
    );
    b.push_str(root);
    b.push_str("\"}}");
    frame(&mut ses, &b);
    b.clear();
    b.push_str(
        "{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{\"textDocument\":{\"uri\":\"file://",
    );
    b.push_str(root);
    b.push_str("/src/main.spc\",\"languageId\":\"super-c\",\"version\":1,\"text\":");
    json::dump_escaped(MAIN_PT, &mut b);
    b.push_str("}}}");
    frame(&mut ses, &b);
    b.clear();
    b.push_str(
        "{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/formatting\",\"params\":{\"textDocument\":{\"uri\":\"file://",
    );
    b.push_str(root);
    b.push_str("/src/main.spc\"},\"options\":{\"tabSize\":4,\"insertSpaces\":true}}}");
    frame(&mut ses, &b);
    b.clear();
    b.push_str(
        "{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"textDocument/semanticTokens/full\",\"params\":{\"textDocument\":{\"uri\":\"file://",
    );
    b.push_str(root);
    b.push_str("/src/main.spc\"}}}");
    frame(&mut ses, &b);
    // Break the buffer with a dangling `p.` and complete after the dot (line 4, char 6).
    b.clear();
    b.push_str(
        "{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{\"textDocument\":{\"uri\":\"file://",
    );
    b.push_str(root);
    b.push_str("/src/main.spc\",\"version\":2},\"contentChanges\":[{\"text\":");
    json::dump_escaped(MAIN_DOT, &mut b);
    b.push_str("}]}}");
    frame(&mut ses, &b);
    b.clear();
    b.push_str(
        "{\"jsonrpc\":\"2.0\",\"id\":4,\"method\":\"textDocument/completion\",\"params\":{\"textDocument\":{\"uri\":\"file://",
    );
    b.push_str(root);
    b.push_str("/src/main.spc\"},\"position\":{\"line\":4,\"character\":6}}}");
    frame(&mut ses, &b);
    b.clear();
    b.push_str("{\"jsonrpc\":\"2.0\",\"id\":5,\"method\":\"shutdown\",\"params\":null}");
    frame(&mut ses, &b);
    b.clear();
    b.push_str("{\"jsonrpc\":\"2.0\",\"method\":\"exit\"}");
    frame(&mut ses, &b);
    p.mkfile("session.bin", &ses);

    let rc = lsp_run(root);
    assert_eq(rc, 0);

    let mut op = String::from_str(root);
    op.push_str("/out.txt");
    let out = loader::read_file(&op).unwrap();
    let o = out.as_str();
    // Canonical file: no formatting edits.
    assert(o.contains("\"id\":2,\"result\":[]"));
    // Semantic tokens delivered (non-empty).
    assert(o.contains("\"id\":3,\"result\":{\"data\":[") && !o.contains("\"id\":3,\"result\":{\"data\":[]}"));
    // Probe-built member completion.
    assert(o.contains("{\"label\":\"norm2\",\"kind\":2"));
    assert(o.contains("{\"label\":\"x\",\"kind\":5"));
}

// Regression: completion on a mid-edit buffer whose probe build contains switch-arm PATTERN nodes
// (Some/None) once read a pattern node's bytes as a name Span (untagged NodeAs union): a negative
// length that made the server malloc 16 EB and abort. The probe splice lands at the broken cast's
// end, exactly the crashing session.
const MAIN_SWITCH: str = "fn pick(v: i64) i64 {\n    let r = (switch v > 0 {\n        true => v,\n        false => -1,\n    });\n    let w = r as i6\n    return w;\n}\n\nfn main() i64 {\n    return pick(1) - 1;\n}\n";

@test
fn lsp_completion_survives_pattern_nodes() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", MAIN_SWITCH);
    let root = p.dir();

    let mut ses = String::new();
    let mut b = String::from_str(
        "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{\"rootUri\":\"file://",
    );
    b.push_str(root);
    b.push_str("\"}}");
    frame(&mut ses, &b);
    b.clear();
    b.push_str(
        "{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{\"textDocument\":{\"uri\":\"file://",
    );
    b.push_str(root);
    b.push_str("/src/main.spc\",\"languageId\":\"super-c\",\"version\":1,\"text\":");
    json::dump_escaped(MAIN_SWITCH, &mut b);
    b.push_str("}}}");
    frame(&mut ses, &b);
    // Completion at the end of the dangling `r as i6` (line 5, char 19): general path via probe.
    b.clear();
    b.push_str(
        "{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/completion\",\"params\":{\"textDocument\":{\"uri\":\"file://",
    );
    b.push_str(root);
    b.push_str("/src/main.spc\"},\"position\":{\"line\":5,\"character\":19}}}");
    frame(&mut ses, &b);
    b.clear();
    b.push_str("{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"shutdown\",\"params\":null}");
    frame(&mut ses, &b);
    b.clear();
    b.push_str("{\"jsonrpc\":\"2.0\",\"method\":\"exit\"}");
    frame(&mut ses, &b);
    p.mkfile("session.bin", &ses);

    let rc = lsp_run(root);
    // The server must not crash.
    assert_eq(rc, 0);

    let mut op = String::from_str(root);
    op.push_str("/out.txt");
    let out = loader::read_file(&op).unwrap();
    let o = out.as_str();
    // Locals still complete through the probe build.
    assert(o.contains("{\"label\":\"r\""));
    // Builtin type names present.
    assert(o.contains("{\"label\":\"i64\""));
}

// Rename is workspace-relative: a definition outside the workspace (the installed std next to the
// binary) refuses; a workspace that contains its own std (this repo) may rename std symbols.
const MAIN_VEC: str = "fn main() i32 {\n    let mut v = Vector::<i32>::new();\n    v.push(1);\n    return v.len() as i32 - 1;\n}\n";

@test
fn lsp_rename_workspace_relative() {
    // One session covers both states without copying `std/` on disk: initially the workspace holds
    // only the temp project so renaming Vector::push is refused (outside the workspace); after
    // adding SC_STD_DIR as a workspace folder, the same rename returns a WorkspaceEdit touching
    // std/vector.spc (nothing is written to disk) and the workspace's std checks cleanly as std.
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", MAIN_VEC);
    let root = p.dir();
    let std_dir = stdlib::get_env("SC_STD_DIR").unwrap();
    let real_std = fs::realpath(&std_dir).unwrap();
    let std_uri = text::path_to_uri(&real_std);
    let vec_path = format("{}/vector.spc", real_std.as_str());
    let want = text::path_to_uri(&vec_path);

    let mut ses = String::new();
    let mut b = String::new();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{{\"rootUri\":\"file://{}\"}}}}",
        root,
    );
    frame(&mut ses, &b);
    b.clear();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{{\"textDocument\":{{\"uri\":\"file://{}/src/main.spc\",\"languageId\":\"super-c\",\"version\":1,\"text\":",
        root,
    );
    json::dump_escaped(MAIN_VEC, &mut b);
    b.push_str("}}}");
    frame(&mut ses, &b);
    // Outside: std is not a workspace folder -> refused (rename Vector::push at line 2, char 7).
    b.clear();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/rename\",\"params\":{{\"textDocument\":{{\"uri\":\"file://{}/src/main.spc\"}},\"position\":{{\"line\":2,\"character\":7}},\"newName\":\"shove\"}}}}",
        root,
    );
    frame(&mut ses, &b);
    // Inside: add SC_STD_DIR as a workspace folder, then retry the rename.
    b.clear();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"workspace/didChangeWorkspaceFolders\",\"params\":{{\"event\":{{\"added\":[{{\"uri\":\"{}\",\"name\":\"std\"}}],\"removed\":[]}}}}}}",
        std_uri.as_str(),
    );
    frame(&mut ses, &b);
    b.clear();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"textDocument/rename\",\"params\":{{\"textDocument\":{{\"uri\":\"file://{}/src/main.spc\"}},\"position\":{{\"line\":2,\"character\":7}},\"newName\":\"shove\"}}}}",
        root,
    );
    frame(&mut ses, &b);
    b.clear();
    b.push_str("{\"jsonrpc\":\"2.0\",\"id\":4,\"method\":\"shutdown\",\"params\":null}");
    frame(&mut ses, &b);
    b.clear();
    b.push_str("{\"jsonrpc\":\"2.0\",\"method\":\"exit\"}");
    frame(&mut ses, &b);

    let out = {
        p.mkfile("session.bin", &ses);
        assert_eq(lsp_run(root), 0);
        loader::read_file(format("{}/out.txt", root).as_str()).unwrap()
    };
    let o = out.as_str();
    let p3 = o.find("\"id\":3,");
    assert(p3 >= 0, "the second rename answered");
    let before = o.slice(0, p3 as usize);
    let after = o.slice(p3 as usize, o.len());
    assert(before.contains("cannot rename: the definition is outside the workspace"));
    if !after.contains(&want) {
        eprintln("{}", o);
    }
    assert(after.contains(&want));
    assert(after.contains("\"newText\":\"shove\""));
    assert(!after.contains("cannot rename"));
    // The std the workspace holds checks as the std (`loader::batch_module`): no error in it.
    assert(!o.contains("\"severity\":1"), "the workspace's std checks as std");
}

// The compiler regression the server depends on: embedding loader::Package by value from another
// module demands its `[NodeId; BT_COUNT_N]` field's length (an enum-cast const) before the loader
// module is typechecked. A two-module project of the same shape compiles.
@test
fn cross_module_enum_cast_array_len() {
    let p = cli::proj_new();
    p.mkfile(
        "lib.spc",
        M"(pub enum Kind {
    A,
    B,
    C,
    COUNT,
}

pub const N: usize = Kind::COUNT as usize;

pub struct Table {
    pub slots: [u32; N],
}
)",
    );
    p.mkfile(
        "main.spc",
        M"(import lib;

struct Holder {
    pub t: lib::Table,
}

fn main() i32 {
    let h = Holder { t: lib::Table { slots: [1u32, 2u32, 3u32] } };
    return (h.t.slots[2] - 3) as i32;
}
)",
    );
    let r = p.compile("main.spc");
    if !r.ok() {
        r.show();
    }
    assert(r.ok(), "the project compiles");
}

// build.toml is served by the SAME server as .spc: the manifest's own validator supplies the
// diagnostics (so the editor never disagrees with `super-c build`), plus key/section completion and
// hover from the schema.
@test
fn lsp_build_toml() {
    const BAD: str = "bin = \"app\"\nroot = \"src/main.spc\"\nbogus = 1\n\n[profile.release]\nnope = 2\n\n[command.build]\nrun = [\"x\"]\n";
    let p = cli::proj_new();
    p.mkfile("build.toml", BAD);
    p.mkfile("src/main.spc", MAIN_OK);
    let root = p.dir();

    let mut ses = String::new();
    let mut b = String::from_str(
        "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{\"rootUri\":\"file://",
    );
    b.push_str(root);
    b.push_str("\"}}");
    frame(&mut ses, &b);
    b.clear();
    b.push_str("{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}");
    frame(&mut ses, &b);
    b.clear();
    b.push_str(
        "{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{\"textDocument\":{\"uri\":\"file://",
    );
    b.push_str(root);
    b.push_str("/build.toml\",\"languageId\":\"toml\",\"version\":1,\"text\":");
    json::dump_escaped(BAD, &mut b);
    b.push_str("}}}");
    frame(&mut ses, &b);
    b.clear();
    // Hover over `bin` on line 0.
    b.push_str(
        "{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/hover\",\"params\":{\"textDocument\":{\"uri\":\"file://",
    );
    b.push_str(root);
    b.push_str("/build.toml\"},\"position\":{\"line\":0,\"character\":1}}}");
    frame(&mut ses, &b);
    b.clear();
    // Completion at the start of a key line: the top-level keys.
    b.push_str(
        "{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"textDocument/completion\",\"params\":{\"textDocument\":{\"uri\":\"file://",
    );
    b.push_str(root);
    b.push_str("/build.toml\"},\"position\":{\"line\":2,\"character\":0}}}");
    frame(&mut ses, &b);
    b.clear();
    // Completion inside a section header: the section names.
    b.push_str(
        "{\"jsonrpc\":\"2.0\",\"id\":4,\"method\":\"textDocument/completion\",\"params\":{\"textDocument\":{\"uri\":\"file://",
    );
    b.push_str(root);
    b.push_str("/build.toml\"},\"position\":{\"line\":4,\"character\":1}}}");
    frame(&mut ses, &b);
    b.clear();
    b.push_str("{\"jsonrpc\":\"2.0\",\"id\":9,\"method\":\"shutdown\",\"params\":null}");
    frame(&mut ses, &b);
    b.clear();
    b.push_str("{\"jsonrpc\":\"2.0\",\"method\":\"exit\"}");
    frame(&mut ses, &b);
    p.mkfile("session.bin", &ses);

    let rc = lsp_run(root);
    assert_eq(rc, 0);

    let mut op = String::from_str(root);
    op.push_str("/out.txt");
    let out_opt = loader::read_file(&op);
    assert(out_opt.is_some());
    let out = out_opt.unwrap();
    let o = out.as_str();
    // The manifest's own checker produced these.
    assert(o.contains("unknown key 'bogus'"));
    assert(o.contains("unknown profile key 'nope'"));
    assert(o.contains("cannot be overridden"));
    assert(o.contains("\"source\":\"build.toml\""));
    // Hover and both completion flavours.
    assert(o.contains("name of the binary this project builds"));
    assert(o.contains("\"label\":\"out-dir\""));
    assert(o.contains("\"label\":\"profile.\""));
}

const MAIN_CE: str = "const fn sum(n: i64) i64 {\n    let mut s: i64 = 0;\n    let mut i: i64 = 0;\n    while i < n {\n        s += i;\n        i += 1;\n    }\n    return s;\n}\n\nconst N: i64 = sum(5000);\n\nfn main() i32 {\n    return (N - 12497500) as i32;\n}\n";

const fn str_bytes(s: str) []u8 {
    return unsafe Slice::<u8> { ptr: s.ptr(), len: s.len() };
}

// The file/workspace lifecycle: dynamic watcher registration on `initialized`, didClose, a real
// build.toml change on disk reloaded through didChangeWatchedFiles, and a workspace-folder addition.
@test
fn lsp_workspace_lifecycle() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", MAIN_CE);
    let root = p.dir();
    // A second project, reachable only through the workspace folder the session adds.
    let q = cli::proj_new();
    q.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    q.mkfile("src/main.spc", "fn main() i32 {\n    let x: i32 = true;\n    return x;\n}\n");
    let qroot = q.dir();

    let (in_r, mut in_w) = process::pipe().unwrap();
    let (mut out_r, out_w) = process::pipe().unwrap();
    let argv: [str; 2] = [cli::superc_path(), "lsp"];
    let mut cmd = process::Command::new(argv);
    cmd.stdin = process::Redirect::Handle(&in_r);
    cmd.stdout = process::Redirect::Handle(&out_w);
    cmd.stderr = process::Redirect::Null;
    let mut child = process::spawn(cmd).unwrap();
    assert(in_r.close().is_ok());
    assert(out_w.close().is_ok());

    let mut ses1 = String::new();
    let mut b = String::new();
    // initialize with dynamic didChangeWatchedFiles registration advertised -> register_watchers fires.
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{{\"capabilities\":{{\"workspace\":{{\"didChangeWatchedFiles\":{{\"dynamicRegistration\":true}}}}}},\"rootUri\":\"file://{}\"}}}}",
        root,
    );
    frame(&mut ses1, &b);
    b.clear();
    b.push_str("{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}");
    frame(&mut ses1, &b);
    b.clear();
    // Open the document with an error the file on disk does not have, then close it: the overlay
    // reverts to the clean disk text (MAIN_CE, which fits the default const-eval budget).
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{{\"textDocument\":{{\"uri\":\"file://{}/src/main.spc\",\"languageId\":\"super-c\",\"version\":1,\"text\":",
        root,
    );
    json::dump_escaped(MAIN_ERR, &mut b);
    b.push_str("}}}");
    frame(&mut ses1, &b);
    b.clear();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didClose\",\"params\":{{\"textDocument\":{{\"uri\":\"file://{}/src/main.spc\"}}}}}}",
        root,
    );
    frame(&mut ses1, &b);
    // Sync probe: wait until the server has finished processing didClose before mutating build.toml.
    b.clear();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"id\":99,\"method\":\"textDocument/hover\",\"params\":{{\"textDocument\":{{\"uri\":\"file://{}/src/main.spc\"}},\"position\":{{\"line\":12,\"character\":4}}}}}}",
        root,
    );
    frame(&mut ses1, &b);
    in_w.write_all(str_bytes(&ses1)).unwrap();

    let mut out = String::new();
    let mut buf: [u8; 4096] = [0; 4096];
    while !out.as_str().contains("\"id\":99,") {
        let n = out_r.read(buf).unwrap();
        assert(n > 0, "the server answered the sync hover before EOF");
        out.push_bytes(unsafe buf[0..n]);
    }
    assert(!out.as_str().contains("const-eval step budget exceeded"), "default manifest budget succeeds before reload");

    // Modify build.toml on disk to a tight const-eval budget, then notify via didChangeWatchedFiles.
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\nconst-eval-steps = 1000\n");
    let mut ses2 = String::new();
    b.clear();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"workspace/didChangeWatchedFiles\",\"params\":{{\"changes\":[{{\"uri\":\"file://{}/build.toml\",\"type\":2}}]}}}}",
        root,
    );
    frame(&mut ses2, &b);
    b.clear();
    // The second project's folder is added: its own error is published.
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"workspace/didChangeWorkspaceFolders\",\"params\":{{\"event\":{{\"added\":[{{\"uri\":\"file://{}\",\"name\":\"w\"}}],\"removed\":[]}}}}}}",
        qroot,
    );
    frame(&mut ses2, &b);
    b.clear();
    b.push_str("{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"shutdown\",\"params\":null}");
    frame(&mut ses2, &b);
    b.clear();
    b.push_str("{\"jsonrpc\":\"2.0\",\"method\":\"exit\"}");
    frame(&mut ses2, &b);
    in_w.write_all(str_bytes(&ses2)).unwrap();
    assert(in_w.close().is_ok());

    loop {
        let n = out_r.read(buf).unwrap();
        if n == 0 {
            break;
        }
        out.push_bytes(unsafe buf[0..n]);
    }
    assert(child.wait().unwrap() == process::ExitStatus::Code(0));

    // The dynamic watcher registration was sent in response to `initialized`.
    assert(out.as_str().contains("client/registerCapability"), "watchers were registered");
    assert(out.as_str().contains("workspace/didChangeWatchedFiles"), "the watch registration names the method");
    let o = out.as_str();
    // The open overlay's error is published, and after the close the disk text's empty set.
    let err = o.find("mismatched types: expected 'i32', found 'str'");
    let clean = "/src/main.spc\",\"diagnostics\":[]";
    if err < 0 || o.slice(err as usize, o.len()).find(clean) < 0 {
        eprintln("{}", o);
    }
    assert(err >= 0, "the open overlay's error is published");
    assert(o.slice(err as usize, o.len()).find(clean) >= 0, "the close republishes the clean disk text");
    assert(
        o.contains("const-eval step budget exceeded"),
        "didChangeWatchedFiles reloads the modified build.toml and applies its budget",
    );
    assert(o.contains("mismatched types: expected 'i32', found 'bool'"), "the added folder is analyzed");
    assert(o.contains("{\"jsonrpc\":\"2.0\",\"id\":2,\"result\":null}"), "the server answers after the manifest event");
}

// Hover extracts doc comments on pub(package), pub(module), pub(read), sealed, inline @attr,
// and multi-line @attr(...) declarations, both at definitions and at call sites, without leaking
// a function's doc onto its parameter bindings.
@test
fn lsp_hover_docs_visibility_and_attrs() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    let src = "/// Package helper doc.\npub(package) fn pkg_fn(param_x: i32) i32 {\n    return param_x;\n}\n\n/// Module helper doc.\npub(module) fn mod_fn() i32 {\n    return 1;\n}\n\n/// Inline attr doc.\n@always_inline pub(package) fn inl_fn() i32 {\n    return 2;\n}\n\n/// Multi-line attr doc.\n@export(\n    \"dep_fn_sym\"\n)\npub(package) fn dep_fn() i32 {\n    return 3;\n}\n\n/// Sealed iface doc.\npub sealed interface Seal {}\n\nstruct Boxed {\n    /// Read field doc.\n    pub(read) val: i32,\n}\n\nfn main() i32 {\n    let b = Boxed { val: pkg_fn(1) + mod_fn() + inl_fn() + dep_fn() };\n    return b.val;\n}\n";
    p.mkfile("src/main.spc", src);
    let root = p.dir();

    let mut ses = String::new();
    let mut b = String::new();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{{\"rootUri\":\"file://{}\"}}}}",
        root,
    );
    frame(&mut ses, &b);
    b.clear();
    b.push_str("{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}");
    frame(&mut ses, &b);
    b.clear();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{{\"textDocument\":{{\"uri\":\"file://{}/src/main.spc\",\"languageId\":\"super-c\",\"version\":1,\"text\":",
        root,
    );
    json::dump_escaped(src, &mut b);
    b.push_str("}}}");
    frame(&mut ses, &b);

    // 2: pkg_fn def (line 1, col 17)
    // 3: param_x (line 1, col 25) -- must NOT inherit pkg_fn doc
    // 4: mod_fn def (line 6, col 16)
    // 5: inl_fn def (line 11, col 32)
    // 6: dep_fn def (line 19, col 17)
    // 7: Seal def (line 24, col 22)
    // 8: val field def (line 28, col 15)
    // 9: pkg_fn call site (line 32, col 26)
    let lines: [u32; 8] = [1, 1, 6, 11, 19, 24, 28, 32];
    let cols: [u32; 8] = [17, 25, 16, 32, 17, 22, 15, 26];
    for i in 0..8 {
        b.clear();
        b.format_into(
            "{{\"jsonrpc\":\"2.0\",\"id\":{},\"method\":\"textDocument/hover\",\"params\":{{\"textDocument\":{{\"uri\":\"file://{}/src/main.spc\"}},\"position\":{{\"line\":{},\"character\":{}}}}}}}",
            i + 2,
            root,
            lines[i],
            cols[i],
        );
        frame(&mut ses, &b);
    }
    b.clear();
    b.push_str("{\"jsonrpc\":\"2.0\",\"id\":20,\"method\":\"shutdown\",\"params\":null}");
    frame(&mut ses, &b);
    b.clear();
    b.push_str("{\"jsonrpc\":\"2.0\",\"method\":\"exit\"}");
    frame(&mut ses, &b);
    p.mkfile("session.bin", &ses);
    assert_eq(lsp_run(root), 0);
    let outp = format("{}/out.txt", root);
    let out = loader::read_file(&outp).unwrap();
    let o = out.as_str();

    // Extract each hover response slice by id marker.
    let ids: [str; 8] = [
        "\"id\":2,",
        "\"id\":3,",
        "\"id\":4,",
        "\"id\":5,",
        "\"id\":6,",
        "\"id\":7,",
        "\"id\":8,",
        "\"id\":9,",
    ];
    let mut slices = Vector::<str>::new();
    for i in 0..8 {
        let p0 = o.find(ids[i]);
        assert(p0 >= 0, "hover response present");
        let rest = o.slice(p0 as usize, o.len());
        let nl = rest.find("Content-Length:");
        let sl = if nl >= 0 {
            rest.slice(0, nl as usize)
        } else {
            rest
        };
        slices.push(sl);
    }
    assert(slices[0].contains("Package helper doc."), "pub(package) fn shows doc");
    assert(!slices[1].contains("Package helper doc."), "param does not inherit fn doc");
    assert(slices[2].contains("Module helper doc."), "pub(module) fn shows doc");
    assert(slices[3].contains("Inline attr doc."), "inline @attr pub(package) fn shows doc");
    assert(slices[4].contains("Multi-line attr doc."), "multi-line @attr(...) fn shows doc");
    assert(slices[5].contains("Sealed iface doc."), "sealed interface shows doc");
    assert(slices[6].contains("Read field doc."), "pub(read) field shows doc");
    assert(slices[7].contains("Package helper doc."), "call site hover shows pub(package) fn doc");
}

// Incremental close (unsaved revert), incremental closed-file didChangeWatchedFiles, save no-op,
// and evicted batch root workspace/symbol + diagnostics preservation.
@test
fn lsp_close_and_watched_file_incremental() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    let main_ok = "import helper;\nfn main() i32 {\n    return helper::val();\n}\n";
    let main_bad = "import helper;\nfn main() i32 {\n    let x: i32 = \"bad\";\n    return x;\n}\n";
    let helper_ok = "pub fn val() i32 {\n    return 7;\n}\n";
    let helper_bad = "pub fn val() i32 {\n    return \"oops\";\n}\n";
    let swept_src = "pub fn swept_marker_sym() i32 {\n    return 1;\n}\n";
    let extra_src = "fn extra_one() i32 {\n    return 2;\n}\n";
    p.mkfile("src/main.spc", main_ok);
    p.mkfile("src/helper.spc", helper_ok);
    p.mkfile("swept.spc", swept_src);
    p.mkfile("extra.spc", extra_src);
    let root = p.dir();

    let (in_r, mut in_w) = process::pipe().unwrap();
    let (mut out_r, out_w) = process::pipe().unwrap();
    let argv: [str; 2] = [cli::superc_path(), "lsp"];
    let mut cmd = process::Command::new(argv);
    cmd.stdin = process::Redirect::Handle(&in_r);
    cmd.stdout = process::Redirect::Handle(&out_w);
    cmd.stderr = process::Redirect::Null;
    let mut child = process::spawn(cmd).unwrap();
    assert(in_r.close().is_ok());
    assert(out_w.close().is_ok());

    let mut b = String::new();
    let mut s1 = String::new();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{{\"rootUri\":\"file://{}\"}}}}",
        root,
    );
    frame(&mut s1, &b);
    b.clear();
    b.push_str("{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}");
    frame(&mut s1, &b);
    // Open main with unsaved error, then close without saving -> must revert incrementally to clean.
    b.clear();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{{\"textDocument\":{{\"uri\":\"file://{}/src/main.spc\",\"languageId\":\"super-c\",\"version\":1,\"text\":",
        root,
    );
    json::dump_escaped(main_bad, &mut b);
    b.push_str("}}}");
    frame(&mut s1, &b);
    b.clear();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didClose\",\"params\":{{\"textDocument\":{{\"uri\":\"file://{}/src/main.spc\"}}}}}}",
        root,
    );
    frame(&mut s1, &b);
    // Open and close standalone extra.spc, then query workspace/symbol for swept_marker_sym in evicted batch.
    b.clear();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{{\"textDocument\":{{\"uri\":\"file://{}/extra.spc\",\"languageId\":\"super-c\",\"version\":1,\"text\":",
        root,
    );
    json::dump_escaped(extra_src, &mut b);
    b.push_str("}}}");
    frame(&mut s1, &b);
    b.clear();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didClose\",\"params\":{{\"textDocument\":{{\"uri\":\"file://{}/extra.spc\"}}}}}}",
        root,
    );
    frame(&mut s1, &b);
    b.clear();
    b.push_str("{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"workspace/symbol\",\"params\":{\"query\":\"swept_marker\"}}");
    frame(&mut s1, &b);
    in_w.write_all(str_bytes(&s1)).unwrap();

    let mut out = String::new();
    let mut buf: [u8; 4096] = [0; 4096];
    while !out.as_str().contains("\"id\":2,") {
        let n = out_r.read(buf).unwrap();
        assert(n > 0, "server answered workspace/symbol before EOF");
        out.push_bytes(unsafe buf[0..n]);
    }
    assert(out.as_str().contains("swept_marker_sym"), "evicted batch root still serves workspace/symbol");

    // Mutate closed src/helper.spc on disk and notify via didChangeWatchedFiles -> incremental diag.
    p.mkfile("src/helper.spc", helper_bad);
    let mut s2 = String::new();
    b.clear();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"workspace/didChangeWatchedFiles\",\"params\":{{\"changes\":[{{\"uri\":\"file://{}/src/helper.spc\",\"type\":2}}]}}}}",
        root,
    );
    frame(&mut s2, &b);
    b.clear();
    b.push_str("{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"shutdown\",\"params\":null}");
    frame(&mut s2, &b);
    b.clear();
    b.push_str("{\"jsonrpc\":\"2.0\",\"method\":\"exit\"}");
    frame(&mut s2, &b);
    in_w.write_all(str_bytes(&s2)).unwrap();
    assert(in_w.close().is_ok());

    loop {
        let n = out_r.read(buf).unwrap();
        if n == 0 {
            break;
        }
        out.push_bytes(unsafe buf[0..n]);
    }
    assert(child.wait().unwrap() == process::ExitStatus::Code(0));

    let o = out.as_str();
    let e1 = o.find("mismatched types: expected 'i32', found 'str'");
    assert(e1 >= 0, "unsaved error in main published");
    assert(
        o.slice(e1 as usize, o.len()).contains("/src/main.spc\",\"diagnostics\":[]"),
        "didClose reverts unsaved error incrementally",
    );
    assert(
        o.contains("/src/helper.spc") && o.slice(o.find("/src/helper.spc") as usize, o.len()).contains(
            "mismatched types",
        ),
        "closed-file didChangeWatchedFiles updates helper.spc incrementally",
    );
}

// Standalone `.lir` files are served by `super-c lsp`: live parse + verifier diagnostics (push and
// pull) plus full, ranged, and delta semantic tokens.
@test
fn lsp_lir_diagnostics_and_semantic_tokens() {
    const LIR_OK: str = M"(lir v1 ptr 8 vec 0
sym @add1 fn global
fn @add1
  sig (i64) -> i64
  range p0 s 0 100
b0(v0: i64):
  v1 = iconst.i64 1
  v2 = add.i64 v0, v1
  ret v2
)";
    const LIR_BAD_VERIFY: str = M"(lir v1 ptr 8 vec 0
sym @bad fn global
fn @bad
  sig (i64) -> i64
  retseed 1 0 0 0
b0(v0: i64):
  ret v0
)";
    const LIR_BAD_PARSE: str = "lir v99 ptr 8 vec 0\n";

    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", MAIN_OK);
    p.mkfile("sample.lir", LIR_OK);
    let root = p.dir();

    let mut ses = String::new();
    let mut b = String::new();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{{\"rootUri\":\"file://{}\",\"capabilities\":{{\"textDocument\":{{\"semanticTokens\":{{\"requests\":{{\"full\":{{\"delta\":true}}}}}}}}}}}}}}",
        root,
    );
    frame(&mut ses, &b);
    b.clear();
    b.push_str("{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}");
    frame(&mut ses, &b);

    // 1. Open valid `.lir`: expect clean diagnostics + semantic tokens (full, range, delta).
    b.clear();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{{\"textDocument\":{{\"uri\":\"file://{}/sample.lir\",\"languageId\":\"super-c-lir\",\"version\":1,\"text\":",
        root,
    );
    json::dump_escaped(LIR_OK, &mut b);
    b.push_str("}}}");
    frame(&mut ses, &b);

    b.clear();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/semanticTokens/full\",\"params\":{{\"textDocument\":{{\"uri\":\"file://{}/sample.lir\"}}}}}}",
        root,
    );
    frame(&mut ses, &b);

    b.clear();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"textDocument/semanticTokens/range\",\"params\":{{\"textDocument\":{{\"uri\":\"file://{}/sample.lir\"}},\"range\":{{\"start\":{{\"line\":5,\"character\":0}},\"end\":{{\"line\":8,\"character\":0}}}}}}}}",
        root,
    );
    frame(&mut ses, &b);

    b.clear();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"id\":4,\"method\":\"textDocument/semanticTokens/full/delta\",\"params\":{{\"textDocument\":{{\"uri\":\"file://{}/sample.lir\"}},\"previousResultId\":\"1\"}}}}",
        root,
    );
    frame(&mut ses, &b);

    // 2. Edit to a verifier error and pull diagnostics.
    b.clear();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{{\"textDocument\":{{\"uri\":\"file://{}/sample.lir\",\"version\":2}},\"contentChanges\":[{{\"text\":",
        root,
    );
    json::dump_escaped(LIR_BAD_VERIFY, &mut b);
    b.push_str("}]}}");
    frame(&mut ses, &b);

    b.clear();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"id\":5,\"method\":\"textDocument/diagnostic\",\"params\":{{\"textDocument\":{{\"uri\":\"file://{}/sample.lir\"}}}}}}",
        root,
    );
    frame(&mut ses, &b);

    // 3. Edit to a parse error.
    b.clear();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{{\"textDocument\":{{\"uri\":\"file://{}/sample.lir\",\"version\":3}},\"contentChanges\":[{{\"text\":",
        root,
    );
    json::dump_escaped(LIR_BAD_PARSE, &mut b);
    b.push_str("}]}}");
    frame(&mut ses, &b);

    b.clear();
    b.push_str("{\"jsonrpc\":\"2.0\",\"id\":9,\"method\":\"shutdown\",\"params\":null}");
    frame(&mut ses, &b);
    b.clear();
    b.push_str("{\"jsonrpc\":\"2.0\",\"method\":\"exit\"}");
    frame(&mut ses, &b);
    p.mkfile("session.bin", &ses);

    let rc = lsp_run(root);
    assert_eq(rc, 0);

    let mut op = String::from_str(root);
    op.push_str("/out.txt");
    let out = loader::read_file(&op).unwrap();
    let o = out.as_str();
    assert(o.contains("/sample.lir\",\"version\":1,\"diagnostics\":[]"), "valid LIR publishes empty diagnostics");
    assert(
        o.contains("\"id\":2,\"result\":{\"resultId\":\"1\",\"data\":[0,0,3,11,0,"),
        "full semantic tokens start with `lir` keyword",
    );
    assert(o.contains("\"id\":3,\"result\":{\"data\":["), "range semantic tokens return data");
    assert(
        o.contains("\"id\":4,\"result\":{\"resultId\":\"2\",\"edits\":[]}"),
        "delta semantic tokens return empty edits when unchanged",
    );
    assert(
        o.contains("\"source\":\"lir\"") && o.contains("\"code\":\"lir-verify\""),
        "verifier failure publishes lir-verify diagnostic",
    );
    assert(o.contains("retseed nonnull requires a pointer return type"), "verifier error message propagated");
    assert(o.contains("\"id\":5,\"result\":{\"kind\":\"full\""), "pull diagnostics return verifier error");
    assert(o.contains("\"code\":\"lir-parse\""), "parse failure publishes lir-parse diagnostic");
}
