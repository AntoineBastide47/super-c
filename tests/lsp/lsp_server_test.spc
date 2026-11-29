// `super-c lsp` integration: drives the server as a subprocess over a framed JSON-RPC session file and
// asserts on the raw responses: initialize capabilities, publishDiagnostics for a type error, the
// error clearing after a fixing didChange, and a clean shutdown/exit. Also covers the cross-module
// regression behind the server itself: a struct embedding loader::Package by value compiles (its
// builtin_decls array length is an enum-cast const evaluated pre-typecheck).
import tests::cli_harness as cli;
import stdio;
import std::platform::fs;
import module::loader as loader;
import lsp::json as json;
import lsp::text as text;
import lsp::features as feat;
import ast::parser as par;

// URI <-> path, the mapping every request is keyed on. A Windows drive letter is the trap: it sits exactly
// where a URI's authority goes, so parsing `file://C:/x` as scheme+authority+path silently drops the drive
// and every document lookup then misses. All four spellings a client may send must land on the same path,
// and the round trip must be lossless on this platform's own absolute paths.
// The owner is always bound to a local: a `str` taken from a temporary String is read after the temporary
// is freed (`f().as_str()` in a larger expression yields a dangling view), so never phrase it that way.
fn uri_path_is(uri: str, want: str) {
    let got = text::uri_to_path(uri);
    assert_eq(got.as_str(), want);
}

@test
fn uri_path_roundtrip() {
    uri_path_is("file:///home/u/a.spc", "/home/u/a.spc");
    uri_path_is("file://C:/w/a.spc", "C:/w/a.spc");
    uri_path_is("file:///C:/w/a.spc", "C:/w/a.spc");
    uri_path_is("file:///c%3A/w/a.spc", "c:/w/a.spc");
    uri_path_is("file:///home/u/a%20b.spc", "/home/u/a b.spc");
    // A path this platform could hand us survives the round trip.
    let p = if cli::on_windows() {
        "C:/w/a b.spc"
    } else {
        "/home/u/a b.spc"
    };
    let uri = text::path_to_uri(p);
    uri_path_is(&uri, p);
    assert(uri.as_str().starts_with("file:///"), "the authority is empty and the path is absolute");
}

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
    assert(
        feat::attribute_hover("@c.align(4)\nstruct S {}\n", 1).is_none(),
        "the removed '@c.' spelling is no attribute",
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

const MAIN_ERR: str = "fn main() i32 {\n    let x: i32 = \"hello\";\n    return x;\n}\n";
const MAIN_OK: str = "fn main() i32 {\n    let x: i32 = 42;\n    return x;\n}\n";

fn frame(out: &mut String, body: &String) {
    out.format_into("Content-Length: {}\r\n\r\n", body.len());
    out.push_string(body);
}

// The compiler under test, as the harness resolves it: an absolute, `.exe`-suffixed path, because the
// process runner hands the command line straight to CreateProcess on Windows.
fn superc_path() str<'static> {
    return cli::superc_path();
}

// Run `super-c lsp` over the session written to <root>/session.bin, capturing stdout and stderr into
// <root>/out.txt and <root>/err.txt. No shell: the runner binds the three files itself.
fn lsp_run(root: str) i32 {
    return lsp_run_env(root, "");
}

// `lsp_run` with `env` ("NAME=VALUE" pairs) applied to the server.
fn lsp_run_env(root: str, env: str) i32 {
    let mut cmd = String::new();
    cmd.push_str("\"");
    cmd.push_str(superc_path());
    cmd.push_str("\" lsp");
    let mut inp = String::from_str(root);
    inp.push_str("/session.bin");
    let mut outp = String::from_str(root);
    outp.push_str("/out.txt");
    let mut errp = String::from_str(root);
    errp.push_str("/err.txt");
    return cli::run_with(cmd.cstr(), inp.cstr(), outp.cstr(), errp.cstr(), env);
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
    // Semantic tokens delivered.
    assert(o.contains("\"id\":3,\"result\":{\"data\":["));
    // Probe-built member completion.
    assert(o.contains("{\"label\":\"norm2\",\"kind\":2"));
    assert(o.contains("{\"label\":\"x\",\"kind\":5"));
}

// Lint warnings with LintFix payloads surface as quickfix code actions (errors never do).
const MAIN_UNUSED: str = "fn main() i32 {\n    let unused = 1;\n    return 0;\n}\n";

@test
fn lsp_code_actions() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", MAIN_UNUSED);
    let root = p.dir();

    let mut ses = String::new();
    let mut b = String::from_str(
        "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{\"rootUri\":\"file://",
    );
    b.push_str(root);
    // Code-action literals need the client capability (the server returns nothing without it).
    b.push_str(
        "\",\"capabilities\":{\"textDocument\":{\"codeAction\":{\"codeActionLiteralSupport\":{\"codeActionKind\":{\"valueSet\":[]}}}}}}}",
    );
    frame(&mut ses, &b);
    b.clear();
    b.push_str(
        "{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{\"textDocument\":{\"uri\":\"file://",
    );
    b.push_str(root);
    b.push_str("/src/main.spc\",\"languageId\":\"super-c\",\"version\":1,\"text\":");
    json::dump_escaped(MAIN_UNUSED, &mut b);
    b.push_str("}}}");
    frame(&mut ses, &b);
    b.clear();
    b.push_str(
        "{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/codeAction\",\"params\":{\"textDocument\":{\"uri\":\"file://",
    );
    b.push_str(root);
    b.push_str(
        "/src/main.spc\"},\"range\":{\"start\":{\"line\":1,\"character\":8},\"end\":{\"line\":1,\"character\":14}},\"context\":{\"diagnostics\":[]}}}",
    );
    frame(&mut ses, &b);
    b.clear();
    b.push_str("{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"shutdown\",\"params\":null}");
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
    assert(o.contains("\"title\":\"Prefix with '_'\",\"kind\":\"quickfix\""));
    assert(o.contains("\"message\":\"unused variable 'unused'\""));
    // The edit inserts '_' at the binding start (an empty range at line 1, char 8).
    assert(
        o.contains(
            "{\"range\":{\"start\":{\"line\":1,\"character\":8},\"end\":{\"line\":1,\"character\":8}},\"newText\":\"_\"}",
        ),
    );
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

fn rename_session(root: str, doc_uri_prefix: str, ses: &mut String) {
    let mut b = String::from_str(
        "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{\"rootUri\":\"file://",
    );
    b.push_str(root);
    b.push_str("\"}}");
    frame(ses, &b);
    b.clear();
    b.push_str(
        "{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{\"textDocument\":{\"uri\":\"file://",
    );
    b.push_str(doc_uri_prefix);
    b.push_str("/src/main.spc\",\"languageId\":\"super-c\",\"version\":1,\"text\":");
    json::dump_escaped(MAIN_VEC, &mut b);
    b.push_str("}}}");
    frame(ses, &b);
    // rename Vector::push at its call site (line 2, char 7) -> "shove"
    b.clear();
    b.push_str(
        "{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/rename\",\"params\":{\"textDocument\":{\"uri\":\"file://",
    );
    b.push_str(doc_uri_prefix);
    b.push_str("/src/main.spc\"},\"position\":{\"line\":2,\"character\":7},\"newName\":\"shove\"}}");
    frame(ses, &b);
    b.clear();
    b.push_str("{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"shutdown\",\"params\":null}");
    frame(ses, &b);
    b.clear();
    b.push_str("{\"jsonrpc\":\"2.0\",\"method\":\"exit\"}");
    frame(ses, &b);
}

fn run_lsp_session(root: str, ses: &String) String {
    let mut sp = String::from_str(root);
    sp.push_str("/session.bin");
    let f = stdio::fopen(&sp, "wb");
    unsafe stdio::fwrite(ses.as_str().ptr(), 1, ses.len(), f);
    unsafe stdio::fclose(f);
    let rc = lsp_run(root);
    assert_eq(rc, 0);
    let mut op = String::from_str(root);
    op.push_str("/out.txt");
    return loader::read_file(&op).unwrap();
}

@test
fn lsp_rename_workspace_relative() {
    // Outside: a temp workspace does not contain the installed std -> refused.
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", MAIN_VEC);
    let root = p.dir();
    let mut ses = String::new();
    rename_session(root, root, &mut ses);
    let out = run_lsp_session(root, &ses);
    assert(out.as_str().contains("cannot rename: the definition is outside the workspace"));

    // Inside: a workspace that holds the std it uses (`SC_STD_DIR` names its copy); renaming
    // Vector::push answers with edits that reach its std/vector.spc (nothing is written: rename only
    // RETURNS a WorkspaceEdit).
    let p2 = cli::proj_new();
    p2.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p2.mkfile("src/main.spc", MAIN_VEC);
    let root2 = p2.dir();
    cli::copy_std(root2);
    let mut ses2 = String::new();
    rename_session(root2, root2, &mut ses2);
    let mut sp = String::from_str(root2);
    sp.push_str("/session.bin");
    let f = stdio::fopen(&sp, "wb");
    unsafe stdio::fwrite(ses2.as_str().ptr(), 1, ses2.len(), f);
    unsafe stdio::fclose(f);
    let rc = lsp_run_env(root2, format("SC_STD_DIR={}/sc/std", root2).as_str());
    assert_eq(rc, 0);
    let mut op = String::from_str(root2);
    op.push_str("/out.txt");
    let out2 = loader::read_file(&op).unwrap();
    // The edits are keyed by the URI of the resolved path (`/private/var` on macOS; a drive's colon is
    // `%3A` there on Windows).
    let real = fs::realpath(root2).unwrap();
    let vec_path = format("{}/sc/std/vector.spc", real.as_str());
    let want = text::path_to_uri(&vec_path);
    if !out2.as_str().contains(&want) {
        eprintln("{}", out2.as_str());
    }
    assert(out2.as_str().contains(&want));
    assert(out2.as_str().contains("\"newText\":\"shove\""));
    assert(!out2.as_str().contains("cannot rename"));
    // The std the workspace holds checks as the std (`loader::batch_module`): no error in it.
    assert(!out2.as_str().contains("\"severity\":1"), "the workspace's std checks as std");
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
    let BAD: str = "bin = \"app\"\nroot = \"src/main.spc\"\nbogus = 1\n\n[profile.release]\nnope = 2\n\n[command.build]\nrun = [\"x\"]\n";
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

// The file/workspace lifecycle: dynamic watcher registration on `initialized`, didClose, a
// build.toml change through didChangeWatchedFiles (manifest reload), and a workspace-folder addition.
@test
fn lsp_workspace_lifecycle() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", MAIN_OK);
    let root = p.dir();
    // A second project, reachable only through the workspace folder the session adds.
    let q = cli::proj_new();
    q.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    q.mkfile("src/main.spc", "fn main() i32 {\n    let x: i32 = true;\n    return x;\n}\n");
    let qroot = q.dir();

    let mut ses = String::new();
    let mut b = String::new();
    // initialize with dynamic didChangeWatchedFiles registration advertised -> register_watchers fires.
    b.push_str(
        "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{\"capabilities\":{\"workspace\":{\"didChangeWatchedFiles\":{\"dynamicRegistration\":true}}},\"rootUri\":\"file://",
    );
    b.push_str(root);
    b.push_str("\"}}");
    frame(&mut ses, &b);
    b.clear();
    b.push_str("{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}");
    frame(&mut ses, &b);
    b.clear();
    // Open the document with an error the file on disk does not have, then close it: the overlay
    // reverts to the clean disk text.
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
        "{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didClose\",\"params\":{\"textDocument\":{\"uri\":\"file://",
    );
    b.push_str(root);
    b.push_str("/src/main.spc\"}}}");
    frame(&mut ses, &b);
    b.clear();
    // A build.toml change arrives as a watched-file event: the manifest reloads (the file is unchanged
    // on disk, so only the server's answers after it show it was handled).
    b.push_str(
        "{\"jsonrpc\":\"2.0\",\"method\":\"workspace/didChangeWatchedFiles\",\"params\":{\"changes\":[{\"uri\":\"file://",
    );
    b.push_str(root);
    b.push_str("/build.toml\",\"type\":2}]}}");
    frame(&mut ses, &b);
    b.clear();
    // The second project's folder is added: its own error is published.
    b.push_str(
        "{\"jsonrpc\":\"2.0\",\"method\":\"workspace/didChangeWorkspaceFolders\",\"params\":{\"event\":{\"added\":[{\"uri\":\"file://",
    );
    b.push_str(qroot);
    b.push_str("\",\"name\":\"w\"}],\"removed\":[]}}}");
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
    // The dynamic watcher registration was sent in response to `initialized`.
    assert(out.as_str().contains("client/registerCapability"), "watchers were registered");
    assert(out.as_str().contains("workspace/didChangeWatchedFiles"), "the watch registration names the method");
    let o = out.as_str();
    // The open overlay's error is published, and after the close the disk text's empty set.
    let err = o.find("mismatched types: expected 'i32', found 'str'");
    // The server names files by their real path, so match the tail: only this project's file can
    // publish an empty set (the second project's always has its error).
    let clean = "/src/main.spc\",\"diagnostics\":[]";
    if err < 0 || o.slice(err as usize, o.len()).find(clean) < 0 {
        eprintln("{}", o);
    }
    assert(err >= 0, "the open overlay's error is published");
    assert(o.slice(err as usize, o.len()).find(clean) >= 0, "the close republishes the clean disk text");
    assert(o.contains("mismatched types: expected 'i32', found 'bool'"), "the added folder is analyzed");
    assert(o.contains("{\"jsonrpc\":\"2.0\",\"id\":2,\"result\":null}"), "the server answers after the manifest event");
}
