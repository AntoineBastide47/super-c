// LSP v2 integration: lifecycle gating, request validation, cancellation, context-aware completion
// (attributes, attribute arguments, lexical scope, member privacy, labels, imports), rename safety
// (prepareRename, conflicts, interface relations), and the navigation features: all driven as
// framed JSON-RPC sessions against a `super-c lsp` subprocess, plus the parser's attribute
// inventory as the completion source of truth.
import target::table as tgt;
import tests::cli_harness as cli;
import module::loader as loader;
import lsp::json as json;
import ast::parser as par;
import driver_shim as shim;
import std::platform::fs;

fn frame(out: &mut String, body: &String) {
    out.format_into("Content-Length: {}\r\n\r\n", body.len());
    out.push_string(body);
}

fn lsp_run(root: str) i32 {
    return lsp_run_args(root, "");
}

// `lsp_run` with command-line options `args` after `lsp`.
fn lsp_run_args(root: str, args: str) i32 {
    let mut cmd = String::new();
    cmd.push_str("\"");
    cmd.push_str(cli::superc_path());
    cmd.push_str("\" lsp");
    cmd.push_str(args);
    let mut inp = String::from_str(root);
    inp.push_str("/session.bin");
    let mut outp = String::from_str(root);
    outp.push_str("/out.txt");
    let mut errp = String::from_str(root);
    errp.push_str("/err.txt");
    return cli::run_io(cmd.cstr(), inp.cstr(), outp.cstr(), errp.cstr());
}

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

fn push_init(ses: &mut String, root: str) {
    let mut b = String::from_str(
        "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{\"rootUri\":\"file://",
    );
    b.push_str(root);
    b.push_str(
        "\",\"capabilities\":{\"textDocument\":{\"documentSymbol\":{\"hierarchicalDocumentSymbolSupport\":true}}}}}",
    );
    frame(ses, &b);
}

fn push_open(ses: &mut String, root: str, rel: str, src: str) {
    let mut b = String::from_str(
        "{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{\"textDocument\":{\"uri\":\"file://",
    );
    b.push_str(root);
    b.push_byte(b'/');
    b.push_str(rel);
    b.push_str("\",\"languageId\":\"super-c\",\"version\":1,\"text\":");
    json::dump_escaped(src, &mut b);
    b.push_str("}}}");
    frame(ses, &b);
}

fn push_req_at(ses: &mut String, root: str, rel: str, id: i64, method: str, line: i64, ch: i64) {
    let mut b = String::new();
    b.format_into("{{\"jsonrpc\":\"2.0\",\"id\":{},\"method\":\"", id);
    b.push_str(method);
    b.push_str("\",\"params\":{\"textDocument\":{\"uri\":\"file://");
    b.push_str(root);
    b.push_byte(b'/');
    b.push_str(rel);
    b.format_into("\"}},\"position\":{{\"line\":{},\"character\":{}}}}}}}", line, ch);
    frame(ses, &b);
}

fn push_shutdown_exit(ses: &mut String, id: i64) {
    let mut b = String::new();
    b.format_into("{{\"jsonrpc\":\"2.0\",\"id\":{},\"method\":\"shutdown\",\"params\":null}}", id);
    frame(ses, &b);
    b.clear();
    b.push_str("{\"jsonrpc\":\"2.0\",\"method\":\"exit\"}");
    frame(ses, &b);
}

fn read_out(root: str) String {
    let mut op = String::from_str(root);
    op.push_str("/out.txt");
    return loader::read_file(&op).unwrap();
}

// Lifecycle, validation, cancellation.

const MAIN_OK: str = "fn main() i32 {\n    return 0;\n}\n";

@test
fn lsp_lifecycle_and_cancellation() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", MAIN_OK);
    let root = p.dir();

    let mut ses = String::new();
    let mut b = String::new();
    // A request before initialize: -32002.
    b.push_str("{\"jsonrpc\":\"2.0\",\"id\":10,\"method\":\"textDocument/hover\",\"params\":{}}");
    frame(&mut ses, &b);
    push_init(&mut ses, root);
    // A second initialize: rejected.
    b.clear();
    b.push_str("{\"jsonrpc\":\"2.0\",\"id\":11,\"method\":\"initialize\",\"params\":{}}");
    frame(&mut ses, &b);
    // A bad jsonrpc version: rejected.
    b.clear();
    b.push_str("{\"jsonrpc\":\"1.0\",\"id\":12,\"method\":\"textDocument/hover\",\"params\":{}}");
    frame(&mut ses, &b);
    // An invalid id type: rejected without a crash.
    b.clear();
    b.push_str("{\"jsonrpc\":\"2.0\",\"id\":[1],\"method\":\"textDocument/hover\",\"params\":{}}");
    frame(&mut ses, &b);
    // Cancel id 13, then send request 13: RequestCancelled, no work.
    b.clear();
    b.push_str("{\"jsonrpc\":\"2.0\",\"method\":\"$/cancelRequest\",\"params\":{\"id\":13}}");
    frame(&mut ses, &b);
    b.clear();
    b.push_str("{\"jsonrpc\":\"2.0\",\"id\":13,\"method\":\"textDocument/hover\",\"params\":{}}");
    frame(&mut ses, &b);
    push_shutdown_exit(&mut ses, 14);
    p.mkfile("session.bin", &ses);

    let rc = lsp_run(root);
    assert_eq(rc, 0);
    let out = read_out(root);
    let o = out.as_str();
    // Not initialized.
    assert(o.contains("-32002"));
    // Repeated initialize.
    assert(o.contains("already accepted"));
    // Bad jsonrpc.
    assert(o.contains("\"id\":12") && o.contains("-32600"));
    // Canceled before dispatch.
    assert(o.contains("-32800"));
    assert(o.contains("\"positionEncoding\":\"utf-16\""));
    assert(o.contains("signatureHelpProvider"));
}

// Completion suite: lexical scope, loop labels, cross-module member privacy, attributes and
// attribute arguments, @derive visibility, and import paths in one shared server session.

const SCOPE_AND_LABEL_SRC: str = "fn first() i32 {\n    let alpha = 1;\n    return alpha;\n}\n\nfn second() i32 {\n    let beta = 2;\n    return beta;\n}\n\nfn third(o: Option<i32>) i32 {\n    switch o {\n        Some(inner) => {\n            return inner;\n        },\n        None => {},\n    }\n    return 0;\n}\n\nfn main() i32 {\n    'outer: while true {\n        break 'outer;\n    }\n    return first() + second() + third(None) - 3;\n}\n";
const UTIL_SRC: str = "pub struct Box2 {\n    pub w: i32,\n    h: i32,\n}\n\npub fn make() Box2 {\n    return Box2 { w: 1, h: 2 };\n}\n";
const PRIV_MAIN: str = "import priv_util;\n\nfn main() i32 {\n    let b = priv_util::make();\n    let x = b.\n    return 0;\n}\n";

@test
fn lsp_completion_suite() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", SCOPE_AND_LABEL_SRC);
    // Util imports hidden, so hidden is IN the package; main itself never imports it.
    p.mkfile(
        "src/util.spc",
        "import hidden;\n\npub interface VisibleIface {\n    fn probe(self: &Self) i32;\n}\n\npub fn touch() {\n    hidden::unused();\n}\n",
    );
    p.mkfile(
        "src/hidden.spc",
        "pub interface HiddenIface {\n    fn probe2(self: &Self) i32;\n}\n\npub fn unused() {}\n",
    );
    p.mkfile("src/priv_util.spc", UTIL_SRC);
    let root = p.dir();

    let mut ses = String::new();
    push_init(&mut ses, root);
    // v1: lexical scope + loop labels (clean initial build).
    push_open(&mut ses, root, "src/main.spc", SCOPE_AND_LABEL_SRC);
    push_req_at(&mut ses, root, "src/main.spc", 2, "textDocument/completion", 7, 4);
    push_req_at(&mut ses, root, "src/main.spc", 3, "textDocument/completion", 17, 4);
    push_req_at(&mut ses, root, "src/main.spc", 4, "textDocument/completion", 22, 15);
    // v2: cross-module member privacy after `b.`.
    push_did_change_full(&mut ses, root, "src/main.spc", 2, PRIV_MAIN);
    push_req_at(&mut ses, root, "src/main.spc", 5, "textDocument/completion", 4, 14);
    // v3: attribute names right after '@'.
    push_did_change_full(&mut ses, root, "src/main.spc", 3, "@\nfn main() i32 {\n    return 0;\n}\n");
    push_req_at(&mut ses, root, "src/main.spc", 6, "textDocument/completion", 0, 1);
    // v4: @platform(...) arguments.
    push_did_change_full(&mut ses, root, "src/main.spc", 4, "@platform(mac)\nfn main() i32 {\n    return 0;\n}\n");
    push_req_at(&mut ses, root, "src/main.spc", 7, "textDocument/completion", 0, 13);
    // v5: @derive(...) prelude interfaces.
    push_did_change_full(
        &mut ses,
        root,
        "src/main.spc",
        5,
        "@derive(Clo)\nstruct P {\n    pub x: i32,\n}\n\nfn main() i32 {\n    return 0;\n}\n",
    );
    push_req_at(&mut ses, root, "src/main.spc", 8, "textDocument/completion", 0, 11);
    // v6: @derive(...) visibility across imported vs unimported package modules.
    push_did_change_full(
        &mut ses,
        root,
        "src/main.spc",
        6,
        "import util;\n\n@derive(Vis)\nstruct P {\n    pub x: i32,\n}\n\nfn main() i32 {\n    util::touch();\n    return 0;\n}\n",
    );
    push_req_at(&mut ses, root, "src/main.spc", 9, "textDocument/completion", 2, 11);
    // v7: import paths after `import `, `import std::`, and `import std::collections::`.
    push_did_change_full(
        &mut ses,
        root,
        "src/main.spc",
        7,
        "import \nimport std::\nimport std::collections::\nfn main() i32 {\n    return 0;\n}\n",
    );
    push_req_at(&mut ses, root, "src/main.spc", 10, "textDocument/completion", 0, 7);
    push_req_at(&mut ses, root, "src/main.spc", 36, "textDocument/completion", 1, 12);
    push_req_at(&mut ses, root, "src/main.spc", 37, "textDocument/completion", 2, 25);
    // v8: declaration-name slots suppress unrelated completions while type/pattern/call/literal slots stay active.
    let decl_src = "struct MyBox<T, U> {\n    pub val: T,\n    next: i32,\n}\nenum MyE { Red, Blue }\nunion MyU { a: i32, b: f32 }\nconst MY_C: i32 = 1;\nstatic mut MY_SM: i32 = 1;\npub fn my_fn<A, B>(p: &mut String, q: *const String, mut r: i32) i32\n    ensures |res| res >= 0\n{\n    let my_v: String = String::from_str(\"a\");\n    let mut my_m = 0;\n    for idx in 0..1 {}\n    if let Some(v) = Option::<i32>::Some(1) {\n        my_m += v;\n    }\n    let b = MyBox::<i32, i32> { val: 1, next: 2 };\n    return my_m + (my_v.len() as i32) + b.next;\n}\n";
    push_did_change_full(&mut ses, root, "src/main.spc", 8, decl_src);
    push_req_at(&mut ses, root, "src/main.spc", 11, "textDocument/completion", 0, 9);
    push_req_at(&mut ses, root, "src/main.spc", 12, "textDocument/completion", 4, 7);
    push_req_at(&mut ses, root, "src/main.spc", 13, "textDocument/completion", 8, 10);
    push_req_at(&mut ses, root, "src/main.spc", 14, "textDocument/completion", 11, 10);
    push_req_at(&mut ses, root, "src/main.spc", 15, "textDocument/completion", 12, 14);
    push_req_at(&mut ses, root, "src/main.spc", 16, "textDocument/completion", 13, 10);
    push_req_at(&mut ses, root, "src/main.spc", 17, "textDocument/completion", 6, 9);
    push_req_at(&mut ses, root, "src/main.spc", 18, "textDocument/completion", 8, 29);
    push_req_at(&mut ses, root, "src/main.spc", 19, "textDocument/completion", 8, 47);
    push_req_at(&mut ses, root, "src/main.spc", 20, "textDocument/completion", 14, 13);
    push_req_at(&mut ses, root, "src/main.spc", 21, "textDocument/completion", 7, 14);
    push_req_at(&mut ses, root, "src/main.spc", 22, "textDocument/completion", 8, 20);
    push_req_at(&mut ses, root, "src/main.spc", 23, "textDocument/completion", 8, 36);
    push_req_at(&mut ses, root, "src/main.spc", 24, "textDocument/completion", 8, 58);
    push_req_at(&mut ses, root, "src/main.spc", 25, "textDocument/completion", 0, 14);
    push_req_at(&mut ses, root, "src/main.spc", 26, "textDocument/completion", 0, 17);
    push_req_at(&mut ses, root, "src/main.spc", 27, "textDocument/completion", 8, 14);
    push_req_at(&mut ses, root, "src/main.spc", 28, "textDocument/completion", 1, 10);
    push_req_at(&mut ses, root, "src/main.spc", 29, "textDocument/completion", 2, 6);
    push_req_at(&mut ses, root, "src/main.spc", 30, "textDocument/completion", 4, 13);
    push_req_at(&mut ses, root, "src/main.spc", 31, "textDocument/completion", 4, 18);
    push_req_at(&mut ses, root, "src/main.spc", 32, "textDocument/completion", 5, 13);
    push_req_at(&mut ses, root, "src/main.spc", 33, "textDocument/completion", 9, 15);
    push_req_at(&mut ses, root, "src/main.spc", 34, "textDocument/completion", 17, 22);
    push_req_at(&mut ses, root, "src/main.spc", 35, "textDocument/completion", 17, 34);
    push_shutdown_exit(&mut ses, 99);
    p.mkfile("session.bin", &ses);

    assert_eq(lsp_run(root), 0);
    let out = read_out(root);
    let o = out.as_str();

    // Lexical scope: in-scope local offered, sibling function's local and closed match-arm binder omitted.
    let r2 = response_of(o, "\"id\":2,");
    assert(r2.contains("{\"label\":\"beta\""));
    assert(!r2.contains("{\"label\":\"alpha\""));
    let r3 = response_of(o, "\"id\":3,");
    assert(!r3.contains("{\"label\":\"inner\""));
    assert(r3.contains("{\"label\":\"o\""));
    // Loop labels.
    let r4 = response_of(o, "\"id\":4,");
    assert(r4.contains("{\"label\":\"outer\""));
    // Member privacy: public field offered, private field withheld.
    let r5 = response_of(o, "\"id\":5,");
    assert(r5.contains("{\"label\":\"w\""));
    assert(!r5.contains("{\"label\":\"h\""));
    // Attribute inventory.
    let r6 = response_of(o, "\"id\":6,");
    assert(r6.contains("{\"label\":\"cold\""));
    assert(r6.contains("{\"label\":\"always_inline\""));
    assert(r6.contains("{\"label\":\"export\""));
    assert(r6.contains("{\"label\":\"test\""));
    assert(r6.contains("{\"label\":\"test_init\""));
    assert(r6.contains("{\"label\":\"derive\""));
    assert(r6.contains("{\"label\":\"platform\""));
    assert(r6.contains("{\"label\":\"reflect\""));
    assert(r6.contains("{\"label\":\"emit_macro\""));
    assert(r6.contains("{\"label\":\"no_const\""));
    assert(r6.contains("{\"label\":\"fmt.skip\""));
    assert(r6.contains("{\"label\":\"bench\""));
    // @platform arguments.
    let r7 = response_of(o, "\"id\":7,");
    assert(r7.contains("{\"label\":\"macos\""));
    assert(r7.contains("{\"label\":\"linux\""));
    assert(r7.contains("{\"label\":\"windows\""));
    assert(r7.contains("{\"label\":\"wasm\""));
    // @derive prelude interfaces.
    let r8 = response_of(o, "\"id\":8,");
    assert(r8.contains("{\"label\":\"Clone\""));
    assert(r8.contains("{\"label\":\"Format\""));
    assert(r8.contains("{\"label\":\"Hash\""));
    // @derive visibility.
    let r9 = response_of(o, "\"id\":9,");
    assert(r9.contains("{\"label\":\"VisibleIface\""));
    assert(!r9.contains("HiddenIface"));
    assert(r9.contains("{\"label\":\"Clone\""));
    // Import paths: disk-discovered std/project modules with Module kind (9), no `__std::` leaks, and `::` segment completion.
    let r10 = response_of(o, "\"id\":10,");
    assert(!r10.contains("__std::"), "import completion hides internal __std:: prelude modules");
    assert(r10.contains("{\"label\":\"std\",\"kind\":9"), "import completion offers std namespace");
    assert(r10.contains("{\"label\":\"std::simd\",\"kind\":9"), "import completion offers unloaded std::simd");
    assert(r10.contains("{\"label\":\"std::spec::seq\",\"kind\":9"), "import completion offers std::spec::seq");
    assert(r10.contains("{\"label\":\"util\",\"kind\":9"), "import completion offers project module util");
    let r36 = response_of(o, "\"id\":36,");
    assert(r36.contains("{\"label\":\"simd\",\"kind\":9"), "import std:: offers simd");
    assert(r36.contains("{\"label\":\"collections\",\"kind\":9"), "import std:: offers collections namespace");
    assert(
        r36.contains("{\"label\":\"collections::btree\",\"kind\":9"),
        "import std:: offers nested collections::btree",
    );
    assert(!r36.contains("{\"label\":\"std::simd\""), "import std:: strips std:: prefix");
    let r37 = response_of(o, "\"id\":37,");
    assert(r37.contains("{\"label\":\"btree\",\"kind\":9"), "import std::collections:: offers btree");
    assert(r37.contains("{\"label\":\"deque\",\"kind\":9"), "import std::collections:: offers deque");
    assert(!r37.contains("{\"label\":\"std::collections::btree\""), "import std::collections:: strips prefix");
    // Declaration-name slots suppress unrelated completions; `let`/`const` keep only `mut`/`fn`.
    let r11 = response_of(o, "\"id\":11,");
    assert(r11.contains("\"items\":[]"), "struct name slot suppresses completions");
    let r12 = response_of(o, "\"id\":12,");
    assert(r12.contains("\"items\":[]"), "enum name slot suppresses completions");
    let r13 = response_of(o, "\"id\":13,");
    assert(r13.contains("\"items\":[]"), "fn name slot suppresses completions");
    let r14 = response_of(o, "\"id\":14,");
    assert(r14.contains("{\"label\":\"mut\",\"kind\":14"), "let slot offers only mut");
    assert(!r14.contains("{\"label\":\"fn\""), "let slot omits unrelated keywords");
    let r15 = response_of(o, "\"id\":15,");
    assert(r15.contains("\"items\":[]"), "let mut name slot suppresses completions");
    let r16 = response_of(o, "\"id\":16,");
    assert(r16.contains("\"items\":[]"), "for binder name slot suppresses completions");
    let r17 = response_of(o, "\"id\":17,");
    assert(r17.contains("{\"label\":\"fn\",\"kind\":14"), "const slot offers only fn");
    assert(!r17.contains("{\"label\":\"struct\""), "const slot omits unrelated keywords");
    // Positive controls: `&mut T`, `*const T`, and `if let Pat` keep normal completions.
    let r18 = response_of(o, "\"id\":18,");
    assert(r18.contains("{\"label\":\"String\""), "&mut type position keeps completions");
    let r19 = response_of(o, "\"id\":19,");
    assert(r19.contains("{\"label\":\"String\""), "*const type position keeps completions");
    let r20 = response_of(o, "\"id\":20,");
    assert(r20.contains("{\"label\":\"Option\""), "if let pattern position keeps completions");
    let r21 = response_of(o, "\"id\":21,");
    assert(r21.contains("\"items\":[]"), "static mut name slot suppresses completions");
    let r22 = response_of(o, "\"id\":22,");
    assert(r22.contains("\"items\":[]"), "first fn parameter name suppresses completions");
    let r23 = response_of(o, "\"id\":23,");
    assert(r23.contains("\"items\":[]"), "second fn parameter name suppresses completions");
    let r24 = response_of(o, "\"id\":24,");
    assert(r24.contains("\"items\":[]"), "mut fn parameter name suppresses completions");
    let r25 = response_of(o, "\"id\":25,");
    assert(r25.contains("\"items\":[]"), "struct first generic param suppresses completions");
    let r26 = response_of(o, "\"id\":26,");
    assert(r26.contains("\"items\":[]"), "struct second generic param suppresses completions");
    let r27 = response_of(o, "\"id\":27,");
    assert(r27.contains("\"items\":[]"), "fn generic param suppresses completions");
    let r28 = response_of(o, "\"id\":28,");
    assert(r28.contains("\"items\":[]"), "struct pub field name suppresses completions");
    let r29 = response_of(o, "\"id\":29,");
    assert(r29.contains("\"items\":[]"), "struct field name after comma suppresses completions");
    let r30 = response_of(o, "\"id\":30,");
    assert(r30.contains("\"items\":[]"), "enum first variant name suppresses completions");
    let r31 = response_of(o, "\"id\":31,");
    assert(r31.contains("\"items\":[]"), "enum second variant name suppresses completions");
    let r32 = response_of(o, "\"id\":32,");
    assert(r32.contains("\"items\":[]"), "union field name suppresses completions");
    let r33 = response_of(o, "\"id\":33,");
    assert(r33.contains("\"items\":[]"), "ensures closure binder suppresses completions");
    let r34 = response_of(o, "\"id\":34,");
    assert(r34.contains("{\"label\":\"String\""), "turbofish type arg keeps completions");
    let r35 = response_of(o, "\"id\":35,");
    assert(r35.contains("{\"label\":\"my_m\""), "struct literal keeps completions");
}

// Navigation, hover, rename, and reflection suite in one multi-module workspace (one prelude load).

const NAV_SRC: str = "struct Point {\n    pub x: i32,\n    pub y: i32,\n}\n\nfn add(a: i32, b: i32) i32 {\n    return a + b;\n}\n\npub fn run() i32 {\n    let p = Point { x: 1, y: 2 };\n    let s = add(p.x, p.y);\n    return s - 3;\n}\n";
const ALIGN_SRC: str = "const WIDTH: u32 = 64;\n\n@align(WIDTH)\nstruct S {\n    pub x: i32,\n}\n\npub fn run() i32 {\n    return sizeof(S) as i32 - 64;\n}\n";
const RENAME_SRC: str = "fn foo() i32 {\n    return 1;\n}\n\nfn bar() i32 {\n    return foo();\n}\n\npub fn run() i32 {\n    return bar() - 1;\n}\n";
const IFACE_SRC: str = "interface Greet {\n    fn hi(self: &Self) i32;\n}\n\nstruct S {\n    pub x: i32,\n}\n\nextend S as Greet {\n    pub fn hi(self: &Self) i32 {\n        return self.x;\n    }\n}\n\npub fn run() i32 {\n    let s = S { x: 1 };\n    return s.hi() - 1;\n}\n";
const CR_DOC: str = "// Doubles\r// its input.\r@noinline\rfn twice(x: i32) i32 {\r    return x * 2;\r}\r\rpub fn run() i32 {\r    return twice(0);\r}\r";
const REFLECT_SRC: str = "struct P {\n    @reflect(hidden)\n    pub x: i32,\n}\n\nfn count<T>(v: &T) usize {\n    let ti = Reflect::type_info::<T>();\n    let mut n = ti.methods.len;\n    inline for f in Reflect::fields(v) {\n        if f.has_meta(\"hidden\") {\n            n += f.index;\n        }\n    }\n    return n;\n}\n\nenum E {\n    A,\n    B,\n}\n\nfn tag(e: &E) i32 {\n    let mut t = 0;\n    inline for v in Reflect::variants(e) {\n        if v.is_active {\n            t = v.tag;\n        }\n    }\n    return t;\n}\n\npub fn run() i32 {\n    let p = P { x: 1 };\n    let m = Reflect::type_info::<P>().method(\"none\");\n    return count(&p) as i32 + tag(&E::A) + m.is_some() as i32;\n}\n";
const HEADER_SRC: str = "extern \"C\" \"time.h\" {\n    struct tm {\n        /// Seconds after the minute.\n        pub tm_sec: i32,\n        pub tm_min: i32,\n    }\n}\n\npub fn run() i32 {\n    let t = tm { tm_sec: 1 };\n    return t.tm_sec - 1;\n}\n";
const NAV_MAIN: str = "import nav_mod;\nimport align_mod;\nimport rename_mod;\nimport iface_mod;\nimport cr_mod;\nimport reflect_mod;\nimport header_mod;\n\nfn main() i32 {\n    return nav_mod::run() + align_mod::run() + rename_mod::run() + iface_mod::run() + cr_mod::run() + reflect_mod::run() + header_mod::run();\n}\n";

@test
fn lsp_navigation_and_hover_suite() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", NAV_MAIN);
    p.mkfile("src/nav_mod.spc", NAV_SRC);
    p.mkfile("src/align_mod.spc", ALIGN_SRC);
    p.mkfile("src/rename_mod.spc", RENAME_SRC);
    p.mkfile("src/iface_mod.spc", IFACE_SRC);
    p.mkfile("src/cr_mod.spc", CR_DOC);
    p.mkfile("src/reflect_mod.spc", REFLECT_SRC);
    p.mkfile("src/header_mod.spc", HEADER_SRC);
    let root = p.dir();

    let mut ses = String::new();
    push_init(&mut ses, root);
    push_open(&mut ses, root, "src/main.spc", NAV_MAIN);
    push_open(&mut ses, root, "src/nav_mod.spc", NAV_SRC);
    push_open(&mut ses, root, "src/align_mod.spc", ALIGN_SRC);
    push_open(&mut ses, root, "src/rename_mod.spc", RENAME_SRC);
    push_open(&mut ses, root, "src/iface_mod.spc", IFACE_SRC);
    push_open(&mut ses, root, "src/cr_mod.spc", CR_DOC);
    push_open(&mut ses, root, "src/reflect_mod.spc", REFLECT_SRC);
    push_open(&mut ses, root, "src/header_mod.spc", HEADER_SRC);

    // Navigation features on nav_mod.spc.
    let mut b = String::new();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/documentSymbol\",\"params\":{{\"textDocument\":{{\"uri\":\"file://{}/src/nav_mod.spc\"}}}}}}",
        root,
    );
    frame(&mut ses, &b);
    b.clear();
    b.push_str("{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"workspace/symbol\",\"params\":{\"query\":\"Poi\"}}");
    frame(&mut ses, &b);
    push_req_at(&mut ses, root, "src/nav_mod.spc", 4, "textDocument/signatureHelp", 11, 17);
    b.clear();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"id\":5,\"method\":\"textDocument/foldingRange\",\"params\":{{\"textDocument\":{{\"uri\":\"file://{}/src/nav_mod.spc\"}}}}}}",
        root,
    );
    frame(&mut ses, &b);
    b.clear();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"id\":6,\"method\":\"textDocument/selectionRange\",\"params\":{{\"textDocument\":{{\"uri\":\"file://{}/src/nav_mod.spc\"}},\"positions\":[{{\"line\":11,\"character\":17}}]}}}}",
        root,
    );
    frame(&mut ses, &b);
    push_req_at(&mut ses, root, "src/nav_mod.spc", 7, "textDocument/documentHighlight", 10, 8);
    // typeDefinition on `p` in `add(p.x, p.y)` (line 11, char 16) -> `struct Point` at line 0, char 7.
    push_req_at(&mut ses, root, "src/nav_mod.spc", 8, "textDocument/typeDefinition", 11, 16);
    b.clear();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"id\":9,\"method\":\"textDocument/inlayHint\",\"params\":{{\"textDocument\":{{\"uri\":\"file://{}/src/nav_mod.spc\"}},\"range\":{{\"start\":{{\"line\":0,\"character\":0}},\"end\":{{\"line\":13,\"character\":0}}}}}}}}",
        root,
    );
    frame(&mut ses, &b);
    b.clear();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"id\":10,\"method\":\"textDocument/semanticTokens/range\",\"params\":{{\"textDocument\":{{\"uri\":\"file://{}/src/nav_mod.spc\"}},\"range\":{{\"start\":{{\"line\":0,\"character\":0}},\"end\":{{\"line\":4,\"character\":0}}}}}}}}",
        root,
    );
    frame(&mut ses, &b);

    // Attribute expression names on align_mod.spc.
    push_req_at(&mut ses, root, "src/align_mod.spc", 11, "textDocument/completion", 2, 9);
    push_req_at(&mut ses, root, "src/align_mod.spc", 12, "textDocument/hover", 2, 9);
    push_req_at(&mut ses, root, "src/align_mod.spc", 13, "textDocument/definition", 2, 9);
    b.clear();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"id\":14,\"method\":\"textDocument/rename\",\"params\":{{\"textDocument\":{{\"uri\":\"file://{}/src/align_mod.spc\"}},\"position\":{{\"line\":2,\"character\":9}},\"newName\":\"BREADTH\"}}}}",
        root,
    );
    frame(&mut ses, &b);

    // Rename prepare + conflict + clean on rename_mod.spc.
    push_req_at(&mut ses, root, "src/rename_mod.spc", 15, "textDocument/prepareRename", 0, 4);
    b.clear();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"id\":16,\"method\":\"textDocument/rename\",\"params\":{{\"textDocument\":{{\"uri\":\"file://{}/src/rename_mod.spc\"}},\"position\":{{\"line\":0,\"character\":4}},\"newName\":\"bar\"}}}}",
        root,
    );
    frame(&mut ses, &b);
    b.clear();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"id\":17,\"method\":\"textDocument/rename\",\"params\":{{\"textDocument\":{{\"uri\":\"file://{}/src/rename_mod.spc\"}},\"position\":{{\"line\":0,\"character\":4}},\"newName\":\"baz\"}}}}",
        root,
    );
    frame(&mut ses, &b);

    // Interface rename + implementation navigation on iface_mod.spc.
    b.clear();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"id\":18,\"method\":\"textDocument/rename\",\"params\":{{\"textDocument\":{{\"uri\":\"file://{}/src/iface_mod.spc\"}},\"position\":{{\"line\":1,\"character\":8}},\"newName\":\"yo\"}}}}",
        root,
    );
    frame(&mut ses, &b);
    push_req_at(&mut ses, root, "src/iface_mod.spc", 19, "textDocument/implementation", 0, 11);

    // Hover doc with lone `\r` line ends on cr_mod.spc.
    push_req_at(&mut ses, root, "src/cr_mod.spc", 20, "textDocument/hover", 8, 12);

    // Reflection hovers on reflect_mod.spc.
    push_req_at(&mut ses, root, "src/reflect_mod.spc", 21, "textDocument/hover", 6, 23);
    push_req_at(&mut ses, root, "src/reflect_mod.spc", 22, "textDocument/hover", 7, 20);
    push_req_at(&mut ses, root, "src/reflect_mod.spc", 23, "textDocument/hover", 8, 30);
    push_req_at(&mut ses, root, "src/reflect_mod.spc", 24, "textDocument/hover", 9, 14);
    push_req_at(&mut ses, root, "src/reflect_mod.spc", 25, "textDocument/hover", 10, 20);
    push_req_at(&mut ses, root, "src/reflect_mod.spc", 26, "textDocument/hover", 24, 14);
    push_req_at(&mut ses, root, "src/reflect_mod.spc", 27, "textDocument/hover", 25, 19);
    push_req_at(&mut ses, root, "src/reflect_mod.spc", 28, "textDocument/hover", 33, 39);

    // Header type field hover + definition on header_mod.spc.
    push_req_at(&mut ses, root, "src/header_mod.spc", 29, "textDocument/hover", 10, 15);
    push_req_at(&mut ses, root, "src/header_mod.spc", 30, "textDocument/definition", 10, 15);

    push_shutdown_exit(&mut ses, 99);
    p.mkfile("session.bin", &ses);

    assert_eq(lsp_run(root), 0);
    let out = read_out(root);
    let o = out.as_str();

    // Document symbols vs workspace symbols isolated by response id.
    let r2 = response_of(o, "\"id\":2,");
    assert(!r2.contains("\"error\"") && r2.contains("\"name\":\"Point\"") && r2.contains("\"name\":\"add\""));
    let r3 = response_of(o, "\"id\":3,");
    assert(!r3.contains("\"error\"") && r3.contains("\"name\":\"Point\"") && !r3.contains("\"name\":\"add\""));
    let r4 = response_of(o, "\"id\":4,");
    assert(r4.contains("fn add(a: i32, b: i32) i32"));
    let r5 = response_of(o, "\"id\":5,");
    assert(r5.contains("\"startLine\""));
    let r6 = response_of(o, "\"id\":6,");
    assert(r6.contains("\"parent\""));
    // documentHighlight: declaration + both field-access uses of `p`.
    let r7 = response_of(o, "\"id\":7,");
    assert(!r7.contains("\"error\"") && r7.contains("\"line\":10,\"character\":8"), "highlight includes let p");
    assert(r7.contains("\"line\":11,\"character\":16"), "highlight includes first p use");
    assert(r7.contains("\"line\":11,\"character\":21"), "highlight includes second p use");
    // typeDefinition: resolves `p` to `struct Point` at line 0, char 7..12.
    let r8 = response_of(o, "\"id\":8,");
    assert(
        !r8.contains("\"error\"") && r8.contains(
            "\"range\":{\"start\":{\"line\":0,\"character\":7},\"end\":{\"line\":0,\"character\":12}}",
        ),
        "typeDefinition jumps to struct Point",
    );
    let r9 = response_of(o, "\"id\":9,");
    assert(!r9.contains(": Point"), "struct literal let suppresses redundant Point inlay hint");
    assert(r9.contains(": i32"), "function call let keeps i32 inlay hint");
    let r10 = response_of(o, "\"id\":10,");
    assert(r10.contains("\"data\":[") && !r10.contains("\"data\":[]"));

    // Attribute expression names.
    let r11 = response_of(o, "\"id\":11,");
    assert(r11.contains("{\"label\":\"WIDTH\""), "completion offers the constant");
    assert(!r11.contains("{\"label\":\"macos\""), "no platform names inside '@align'");
    let r12 = response_of(o, "\"id\":12,");
    assert(r12.contains("\"result\":{\"contents\"") && r12.contains("const WIDTH: u32 = 64;"), "hover shows WIDTH");
    let r13 = response_of(o, "\"id\":13,");
    assert(r13.contains("\"range\":{\"start\":{\"line\":0,\"character\":6}"), "definition at WIDTH");
    let r14 = response_of(o, "\"id\":14,");
    assert_eq(count(r14, "\"newText\":\"BREADTH\""), 2);
    assert(
        r14.contains(
            "{\"start\":{\"line\":2,\"character\":7},\"end\":{\"line\":2,\"character\":12}},\"newText\":\"BREADTH\"",
        ),
        "rename edits the attribute argument",
    );

    // Rename prepare, conflict, and clean rename.
    let r15 = response_of(o, "\"id\":15,");
    assert(r15.contains("\"placeholder\":\"foo\""));
    let r16 = response_of(o, "\"id\":16,");
    assert(r16.contains("already exists"));
    let r17 = response_of(o, "\"id\":17,");
    assert(count(r17, "\"newText\":\"baz\"") >= 2);

    // Interface rename + implementation navigation (non-empty, targeting `extend S as Greet`).
    let r18 = response_of(o, "\"id\":18,");
    assert(count(r18, "\"newText\":\"yo\"") >= 3);
    let r19 = response_of(o, "\"id\":19,");
    assert(!r19.contains("\"error\"") && !r19.contains("\"result\":[]"), "implementation result is non-empty");
    assert(
        r19.contains("src/iface_mod.spc") && r19.contains("\"line\":8,\"character\":7"),
        "implementation locates extend S as Greet",
    );

    // Lone `\r` hover doc.
    let r20 = response_of(o, "\"id\":20,");
    assert(r20.contains("Doubles\\nits input."), "the doc block, one line per comment line");

    // Reflection hovers.
    assert(response_of(o, "\"id\":21,").contains("A non-owning descriptor of `T`"), "hover 21");
    assert(response_of(o, "\"id\":22,").contains("Inherent and applicable generic conformance methods"), "hover 22");
    assert(response_of(o, "\"id\":23,").contains("The field binder of a struct"), "hover 23");
    assert(response_of(o, "\"id\":24,").contains("Whether the declaration carries the `@reflect` entry"), "hover 24");
    assert(response_of(o, "\"id\":25,").contains("The field's position"), "hover 25");
    assert(response_of(o, "\"id\":26,").contains("Whether the subject holds this variant"), "hover 26");
    assert(response_of(o, "\"id\":27,").contains("The variant's discriminant"), "hover 27");
    assert(response_of(o, "\"id\":28,").contains("Returns the first method named"), "hover 28");

    // Header type field hover + definition.
    let r29 = response_of(o, "\"id\":29,");
    assert(r29.contains("Seconds after the minute.") && r29.contains("i32"), "header field hover");
    let r30 = response_of(o, "\"id\":30,");
    assert(r30.contains("\"range\":{\"start\":{\"line\":3,\"character\":12}"), "header field definition");
}

// The attribute inventory is real: every listed spelling must classify in the parser.

@test
fn attribute_inventory_is_complete() {
    let mut names = Vector::<String>::new();
    par::known_attributes(&mut names);
    assert(names.len() >= 24);
    let want = "cold always_inline export import align test test_init test_free derive reflect platform arch fmt.skip emit_macro bench blocking no_const link";
    let mut it = want.split(" ");
    loop {
        let w = it.next();
        if w.is_none() {
            break;
        }
        let nm = w.unwrap();
        let mut found = false;
        for i in 0..names.len() {
            if names.at(i).as_str() == nm {
                found = true;
            }
        }
        assert(found, "attribute missing from the inventory");
    }
    assert_eq(tgt::axis_names(false).len(), 6);
    assert_eq(tgt::axis_names(true).len(), 3);
}

// Gap coverage: incremental sync, pull diagnostics, delta tokens, code actions, hierarchies, limits.

// initialize with a caller-chosen capabilities object and initializationOptions ("" = none).
fn push_init_caps(ses: &mut String, root: str, caps: str, opts: str) {
    let mut b = String::from_str(
        "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{\"rootUri\":\"file://",
    );
    b.push_str(root);
    b.push_str("\",\"capabilities\":");
    b.push_str(caps);
    if opts.len() != 0 {
        b.push_str(",\"initializationOptions\":");
        b.push_str(opts);
    }
    b.push_str("}}");
    frame(ses, &b);
}

// The single framed response BODY containing `marker`: from the marker's message start (the byte
// after the framing header's blank line) to the next `Content-Length:` header or end of output.
const fn response_of<'a>(out: str<'a>, marker: str) str<'a> {
    let hdr = "Content-Length:";
    let mut i: usize = 0;
    while i + marker.len() <= out.len() {
        if out.slice(i, i + marker.len()) == marker {
            let mut s = i;
            while s > 3 && out.slice(s - 4, s) != "\r\n\r\n" {
                s -= 1;
            }
            let mut e = i;
            while e + hdr.len() <= out.len() && out.slice(e, e + hdr.len()) != hdr {
                e += 1;
            }
            if e + hdr.len() > out.len() {
                e = out.len();
            }
            return out.slice(s, e);
        }
        i += 1;
    }
    return "";
}

// The value of the FIRST `"resultId":"..."` in `hay` after `from` ("" when absent).
const fn result_id_in<'a>(hay: str<'a>) str<'a> {
    let key = "\"resultId\":\"";
    let mut i: usize = 0;
    while i + key.len() <= hay.len() {
        if hay.slice(i, i + key.len()) == key {
            let s = i + key.len();
            let mut e = s;
            while e < hay.len() && hay[e] != b'"' {
                e += 1;
            }
            return hay.slice(s, e);
        }
        i += 1;
    }
    return "";
}

fn push_did_change_ranged(ses: &mut String, root: str, rel: str, version: i64, changes: str) {
    let mut b = String::new();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{{\"textDocument\":{{\"uri\":\"file://{}/{}\",\"version\":{}}},\"contentChanges\":{}}}}}",
        root,
        rel,
        version,
        changes,
    );
    frame(ses, &b);
}

fn push_formatting(ses: &mut String, root: str, rel: str, id: i64) {
    let mut b = String::new();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"id\":{},\"method\":\"textDocument/formatting\",\"params\":{{\"textDocument\":{{\"uri\":\"file://{}/{}\"}},\"options\":{{\"tabSize\":4,\"insertSpaces\":true}}}}}}",
        id,
        root,
        rel,
    );
    frame(ses, &b);
}

@test
fn lsp_incremental_sync() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    let src = "fn main() i32 {\n    let s = \"\xF0\x9D\x9B\xBC\"; let t = 1;\n    return t;\n}\n";
    p.mkfile("src/main.spc", src);
    let root = p.dir();

    let mut ses = String::new();
    push_init_caps(&mut ses, root, "{}", "");
    push_open(&mut ses, root, "src/main.spc", src);
    // Two in-order ranged edits; the second's coordinates assume the first is applied. The astral
    // scalar before `t = 1` occupies TWO UTF-16 units, so `1` sits at character 26.
    push_did_change_ranged(
        &mut ses,
        root,
        "src/main.spc",
        2,
        "[{\"range\":{\"start\":{\"line\":1,\"character\":26},\"end\":{\"line\":1,\"character\":27}},\"text\":\"9\"},{\"range\":{\"start\":{\"line\":2,\"character\":4},\"end\":{\"line\":2,\"character\":4}},\"text\":\"let u = t;\\n    \"}]",
    );
    // An invalid range: the whole notification must be dropped (buffer keeps the edits above).
    push_did_change_ranged(
        &mut ses,
        root,
        "src/main.spc",
        3,
        "[{\"range\":{\"start\":{\"line\":99,\"character\":0},\"end\":{\"line\":99,\"character\":1}},\"text\":\"BAD\"}]",
    );
    push_formatting(&mut ses, root, "src/main.spc", 7);
    push_shutdown_exit(&mut ses, 9);
    p.mkfile("session.bin", &ses);

    assert_eq(lsp_run(root), 0);
    let out = read_out(root);
    let o = out.as_str();
    let fmt_resp = response_of(o, "\"id\":7");
    // Edit past the astral char landed on the right byte.
    assert(fmt_resp.contains("t = 9"));
    // Second edit applied on the post-edit coordinates.
    assert(fmt_resp.contains("let u = t;"));
    // The invalid-range notification was dropped whole.
    assert(!o.contains("BAD"));
}

@test
fn lsp_incremental_matches_full_sync() {
    // The same logical edit through ranged changes and through one full-text change must leave
    // identical analysis results (the parity precondition for advertising sync kind 2). The edit
    // leaves the text non-canonical, so the formatting answer shows the edited buffer.
    let src = "fn main() i32 {\n    let t = 1;\n    return t;\n}\n";
    let edited = "fn main() i32 {\n    let t =  2;\n    return t;\n}\n";
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", src);
    let root = p.dir();
    let mut ses = String::new();
    push_init_caps(&mut ses, root, "{}", "");
    push_open(&mut ses, root, "src/main.spc", src);
    push_did_change_ranged(
        &mut ses,
        root,
        "src/main.spc",
        2,
        "[{\"range\":{\"start\":{\"line\":1,\"character\":12},\"end\":{\"line\":1,\"character\":13}},\"text\":\" 2\"}]",
    );
    push_formatting(&mut ses, root, "src/main.spc", 7);
    push_did_change_full(&mut ses, root, "src/main.spc", 3, src);
    push_did_change_full(&mut ses, root, "src/main.spc", 4, edited);
    push_formatting(&mut ses, root, "src/main.spc", 8);
    push_shutdown_exit(&mut ses, 9);
    p.mkfile("session.bin", &ses);
    assert_eq(lsp_run(root), 0);
    let out = read_out(root);
    let j7 = json::parse(response_of(&out, "\"id\":7,")).unwrap();
    let j8 = json::parse(response_of(&out, "\"id\":8,")).unwrap();
    let r7 = j7.at_key("result").dump();
    let r8 = j8.at_key("result").dump();
    assert(r7.as_str().contains("let t = 2;"), "the formatting edit holds the edited buffer");
    assert_eq(r7.as_str(), r8.as_str());
}

@test
fn lsp_pull_diagnostics() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    let src = "fn main() i32 {\n    return q;\n}\n";
    p.mkfile("src/main.spc", src);
    let root = p.dir();
    let caps = "{\"textDocument\":{\"diagnostic\":{}}}";

    let mut ses = String::new();
    push_init_caps(&mut ses, root, caps, "");
    push_open(&mut ses, root, "src/main.spc", src);
    let mut b = String::new();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"textDocument/diagnostic\",\"params\":{{\"textDocument\":{{\"uri\":\"file://{}/src/main.spc\"}}}}}}",
        root,
    );
    frame(&mut ses, &b);
    push_shutdown_exit(&mut ses, 9);
    p.mkfile("session.bin", &ses);
    assert_eq(lsp_run(root), 0);
    let out = read_out(root);
    let o = out.as_str();
    // Advertised because the client declared support.
    assert(o.contains("\"diagnosticProvider\""));
    let resp = response_of(o, "\"id\":3");
    assert(resp.contains("\"kind\":\"full\""));
    assert(resp.contains("cannot find"));
    let rid = result_id_in(resp);
    assert(rid.len() != 0);

    // A fresh server over identical content derives the SAME resultId (content-hashed), so passing
    // it back yields `unchanged` with no items.
    let mut ses2 = String::new();
    push_init_caps(&mut ses2, root, caps, "");
    push_open(&mut ses2, root, "src/main.spc", src);
    b.clear();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"textDocument/diagnostic\",\"params\":{{\"textDocument\":{{\"uri\":\"file://{}/src/main.spc\"}},\"previousResultId\":\"{}\"}}}}",
        root,
        rid,
    );
    frame(&mut ses2, &b);
    push_shutdown_exit(&mut ses2, 9);
    p.mkfile("session.bin", &ses2);
    assert_eq(lsp_run(root), 0);
    let out2 = read_out(root);
    let resp2 = response_of(&out2, "\"id\":3");
    assert(resp2.contains("\"kind\":\"unchanged\""));
    assert(!resp2.contains("\"items\""));
}

@test
fn lsp_delta_semantic_tokens() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    let src = "fn main() i32 {\n    return 0;\n}\n";
    p.mkfile("src/main.spc", src);
    let root = p.dir();
    let caps = "{\"textDocument\":{\"semanticTokens\":{\"requests\":{\"full\":{\"delta\":true}}}}}";
    let ins = "fn extra() i32 {\\n    return 1;\\n}\\n";

    // Full (resultId 1), append a fn, delta against resultId 1, then a fresh full (ground truth).
    let mut ses = String::new();
    push_init_caps(&mut ses, root, caps, "");
    push_open(&mut ses, root, "src/main.spc", src);
    let mut b = String::new();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"textDocument/semanticTokens/full\",\"params\":{{\"textDocument\":{{\"uri\":\"file://{}/src/main.spc\"}}}}}}",
        root,
    );
    frame(&mut ses, &b);
    let mut chg = String::from_str(
        "[{\"range\":{\"start\":{\"line\":3,\"character\":0},\"end\":{\"line\":3,\"character\":0}},\"text\":\"",
    );
    chg.push_str(ins);
    chg.push_str("\"}]");
    push_did_change_ranged(&mut ses, root, "src/main.spc", 2, &chg);
    b.clear();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"id\":4,\"method\":\"textDocument/semanticTokens/full/delta\",\"params\":{{\"textDocument\":{{\"uri\":\"file://{}/src/main.spc\"}},\"previousResultId\":\"1\"}}}}",
        root,
    );
    frame(&mut ses, &b);
    b.clear();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"id\":5,\"method\":\"textDocument/semanticTokens/full\",\"params\":{{\"textDocument\":{{\"uri\":\"file://{}/src/main.spc\"}}}}}}",
        root,
    );
    frame(&mut ses, &b);
    push_shutdown_exit(&mut ses, 9);
    p.mkfile("session.bin", &ses);
    assert_eq(lsp_run(root), 0);
    let out_a = read_out(root);

    // Reconstruct: base data (id 3) + splice edits (id 4) == post-edit full data (id 5).
    let base = json::parse(response_of(&out_a, "\"id\":3,")).unwrap();
    let delta = json::parse(response_of(&out_a, "\"id\":4,")).unwrap();
    let full2 = json::parse(response_of(&out_a, "\"id\":5,")).unwrap();
    let bd = base.at_key("result").at_key("data");
    let fd = full2.at_key("result").at_key("data");
    let edits = delta.at_key("result").at_key("edits");
    assert(edits.is_array() && edits.size() == 1);
    let ed = edits.at(0);
    let start = ed.value_i64("start", -1);
    let delc = ed.value_i64("deleteCount", -1);
    assert(start >= 0 && delc >= 0);
    let mut rec = Vector::<i64>::new();
    for i in 0..start {
        rec.push(bd.at(i as usize).get_i64());
    }
    let nd = ed.at_key("data");
    for i in 0..nd.size() {
        rec.push(nd.at(i).get_i64());
    }
    let mut i = start as usize + delc as usize;
    while i < bd.size() {
        rec.push(bd.at(i).get_i64());
        i += 1;
    }
    assert_eq(rec.len(), fd.size());
    for i in 0..rec.len() {
        assert_eq(*rec.at(i), fd.at(i).get_i64());
    }
}

@test
fn lsp_code_actions_eager_and_fixall() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    let src = "fn main() i32 {\n    let unused_one = 1;\n    let unused_two = 2;\n    return 0;\n}\n";
    p.mkfile("src/main.spc", src);
    let root = p.dir();
    let caps = "{\"textDocument\":{\"codeAction\":{\"codeActionLiteralSupport\":{\"codeActionKind\":{\"valueSet\":[]}}}}}";

    let mut ses = String::new();
    push_init_caps(&mut ses, root, caps, "");
    push_open(&mut ses, root, "src/main.spc", src);
    let mut b = String::new();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"textDocument/codeAction\",\"params\":{{\"textDocument\":{{\"uri\":\"file://{}/src/main.spc\"}},\"range\":{{\"start\":{{\"line\":0,\"character\":0}},\"end\":{{\"line\":5,\"character\":0}}}},\"context\":{{\"diagnostics\":[]}}}}}}",
        root,
    );
    frame(&mut ses, &b);
    // context.only = source.fixAll: quickfixes filtered out.
    b.clear();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"id\":4,\"method\":\"textDocument/codeAction\",\"params\":{{\"textDocument\":{{\"uri\":\"file://{}/src/main.spc\"}},\"range\":{{\"start\":{{\"line\":0,\"character\":0}},\"end\":{{\"line\":5,\"character\":0}}}},\"context\":{{\"diagnostics\":[],\"only\":[\"source.fixAll\"]}}}}}}",
        root,
    );
    frame(&mut ses, &b);
    push_shutdown_exit(&mut ses, 9);
    p.mkfile("session.bin", &ses);
    assert_eq(lsp_run(root), 0);
    let out = read_out(root);
    let o = out.as_str();
    let r3 = response_of(o, "\"id\":3,");
    // Two unused locals: each gets an eager quickfix (no client resolveSupport), plus one fix-all.
    assert(count(r3, "\"kind\":\"quickfix\"") >= 2);
    assert(r3.contains("\"title\":\"Prefix with '_'\",\"kind\":\"quickfix\""));
    assert(r3.contains("\"message\":\"unused variable 'unused_one'\""));
    assert(
        r3.contains(
            "{\"range\":{\"start\":{\"line\":1,\"character\":8},\"end\":{\"line\":1,\"character\":8}},\"newText\":\"_\"}",
        ),
    );
    assert(r3.contains("\"kind\":\"source.fixAll\""));
    assert(r3.contains("\"edit\""));
    let r4 = response_of(o, "\"id\":4,");
    assert(!r4.contains("\"kind\":\"quickfix\""));
    assert(r4.contains("\"kind\":\"source.fixAll\""));
}

@test
fn lsp_code_action_resolve_and_stale() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    let src = "fn main() i32 {\n    let unused = 1;\n    return 0;\n}\n";
    p.mkfile("src/main.spc", src);
    let root = p.dir();
    let caps = "{\"textDocument\":{\"codeAction\":{\"codeActionLiteralSupport\":{\"codeActionKind\":{\"valueSet\":[]}},\"resolveSupport\":{\"properties\":[\"edit\"]}}}}";

    let mut ses = String::new();
    push_init_caps(&mut ses, root, caps, "");
    // Revision 1.
    push_open(&mut ses, root, "src/main.spc", src);
    let mut b = String::new();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"textDocument/codeAction\",\"params\":{{\"textDocument\":{{\"uri\":\"file://{}/src/main.spc\"}},\"range\":{{\"start\":{{\"line\":0,\"character\":0}},\"end\":{{\"line\":4,\"character\":0}}}},\"context\":{{\"diagnostics\":[]}}}}}}",
        root,
    );
    frame(&mut ses, &b);
    // Resolve the fix-all lazily (data constructed as the server does: uri + revision + fixall).
    b.clear();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"id\":4,\"method\":\"codeAction/resolve\",\"params\":{{\"title\":\"Fix all\",\"kind\":\"source.fixAll\",\"data\":{{\"uri\":\"file://{}/src/main.spc\",\"rev\":1,\"fixall\":true}}}}}}",
        root,
    );
    frame(&mut ses, &b);
    // A stale revision: rejected.
    b.clear();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"id\":5,\"method\":\"codeAction/resolve\",\"params\":{{\"title\":\"Fix all\",\"kind\":\"source.fixAll\",\"data\":{{\"uri\":\"file://{}/src/main.spc\",\"rev\":0,\"fixall\":true}}}}}}",
        root,
    );
    frame(&mut ses, &b);
    push_shutdown_exit(&mut ses, 9);
    p.mkfile("session.bin", &ses);
    assert_eq(lsp_run(root), 0);
    let out = read_out(root);
    let o = out.as_str();
    let r3 = response_of(o, "\"id\":3");
    // Lazy: data attached ...
    assert(r3.contains("\"data\""));
    // ... and no eager edit.
    assert(!r3.contains("\"edit\""));
    let r4 = response_of(o, "\"id\":4");
    // Resolve built it.
    assert(r4.contains("\"edit\""));
    let r5 = response_of(o, "\"id\":5");
    // Stale revision rejected.
    assert(r5.contains("-32803"));
}

@test
fn lsp_semantic_code_actions() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/util.spc", "pub fn helper() i32 {\n    return 1;\n}\n");
    // main: a conformance with a missing method (a TYPECHECK error; names all resolve).
    let src = "interface I {\n    fn m(self: &Self) i32;\n}\n\nstruct S {\n    pub x: i32,\n}\n\nextend S as I {\n}\n\nfn main() i32 {\n    return 0;\n}\n";
    p.mkfile("src/main.spc", src);
    // other: an unresolved call whose target lives in an unimported workspace module.
    let other = "pub fn go() i32 {\n    return helper();\n}\n";
    p.mkfile("src/other.spc", other);
    let root = p.dir();
    let caps = "{\"textDocument\":{\"codeAction\":{\"codeActionLiteralSupport\":{\"codeActionKind\":{\"valueSet\":[]}}}}}";

    let mut ses = String::new();
    push_init_caps(&mut ses, root, caps, "");
    push_open(&mut ses, root, "src/main.spc", src);
    push_open(&mut ses, root, "src/other.spc", other);
    let mut b = String::new();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"textDocument/codeAction\",\"params\":{{\"textDocument\":{{\"uri\":\"file://{}/src/main.spc\"}},\"range\":{{\"start\":{{\"line\":0,\"character\":0}},\"end\":{{\"line\":99,\"character\":0}}}},\"context\":{{\"diagnostics\":[]}}}}}}",
        root,
    );
    frame(&mut ses, &b);
    b.clear();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"id\":4,\"method\":\"textDocument/codeAction\",\"params\":{{\"textDocument\":{{\"uri\":\"file://{}/src/other.spc\"}},\"range\":{{\"start\":{{\"line\":0,\"character\":0}},\"end\":{{\"line\":99,\"character\":0}}}},\"context\":{{\"diagnostics\":[]}}}}}}",
        root,
    );
    frame(&mut ses, &b);
    push_shutdown_exit(&mut ses, 9);
    p.mkfile("session.bin", &ses);
    assert_eq(lsp_run(root), 0);
    let out = read_out(root);
    let o = out.as_str();
    let r3 = response_of(o, "\"id\":3");
    // Missing interface method stub.
    assert(r3.contains("Implement 'm'"));
    assert(r3.contains("fn m(self: &Self) i32 {"));
    assert(r3.contains("panic("));
    let r4 = response_of(o, "\"id\":4");
    // Missing import offered from the workspace modules.
    assert(r4.contains("Import util"));
    assert(r4.contains("import util;\\n"));
}

@test
fn lsp_call_and_type_hierarchy() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    let src = "interface I {\n    fn m(self: &Self) i32;\n}\n\nstruct S {\n    pub x: i32,\n}\n\nextend S as I {\n    fn m(self: &Self) i32 {\n        return self.x;\n    }\n}\n\nfn leaf() i32 {\n    return 1;\n}\n\nfn caller() i32 {\n    return leaf() + leaf();\n}\n\nfn main() i32 {\n    return caller();\n}\n";
    p.mkfile("src/main.spc", src);
    let root = p.dir();

    // Byte offsets of the declaration names (the hierarchy item's `data.off`).
    let sfind = String::from_str(src);
    let leaf_off = sfind.find("leaf");
    let caller_off = sfind.find("caller");
    let s_off = sfind.find("struct S") + 7;
    let i_off = sfind.find("interface I") + 10;

    let mut ses = String::new();
    push_init_caps(&mut ses, root, "{}", "");
    push_open(&mut ses, root, "src/main.spc", src);
    // Prepare on `leaf`'s declaration (line 14, character 3 -> inside the name).
    push_req_at(&mut ses, root, "src/main.spc", 3, "textDocument/prepareCallHierarchy", 14, 4);
    let mut b = String::new();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"id\":4,\"method\":\"callHierarchy/incomingCalls\",\"params\":{{\"item\":{{\"data\":{{\"uri\":\"file://{}/src/main.spc\",\"off\":{}}}}}}}}}",
        root,
        leaf_off,
    );
    frame(&mut ses, &b);
    b.clear();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"id\":5,\"method\":\"callHierarchy/outgoingCalls\",\"params\":{{\"item\":{{\"data\":{{\"uri\":\"file://{}/src/main.spc\",\"off\":{}}}}}}}}}",
        root,
        caller_off,
    );
    frame(&mut ses, &b);
    // Type hierarchy: prepare on S, supertypes of S, subtypes of I.
    push_req_at(&mut ses, root, "src/main.spc", 6, "textDocument/prepareTypeHierarchy", 4, 7);
    b.clear();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"id\":7,\"method\":\"typeHierarchy/supertypes\",\"params\":{{\"item\":{{\"data\":{{\"uri\":\"file://{}/src/main.spc\",\"off\":{}}}}}}}}}",
        root,
        s_off,
    );
    frame(&mut ses, &b);
    b.clear();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"id\":8,\"method\":\"typeHierarchy/subtypes\",\"params\":{{\"item\":{{\"data\":{{\"uri\":\"file://{}/src/main.spc\",\"off\":{}}}}}}}}}",
        root,
        i_off,
    );
    frame(&mut ses, &b);
    push_shutdown_exit(&mut ses, 9);
    p.mkfile("session.bin", &ses);
    assert_eq(lsp_run(root), 0);
    let out = read_out(root);
    let o = out.as_str();
    let r3 = response_of(o, "\"id\":3");
    assert(r3.contains("\"name\":\"leaf\""));
    let r4 = response_of(o, "\"id\":4");
    assert(r4.contains("\"from\"") && r4.contains("\"name\":\"caller\""));
    // Both leaf() calls group under ONE caller entry.
    assert(count(r4, "\"fromRanges\"") == 1);
    let r5 = response_of(o, "\"id\":5");
    assert(r5.contains("\"to\"") && r5.contains("\"name\":\"leaf\""));
    let r6 = response_of(o, "\"id\":6");
    assert(r6.contains("\"name\":\"S\""));
    let r7 = response_of(o, "\"id\":7");
    // S's supertypes: the conformed interface.
    assert(r7.contains("\"name\":\"I\""));
    let r8 = response_of(o, "\"id\":8");
    // I's subtypes: the conformer.
    assert(r8.contains("\"name\":\"S\""));
}

// A full-document change notification.
fn push_change(ses: &mut String, root: str, rel: str, version: i64, src: str) {
    let mut b = String::from_str(
        "{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{\"textDocument\":{\"uri\":\"file://",
    );
    b.push_str(root);
    b.push_byte(b'/');
    b.push_str(rel);
    b.format_into("\",\"version\":{}}},\"contentChanges\":[{{\"text\":", version);
    json::dump_escaped(src, &mut b);
    b.push_str("}]}}");
    frame(ses, &b);
}

const BURST_ERR1: str = "fn main() i32 {\n    let x: i32 = \"one\";\n    return x;\n}\n";
const BURST_ERR2: str = "fn main() i32 {\n    let x: i32 = true;\n    return x;\n}\n";

// Rapid edits: didChange notifications already waiting fold into one analysis round, so the
// superseded buffer's diagnostics never publish; every publication carries the document version
// it analyzed; a message of another kind read ahead keeps its place (the cancel lands before the
// hover it names).
@test
fn lsp_edit_burst_folds_and_tags_versions() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", MAIN_OK);
    let root = p.dir();
    let mut ses = String::new();
    push_init_caps(&mut ses, root, "{}", "{}");
    push_open(&mut ses, root, "src/main.spc", BURST_ERR1);
    push_change(&mut ses, root, "src/main.spc", 2, BURST_ERR2);
    push_change(&mut ses, root, "src/main.spc", 3, MAIN_OK);
    let b = String::from_str("{\"jsonrpc\":\"2.0\",\"method\":\"$/cancelRequest\",\"params\":{\"id\":5}}");
    frame(&mut ses, &b);
    push_req_at(&mut ses, root, "src/main.spc", 5, "textDocument/hover", 0, 4);
    push_req_at(&mut ses, root, "src/main.spc", 6, "textDocument/hover", 0, 4);
    push_shutdown_exit(&mut ses, 9);
    p.mkfile("session.bin", &ses);
    assert_eq(lsp_run(root), 0);
    let out = read_out(root);
    let o = out.as_str();
    // The opened revision's error publishes with its version; the folded revision's never does;
    // the final clean revision clears with its version.
    assert(o.contains("expected 'i32', found 'str'"));
    assert_eq(count(o, "expected 'i32', found 'bool'"), 0);
    assert(o.contains("\"version\":1,\"diagnostics\":[{"));
    assert(o.contains("\"version\":3,\"diagnostics\":[]"));
    assert_eq(count(o, "\"version\":2"), 0);
    let r5 = response_of(o, "\"id\":5");
    assert(r5.contains("-32800"));
    let r6 = response_of(o, "\"id\":6");
    assert(r6.contains("main"));
}

const REF_UTIL: str = "pub struct Point {\n    pub x: i32,\n}\n\nextend Point {\n    pub fn norm(self: &Point) i32 {\n        return self.x;\n    }\n}\n";
const REF_MAIN: str = "import util;\n\nfn main() i32 {\n    let p = util::Point { x: 3 };\n    return p.norm() - 3;\n}\n";

// A reference scan with no document open: the referencing module's bodies are released, and
// the reference record names it, so the call site inside its body is found.
@test
fn lsp_references_reach_released_bodies() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/util.spc", REF_UTIL);
    p.mkfile("src/main.spc", REF_MAIN);
    let root = p.dir();
    let mut ses = String::new();
    push_init_caps(&mut ses, root, "{}", "{}");
    let mut b = String::from_str("{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}");
    frame(&mut ses, &b);
    b.clear();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"textDocument/references\",\"params\":{{\"textDocument\":{{\"uri\":\"file://{}/src/util.spc\"}},\"position\":{{\"line\":5,\"character\":12}},\"context\":{{\"includeDeclaration\":false}}}}}}",
        root,
    );
    frame(&mut ses, &b);
    push_shutdown_exit(&mut ses, 9);
    p.mkfile("session.bin", &ses);
    assert_eq(lsp_run(root), 0);
    let out = read_out(root);
    let r3 = response_of(&out, "\"id\":3");
    assert(r3.contains("src/main.spc"));
    assert(r3.contains("\"line\":4"));
}

@test
fn lsp_limits_and_eviction() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    let src = "fn foo() i32 {\n    return 1;\n}\n\nfn main() i32 {\n    return foo() + foo() + foo();\n}\n";
    p.mkfile("src/main.spc", src);
    let root = p.dir();

    // MaxResults=1 bounds the reference batch; budgetMb=1 forces eviction of unpinned packages
    // after every round: later requests must still answer (the root rebuilds on demand).
    let mut ses = String::new();
    push_init_caps(&mut ses, root, "{}", "{\"maxResults\":1,\"budgetMb\":1}");
    push_open(&mut ses, root, "src/main.spc", src);
    let mut b = String::new();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"textDocument/references\",\"params\":{{\"textDocument\":{{\"uri\":\"file://{}/src/main.spc\"}},\"position\":{{\"line\":0,\"character\":4}},\"context\":{{\"includeDeclaration\":false}}}}}}",
        root,
    );
    frame(&mut ses, &b);
    push_req_at(&mut ses, root, "src/main.spc", 4, "textDocument/hover", 0, 4);
    push_shutdown_exit(&mut ses, 9);
    p.mkfile("session.bin", &ses);
    assert_eq(lsp_run(root), 0);
    let out = read_out(root);
    let o = out.as_str();
    let r3 = response_of(o, "\"id\":3");
    // Three call sites, capped to maxResults=1.
    assert_eq(count(r3, "\"uri\""), 1);
    let r4 = response_of(o, "\"id\":4");
    // The budget-evicted package rebuilt and answered.
    assert(r4.contains("foo"));
}

const STRAY_ERR: str = "fn main() i32 {\n    return missing_name;\n}\n";

fn push_initialized(ses: &mut String) {
    let b = String::from_str("{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}");
    frame(ses, &b);
}

// A document notification without its textDocument is dropped: the server keeps answering.
@test
fn lsp_malformed_notifications_are_dropped() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", MAIN_OK);
    let root = p.dir();
    let mut ses = String::new();
    push_init(&mut ses, root);
    let mut b = String::new();
    b.push_str("{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{}}");
    frame(&mut ses, &b);
    b.clear();
    b.push_str("{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{\"contentChanges\":[]}}");
    frame(&mut ses, &b);
    b.clear();
    b.push_str("{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didClose\",\"params\":{}}");
    frame(&mut ses, &b);
    push_open(&mut ses, root, "src/main.spc", MAIN_OK);
    push_req_at(&mut ses, root, "src/main.spc", 3, "textDocument/hover", 0, 4);
    push_shutdown_exit(&mut ses, 9);
    p.mkfile("session.bin", &ses);
    assert_eq(lsp_run(root), 0);
    let out = read_out(root);
    let r3 = response_of(&out, "\"id\":3,");
    assert(
        !r3.contains("\"error\"") && r3.contains("fn main() i32"),
        "hover answers normally after malformed notifications",
    );
}

// The symbol cap applies to workspace hits: the prelude's symbols, which load first, do not use it up.
@test
fn lsp_workspace_symbols_cap_after_filter() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", MAIN_OK);
    // Swept into the workspace batch, whose package loads the prelude (full of `len` methods) first.
    p.mkfile("extra/probe.spc", "pub fn my_len_probe() i32 {\n    return 0;\n}\n");
    let root = p.dir();
    let mut ses = String::new();
    push_init_caps(&mut ses, root, "{}", "{\"maxResults\":1}");
    push_initialized(&mut ses);
    let mut b = String::new();
    b.push_str("{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"workspace/symbol\",\"params\":{\"query\":\"len\"}}");
    frame(&mut ses, &b);
    push_shutdown_exit(&mut ses, 9);
    p.mkfile("session.bin", &ses);
    assert_eq(lsp_run(root), 0);
    let out = read_out(root);
    let r3 = response_of(&out, "\"id\":3");
    assert_eq(count(r3, "\"name\""), 1);
    assert(r3.contains("\"name\":\"my_len_probe\""));
}

// A closed document's semantic-token state goes with it: a delta against its old result id after a
// reopen answers with full data.
@test
fn lsp_token_state_dropped_on_close() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", MAIN_OK);
    let root = p.dir();
    let caps = "{\"textDocument\":{\"semanticTokens\":{\"requests\":{\"full\":{\"delta\":true}}}}}";
    let mut ses = String::new();
    push_init_caps(&mut ses, root, caps, "");
    push_open(&mut ses, root, "src/main.spc", MAIN_OK);
    let mut b = String::new();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"textDocument/semanticTokens/full\",\"params\":{{\"textDocument\":{{\"uri\":\"file://{}/src/main.spc\"}}}}}}",
        root,
    );
    frame(&mut ses, &b);
    b.clear();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didClose\",\"params\":{{\"textDocument\":{{\"uri\":\"file://{}/src/main.spc\"}}}}}}",
        root,
    );
    frame(&mut ses, &b);
    push_open(&mut ses, root, "src/main.spc", MAIN_OK);
    b.clear();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"id\":4,\"method\":\"textDocument/semanticTokens/full/delta\",\"params\":{{\"textDocument\":{{\"uri\":\"file://{}/src/main.spc\"}},\"previousResultId\":\"1\"}}}}",
        root,
    );
    frame(&mut ses, &b);
    push_shutdown_exit(&mut ses, 9);
    p.mkfile("session.bin", &ses);
    assert_eq(lsp_run(root), 0);
    let out = read_out(root);
    let r4 = response_of(&out, "\"id\":4");
    assert(r4.contains("\"data\""));
    assert(!r4.contains("\"edits\""));
}

// The budget-evicted workspace batch keeps publishing its diagnostics: a later round must not clear
// the closed file's list.
@test
fn lsp_evicted_batch_keeps_diagnostics() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", MAIN_OK);
    p.mkfile("extra/stray.spc", STRAY_ERR);
    let root = p.dir();
    let mut ses = String::new();
    push_init_caps(&mut ses, root, "{}", "{\"budgetMb\":1}");
    push_initialized(&mut ses);
    push_open(&mut ses, root, "src/main.spc", MAIN_OK);
    push_shutdown_exit(&mut ses, 9);
    p.mkfile("session.bin", &ses);
    assert_eq(lsp_run(root), 0);
    let out = read_out(root);
    let o = out.as_str();
    // Both rounds publish the stray file's error; neither clears it.
    assert_eq(count(o, "extra/stray.spc\",\"diagnostics\":[{"), 2);
    assert(!o.contains("extra/stray.spc\",\"diagnostics\":[]"));
}

@platform(!windows)
extern "C" "unistd.h" {
    fn symlink(target: *const char, link: *const char) i32;
}

// The workspace sweep never follows a directory link: a link back up the tree must not recurse.
@platform(!windows)
@test
fn lsp_sweep_skips_directory_links() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", MAIN_OK);
    p.mkfile("extra/stray.spc", STRAY_ERR);
    let root = p.dir();
    let mut target = root.to_string();
    target.push_str("/extra");
    // Two links back up: following them would branch at every level.
    let mut link = root.to_string();
    link.push_str("/extra/loop");
    assert_eq(unsafe symlink(target.cstr(), link.cstr()), 0);
    let mut link2 = root.to_string();
    link2.push_str("/extra/loop2");
    assert_eq(unsafe symlink(target.cstr(), link2.cstr()), 0);
    let mut ses = String::new();
    push_init(&mut ses, root);
    push_initialized(&mut ses);
    push_shutdown_exit(&mut ses, 9);
    p.mkfile("session.bin", &ses);
    assert_eq(lsp_run(root), 0);
    let out = read_out(root);
    let o = out.as_str();
    assert(o.contains("extra/stray.spc\",\"diagnostics\":[{"));
    assert(!o.contains("/loop"));
}

// The LSP loads and filters with `--target`, not the host: the build constants say the target, the
// branch for the host is removed, and the host-only item that branch calls is gated out without an
// unresolved name.
@test
fn lsp_build_constants_follow_the_target() {
    if cli::on_wasm() {
        return;
    }
    let host = unsafe shim::sc_host_platform();
    let hv = if host == 0 {
        "Windows"
    } else if host == 1 {
        "MacOS"
    } else {
        "Linux"
    };
    let ha = if host == 0 {
        "windows"
    } else if host == 1 {
        "macos"
    } else {
        "linux"
    };
    let tv = if host == 2 {
        "Windows"
    } else {
        "Linux"
    };
    let ta = if host == 2 {
        "windows"
    } else {
        "linux"
    };
    let mut doc = String::from_str("@platform(");
    doc.push_str(ha);
    doc.push_str(
        ")\nfn host_only() i32 {\n    return 1;\n}\n\nfn main() i32 {\n    let _p = PLATFORM;\n    if PLATFORM == Platform::",
    );
    doc.push_str(hv);
    doc.push_str(" {\n        return host_only();\n    }\n    return 0;\n}\n");
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", &doc);
    let root = p.dir();
    let mut ses = String::new();
    push_init_caps(&mut ses, root, "{}", "{}");
    push_open(&mut ses, root, "src/main.spc", &doc);
    push_req_at(&mut ses, root, "src/main.spc", 5, "textDocument/hover", 6, 14);
    push_shutdown_exit(&mut ses, 9);
    p.mkfile("session.bin", &ses);
    let mut args = String::from_str(" --target=");
    args.push_str(ta);
    assert_eq(lsp_run_args(root, &args), 0);
    let out = read_out(root);
    let o = out.as_str();
    assert(!o.contains("host_only"), "the removed branch names no gated-out item");
    let mut want = String::from_str("= Platform::");
    want.push_str(tv);
    assert(response_of(o, "\"id\":5").contains(&want));
}

const BC_DOC: str = "fn main() i32 {\n    if PROFILE == \"debug\" {\n        return 0;\n    }\n    if TEST {\n        return missing;\n    }\n    return 1;\n}\n";
const BC_EDIT: str = "fn main() i32 {\n    if PROFILE == \"debug\" {\n        return 0;\n    }\n    if ENDIAN == Endian::Large {\n        return missing;\n    }\n    return 1;\n}\n";

// Hover on a build constant shows its value; it has no definition site to go to; the branch the
// platform filter removed is not analyzed; an edit re-decides the module's conditions.
@test
fn lsp_build_constants() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", BC_DOC);
    let root = p.dir();
    let mut ses = String::new();
    push_init_caps(&mut ses, root, "{}", "{}");
    push_open(&mut ses, root, "src/main.spc", BC_DOC);
    push_req_at(&mut ses, root, "src/main.spc", 5, "textDocument/hover", 1, 8);
    push_req_at(&mut ses, root, "src/main.spc", 6, "textDocument/definition", 1, 8);
    push_change(&mut ses, root, "src/main.spc", 2, BC_EDIT);
    push_shutdown_exit(&mut ses, 9);
    p.mkfile("session.bin", &ses);
    assert_eq(lsp_run(root), 0);
    let out = read_out(root);
    let o = out.as_str();
    // The removed branch's unknown name is never reported.
    assert(!o.contains("missing"));
    let r5 = response_of(o, "\"id\":5");
    assert(r5.contains("PROFILE: str<'static> = \\\"debug\\\""));
    assert(r5.contains("The build profile"));
    let r6 = response_of(o, "\"id\":6");
    assert(r6.contains("\"result\":null"));
    assert(o.contains("unknown Endian variant 'Large'"));
}

// Interface and type headers in the editor: hovering an interface in a conformance shows the
// interface instance with its defaulted arguments; a type argument list being typed shows the
// declaration's generic parameters, and completion inside a header offers the parameters in scope,
// also while the header does not parse yet.
const GENERIC_SRC: str = "interface Lane {}\nstruct V<T, const N: usize> { pub x: [T; N] }\nextend<T: Lane, const N: usize> V<T, N> as Mul {\n    type Output = V<T, N>;\n    fn mul(self: &Self, o: &V<T, N>) V<T, N> { return *o; }\n}\nfn main() i32 {\n    let q: V<i64, 2> = V::<i64, 2> { x: [1, 2] };\n    return q.x[0] as i32 - 1;\n}\n";
const GENERIC_BROKEN: str = "interface Lane {}\nstruct V<T, const N: usize> { pub x: [T; N] }\nextend<T: Lane, const N: usize> V<T, N> as Mul< {\n    type Output = V<T, N>;\n    fn mul(self: &Self, o: &V<T, N>) V<T, N> { return *o; }\n}\nfn main() i32 {\n    let q: V<i64, 2> = V::<i64, 2> { x: [1, 2] };\n    return q.x[0] as i32 - 1;\n}\n";

@test
fn lsp_generic_headers() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", GENERIC_SRC);
    let root = p.dir();
    let mut ses = String::new();
    push_init(&mut ses, root);
    push_open(&mut ses, root, "src/main.spc", GENERIC_SRC);
    push_req_at(&mut ses, root, "src/main.spc", 2, "textDocument/hover", 2, 44);
    push_req_at(&mut ses, root, "src/main.spc", 3, "textDocument/signatureHelp", 7, 18);
    push_did_change_full(&mut ses, root, "src/main.spc", 2, GENERIC_BROKEN);
    push_req_at(&mut ses, root, "src/main.spc", 4, "textDocument/signatureHelp", 2, 47);
    push_req_at(&mut ses, root, "src/main.spc", 5, "textDocument/completion", 2, 47);
    push_shutdown_exit(&mut ses, 9);
    p.mkfile("session.bin", &ses);
    assert_eq(lsp_run(root), 0);
    let out = read_out(root);
    let o = out.as_str();
    let h = response_of(o, "\"id\":2,");
    assert(h.contains("Mul<V<T, N>>") && !h.contains("Box<") && h.contains("interface Mul<Rhs = Self>"), "hover");
    let s = response_of(o, "\"id\":3,");
    assert(s.contains("struct V<T, const N: usize>") && s.contains("\"activeParameter\":1"), "type arguments");
    let qh = response_of(o, "\"id\":4,");
    assert(qh.contains("\"label\":\"Rhs = Self\""), "the interface's parameter");
    let qc = response_of(o, "\"id\":5,");
    assert(
        qc.contains("{\"label\":\"T\",\"kind\":25") && qc.contains("{\"label\":\"N\",\"kind\":25"),
        "the extend's parameters",
    );
}

// The borrow check: a round of its own after the analysis round, published again when it
// changes the records; a didChange that arrives meanwhile abandons it.

const BORROW_BAD: str = "fn main() i32 {\n    let mut w = 1;\n    let r = &w;\n    w += 1;\n    return *r;\n}\n";
const BORROW_MSG: str = "cannot assign to this value while it is borrowed";

fn push_did_change_full(ses: &mut String, root: str, rel: str, version: i64, text: str) {
    let mut b = String::new();
    b.format_into(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{{\"textDocument\":{{\"uri\":\"file://{}/{}\",\"version\":{}}},\"contentChanges\":[{{\"text\":",
        root,
        rel,
        version,
    );
    json::dump_escaped(text, &mut b);
    b.push_str("}]}}");
    frame(ses, &b);
}

@test
fn lsp_borrow_check_publishes_after_analysis() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", BORROW_BAD);
    let root = p.dir();
    let mut ses = String::new();
    push_init(&mut ses, root);
    push_open(&mut ses, root, "src/main.spc", BORROW_BAD);
    push_shutdown_exit(&mut ses, 9);
    p.mkfile("session.bin", &ses);
    assert_eq(lsp_run(root), 0);
    let out = read_out(root);
    let o = out.as_str();
    assert_eq(count(o, BORROW_MSG), 1 as usize);
    let pubd = response_of(o, BORROW_MSG);
    assert(pubd.contains("textDocument/publishDiagnostics"), "the record is published");
    assert(pubd.contains("\"version\":1"), "published for the analyzed version");
}

@test
fn lsp_edit_cancels_borrow_check() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", BORROW_BAD);
    let root = p.dir();
    // Version 2 moves the same error down one line: a record published for version 1 would sit on
    // line 3, version 2's sits on line 4.
    let mut v2 = String::from_str("// moved\n");
    v2.push_str(BORROW_BAD);
    let mut ses = String::new();
    push_init(&mut ses, root);
    push_open(&mut ses, root, "src/main.spc", BORROW_BAD);
    push_did_change_full(&mut ses, root, "src/main.spc", 2, &v2);
    push_shutdown_exit(&mut ses, 9);
    p.mkfile("session.bin", &ses);
    assert_eq(lsp_run(root), 0);
    let out = read_out(root);
    let o = out.as_str();
    assert_eq(count(o, BORROW_MSG), 1 as usize);
    let pubd = response_of(o, BORROW_MSG);
    assert(pubd.contains("\"version\":2"), "only the current version's record publishes");
    assert(pubd.contains("\"start\":{\"line\":4"), "at the current version's line");
}

// A request that arrives during the borrow round is answered before the round finishes: the round
// stops after the check in progress, the request is served, and the next round runs the rest and
// publishes every module's records.
@test
fn lsp_request_served_during_borrow_round() {
    let util = "pub fn bad() i32 {\n    let mut w = 1;\n    let r = &w;\n    w += 1;\n    return *r;\n}\n";
    let main = "import util;\n\nfn main() i32 {\n    let mut w = 1;\n    let r = &w;\n    w += 1;\n    return *r + util::bad();\n}\n";
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", main);
    p.mkfile("src/util.spc", util);
    let root = p.dir();
    let mut ses = String::new();
    push_init(&mut ses, root);
    push_open(&mut ses, root, "src/main.spc", main);
    push_req_at(&mut ses, root, "src/main.spc", 2, "textDocument/hover", 6, 21);
    push_shutdown_exit(&mut ses, 9);
    p.mkfile("session.bin", &ses);
    assert_eq(lsp_run(root), 0);
    let out = read_out(root);
    let o = out.as_str();
    let hover = o.find("\"id\":2,\"result\"");
    let first = o.find(BORROW_MSG);
    assert(hover >= 0, "the hover is answered");
    assert(first >= 0, "the records publish");
    assert(hover < first, "the hover is answered before the round publishes");
    let tail = o.slice(hover as usize, o.len());
    assert(tail.contains("/src/main.spc"), "the root's records publish after it");
    assert(tail.contains("/src/util.spc"), "the imported module's records publish after it");
    assert_eq(count(o, BORROW_MSG), 2 as usize);
}

// The errors of the checks that read the borrow round's bodies (`@tail_recurse`, also its cancellation
// reason, and unbounded recursion) publish with its records, and an edit that fixes the function
// clears them.

const TAIL_BAD: str = "@tail_recurse\nfn f(n: i64) i64 {\n    if n == 0 {\n        return 0;\n    }\n    return 1 + f(n - 1);\n}\n\nfn main() i32 {\n    return f(3) as i32;\n}\n";
const TAIL_FIXED: str = "@tail_recurse\nfn f(n: i64, acc: i64) i64 {\n    if n == 0 {\n        return acc;\n    }\n    return f(n - 1, acc + 1);\n}\n\nfn main() i32 {\n    return f(3, 0) as i32;\n}\n";
const TAIL_MSG: str = "'@tail_recurse': this call of the function to itself cannot become a jump: it is not in tail position";
const RECUR_BAD: str = "fn forever(n: u64) u64 {\n    return forever(n + 1);\n}\n\nfn main() i32 {\n    return forever(1) as i32;\n}\n";
const RECUR_FIXED: str = "fn forever(n: u64) u64 {\n    if n > 9 {\n        return n;\n    }\n    return forever(n + 1);\n}\n\nfn main() i32 {\n    return forever(1) as i32;\n}\n";
const RECUR_MSG: str = "function 'forever' cannot return without calling itself";
// A launched self call that can accept a task cancellation keeps the check after it: the borrow round
// lowers a module with a `@tail_recurse` function with the build's cancellation checks.
const TAIL_CANCEL_BAD: str = "import std::parallel::runtime as rt;\nimport std::parallel::sync as sync;\nimport std::time as time;\n\n@tail_recurse\nfn spin(n: i64) i64 {\n    if n == 0 {\n        return 0;\n    }\n    time::sleep(time::Duration::from_nanos(1));\n    return spin(n - 1);\n}\n\nfn main() i32 {\n    let wg = sync::WaitGroup::new();\n    wg.add(1);\n    let w = wg.clone();\n    launch || {\n        let _ = spin(3);\n        w.done();\n    };\n    let _ = rt::request_cancel(rt::current_key(), rt::CR_USER);\n    wg.wait();\n    rt::shutdown();\n    return 0;\n}\n";
const TAIL_CANCEL_FIXED: str = "import std::parallel::runtime as rt;\nimport std::parallel::sync as sync;\nimport std::time as time;\n\nfn spin(n: i64) i64 {\n    if n == 0 {\n        return 0;\n    }\n    time::sleep(time::Duration::from_nanos(1));\n    return spin(n - 1);\n}\n\nfn main() i32 {\n    let wg = sync::WaitGroup::new();\n    wg.add(1);\n    let w = wg.clone();\n    launch || {\n        let _ = spin(3);\n        w.done();\n    };\n    let _ = rt::request_cancel(rt::current_key(), rt::CR_USER);\n    wg.wait();\n    rt::shutdown();\n    return 0;\n}\n";
const TAIL_CANCEL_MSG: str = "cannot become a jump: it can accept a task cancellation";

fn push_idle_flush(ses: &mut String) {
    let idle = String::from_str("{\"jsonrpc\":\"2.0\",\"method\":\"$/setTrace\",\"params\":{\"value\":\"off\"}}");
    for _ in 0..300 {
        frame(ses, &idle);
    }
}

// All three borrow-round error classes (@tail_recurse, unbounded recursion, @tail_recurse
// cancellation) publish on the bad version and clear on the fixing edit in one session.
@test
fn lsp_borrow_round_errors_publish_and_clear() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", TAIL_BAD);
    let root = p.dir();
    let mut ses = String::new();
    push_init(&mut ses, root);
    push_open(&mut ses, root, "src/main.spc", TAIL_BAD);
    push_idle_flush(&mut ses);
    push_did_change_full(&mut ses, root, "src/main.spc", 2, TAIL_FIXED);
    push_idle_flush(&mut ses);
    push_did_change_full(&mut ses, root, "src/main.spc", 3, RECUR_BAD);
    push_idle_flush(&mut ses);
    push_did_change_full(&mut ses, root, "src/main.spc", 4, RECUR_FIXED);
    push_idle_flush(&mut ses);
    push_did_change_full(&mut ses, root, "src/main.spc", 5, TAIL_CANCEL_BAD);
    push_idle_flush(&mut ses);
    push_did_change_full(&mut ses, root, "src/main.spc", 6, TAIL_CANCEL_FIXED);
    push_shutdown_exit(&mut ses, 9);
    p.mkfile("session.bin", &ses);
    assert_eq(lsp_run(root), 0);
    let out = read_out(root);
    let o = out.as_str();

    assert_eq(count(o, TAIL_MSG), 1 as usize);
    let p1 = response_of(o, TAIL_MSG);
    assert(p1.contains("textDocument/publishDiagnostics") && p1.contains("\"version\":1"), "tail_recurse publishes v1");
    let c2 = response_of(o.slice(o.find(TAIL_MSG) as usize, o.len()), "\"version\":2");
    assert(
        c2.contains("textDocument/publishDiagnostics") && c2.contains("\"diagnostics\":[]"),
        "v2 clears tail_recurse",
    );

    assert_eq(count(o, RECUR_MSG), 1 as usize);
    let p3 = response_of(o, RECUR_MSG);
    assert(p3.contains("textDocument/publishDiagnostics") && p3.contains("\"version\":3"), "recursion publishes v3");
    let c4 = response_of(o.slice(o.find(RECUR_MSG) as usize, o.len()), "\"version\":4");
    assert(c4.contains("textDocument/publishDiagnostics") && c4.contains("\"diagnostics\":[]"), "v4 clears recursion");

    assert_eq(count(o, TAIL_CANCEL_MSG), 1 as usize);
    let p5 = response_of(o, TAIL_CANCEL_MSG);
    assert(p5.contains("textDocument/publishDiagnostics") && p5.contains("\"version\":5"), "tail_cancel publishes v5");
    let c6 = response_of(o.slice(o.find(TAIL_CANCEL_MSG) as usize, o.len()), "\"version\":6");
    assert(c6.contains("textDocument/publishDiagnostics") && c6.contains("\"diagnostics\":[]"), "v6 clears tail_cancel");
}

// A top-level static_assert that compares an element of a constant array of `str` (the prelude's
// `str` conformance answers the `==`), in a module the root imports and in a module without items:
// the server evaluates what the build evaluates, after the module's items and the prelude, and
// reports nothing, as the build does.
const SA_FACTS: str = "pub const N: usize = 3;\npub const NAMES: [str<'static>; N] = [\"a\", \"mono\", \"c\"];\nconst MONO: usize = 1;\nstatic_assert(NAMES[MONO] == \"mono\", \"MONO names the mono entry\");\n\npub fn f() i32 {\n    return 0;\n}\n";
const SA_ONLY: str = "import facts;\n\nstatic_assert(facts::NAMES[2] == \"c\", \"the last entry is c\");\n";
const SA_MAIN: str = "import facts;\nimport only;\n\nfn main() i32 {\n    return facts::f();\n}\n";

@test
fn lsp_static_assert_matches_build() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", SA_MAIN);
    p.mkfile("src/facts.spc", SA_FACTS);
    p.mkfile("src/only.spc", SA_ONLY);
    let b = p.compile("src/main.spc");
    if !b.ok() {
        b.show();
    }
    assert(b.ok(), "the build accepts the asserts");
    let root = p.dir();
    let mut ses = String::new();
    push_init(&mut ses, root);
    push_initialized(&mut ses);
    push_open(&mut ses, root, "src/main.spc", SA_MAIN);
    push_shutdown_exit(&mut ses, 9);
    p.mkfile("session.bin", &ses);
    assert_eq(lsp_run(root), 0);
    let out = read_out(root);
    let o = out.as_str();
    assert(!o.contains("static assertion"), "no static_assert record");
    assert(!o.contains("\"severity\":1"), "no error");
}

// A nested project (a directory with its own build.toml) analyzes with its own roots, as `super-c
// build tools/gen` and `super-c lint` from its directory resolve them: its top-level files import
// each other from its directory and a file of its subdirectory `lib`, at any depth, from `lib`; an
// open document of it gets the same roots. No false error; the real error of `bad.spc` still
// reports.
const NEST_DEEP: str = "import helper;\n\npub fn deep() i32 {\n    return helper::one();\n}\n";

@test
fn lsp_nested_project_uses_its_roots() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", MAIN_OK);
    p.mkfile("tools/gen/build.toml", "bin = \"gen\"\nroot = \"gen.spc\"\n");
    p.mkfile(
        "tools/gen/gen.spc",
        "import util;\n\nfn main() i32 {\n    let r = util::Ref { v: 2 };\n    return r.v - 2;\n}\n",
    );
    p.mkfile("tools/gen/util.spc", "pub struct Ref {\n    pub v: i32,\n}\n");
    p.mkfile("tools/gen/lib/more.spc", "import helper;\n\npub fn more() i32 {\n    return helper::one();\n}\n");
    p.mkfile("tools/gen/lib/helper.spc", "pub fn one() i32 {\n    return 1;\n}\n");
    p.mkfile("tools/gen/bad.spc", STRAY_ERR);
    p.mkfile("tools/gen/lib/x/deep.spc", NEST_DEEP);
    let real = fs::realpath(p.dir());
    assert(real.is_ok(), "the project root resolves");
    let rs = real.unwrap();
    let root = rs.as_str();
    let mut ses = String::new();
    push_init(&mut ses, root);
    push_initialized(&mut ses);
    push_open(&mut ses, root, "tools/gen/lib/x/deep.spc", NEST_DEEP);
    push_shutdown_exit(&mut ses, 9);
    p.mkfile("session.bin", &ses);
    assert_eq(lsp_run(root), 0);
    let out = read_out(root);
    let o = out.as_str();
    assert(o.contains("tools/gen/bad.spc\",\"diagnostics\":[{"), "the nested project is analyzed");
    let files = [
        "tools/gen/gen.spc\"",
        "tools/gen/util.spc\"",
        "tools/gen/lib/more.spc\"",
        "tools/gen/lib/helper.spc\"",
        "tools/gen/lib/x/deep.spc\"",
    ];
    for f in files {
        assert(!response_of(o, f).contains("\"severity\":1"), "no false error in the nested project");
    }
}

// The analysis takes the CPU level and features of the manifest, as `super-c build` and `super-c
// lint` do: with them the call of a function that needs a feature is safe (each instruction set
// takes its own entry and skips the other's), without them it is the build's error.
const FEAT_MAN: str = "bin = \"app\"\nroot = \"src/main.spc\"\ntarget-cpu = \"x86-64-v3\"\ntarget-features = [\"+i8mm\"]\n";
const FEAT_SRC: str = "import std::cpu;\n\n@arch(aarch64)\n@target_feature([cpu::Feature::I8mm])\nfn fast() i32 {\n    return 1;\n}\n\n@arch(x86_64)\n@target_feature([cpu::Feature::Avx2])\nfn fast() i32 {\n    return 1;\n}\n\nfn main() i32 {\n    return fast() - 1;\n}\n";

// The output of a session that opens `src/main.spc` (FEAT_SRC) of project `p` under manifest `man`.
fn feature_session(p: &cli::Proj, man: str) String {
    p.mkfile("build.toml", man);
    p.mkfile("src/main.spc", FEAT_SRC);
    let root = p.dir();
    let mut ses = String::new();
    push_init(&mut ses, root);
    push_initialized(&mut ses);
    push_open(&mut ses, root, "src/main.spc", FEAT_SRC);
    push_shutdown_exit(&mut ses, 9);
    p.mkfile("session.bin", &ses);
    assert_eq(lsp_run(root), 0);
    return read_out(root);
}

@test
fn lsp_applies_the_manifest_cpu_features() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    let with = feature_session(&p, FEAT_MAN);
    assert(!with.as_str().contains("\"severity\":1"), "the manifest's features make the call safe");
    let lint = cli::superc_in(p.dir(), "lint");
    assert(lint.ok(), "as `super-c lint` finds");
    let without = feature_session(&p, "bin = \"app\"\nroot = \"src/main.spc\"\n");
    assert(without.as_str().contains("needs `+"), "without them the call is the build's error");
}

const HINT_HOVER_SRC: str = "import std::alloc::arena as arena;\nfn fetch_items() Option<Vector<String>> {\n    return None;\n}\nfn fetch_arena(a: &arena::Arena) Vector<i32, &arena::Arena> {\n    return Vector::<i32, &arena::Arena>::new_in(a);\n}\npub fn main() i32 {\n    let name = \"Super-C\";\n    let version = 19;\n    let ok = true;\n    println(\"Hello {} {} {}\", name, version, ok);\n    let mut out = Vector::<String>::new();\n    let eo = fetch_items();\n    let a = arena::Arena::new(64);\n    let av = fetch_arena(&a);\n    let _ = (out.len(), eo.is_none(), av.len());\n    return 0;\n}\n";

@test
fn lsp_no_literal_hover_and_no_synthetic_println_inlay_hint() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", HINT_HOVER_SRC);
    let root = p.dir();
    let mut ses = String::new();
    push_init(&mut ses, root);
    push_initialized(&mut ses);
    push_open(&mut ses, root, "src/main.spc", HINT_HOVER_SRC);
    // Inlay hints over the full file: should cover `name`, `version`, `ok`, `eo`, `av`, and NOT desugared `println` or explicit `Vector::<String>::new()`.
    let req = format(
        "{{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/inlayHint\",\"params\":{{\"textDocument\":{{\"uri\":\"file://{}/src/main.spc\"}},\"range\":{{\"start\":{{\"line\":0,\"character\":0}},\"end\":{{\"line\":19,\"character\":0}}}}}}}}",
        root,
    );
    frame(&mut ses, &req);
    // Hover over string literal `"Super-C"` (line 8, col 17), int literal `19` (line 9, col 19), bool literal `true` (line 10, col 15).
    push_req_at(&mut ses, root, "src/main.spc", 3, "textDocument/hover", 8, 17);
    push_req_at(&mut ses, root, "src/main.spc", 4, "textDocument/hover", 9, 19);
    push_req_at(&mut ses, root, "src/main.spc", 5, "textDocument/hover", 10, 15);
    // Hover over declaration `name` (line 8, col 9) and reference `name` (line 11, col 32).
    push_req_at(&mut ses, root, "src/main.spc", 6, "textDocument/hover", 8, 9);
    push_req_at(&mut ses, root, "src/main.spc", 7, "textDocument/hover", 11, 32);
    // Semantic tokens over the full file: desugared `println` must not emit a `variable` token.
    let sem_req = format(
        "{{\"jsonrpc\":\"2.0\",\"id\":8,\"method\":\"textDocument/semanticTokens/full\",\"params\":{{\"textDocument\":{{\"uri\":\"file://{}/src/main.spc\"}}}}}}",
        root,
    );
    frame(&mut ses, &sem_req);
    // Hover over `println` (line 11, col 6) must show `println`, not `sugar_println`.
    push_req_at(&mut ses, root, "src/main.spc", 10, "textDocument/hover", 11, 6);
    // Hover over `eo` (line 13, col 9) must omit default `Global` allocator.
    push_req_at(&mut ses, root, "src/main.spc", 11, "textDocument/hover", 13, 9);
    // Hover over `av` (line 15, col 9) must preserve custom `&Arena` allocator.
    push_req_at(&mut ses, root, "src/main.spc", 12, "textDocument/hover", 15, 9);
    push_shutdown_exit(&mut ses, 9);
    p.mkfile("session.bin", &ses);
    assert_eq(lsp_run(root), 0);
    let out = read_out(root);
    let o = out.as_str();

    let hints = response_of(o, "\"id\":2,");
    assert(hints.contains("\": str\""), "real let name gets : str inlay hint");
    assert(hints.contains("\": i32\""), "real let version gets : i32 inlay hint");
    assert(hints.contains("\": bool\""), "real let ok gets : bool inlay hint");
    assert(hints.contains("\": Option<Vector<String>>\""), "inferred Option<Vector<String>> elides Global");
    assert(hints.contains("Arena"), "custom allocator hint preserves Arena");
    assert(!hints.contains("Global"), "inlay hints never display default Global allocator");
    assert(!hints.contains("\"line\":11"), "no inlay hint emitted on println line");
    assert(!hints.contains("\"line\":12"), "explicit Vector::<String>::new() suppresses redundant inlay hint");

    assert(response_of(o, "\"id\":3,").contains("\"result\":null"), "string literal hover is null");
    assert(response_of(o, "\"id\":4,").contains("\"result\":null"), "integer literal hover is null");
    assert(response_of(o, "\"id\":5,").contains("\"result\":null"), "bool literal hover is null");
    assert(response_of(o, "\"id\":6,").contains("let name"), "declaration hover returns let signature");
    assert(response_of(o, "\"id\":7,").contains("str"), "identifier reference hover returns type");
    // Line 11 (`println(...)`) has deltaLine=1, deltaStart=4, len=7, type=7 (variable) when the synthetic let leaks.
    let sem = response_of(o, "\"id\":8,");
    assert(!sem.contains(",1,4,7,7,"), "desugared println let does not emit a variable semantic token");
    let phov = response_of(o, "\"id\":10,");
    assert(phov.contains("fn println("), "println hover resolves to println declaration");
    assert(!phov.contains("sugar_println"), "println hover does not leak sugar_println shim");
    let ehov = response_of(o, "\"id\":11,");
    assert(ehov.contains("Option<Vector<String>>"), "hover elides default Global allocator");
    assert(!ehov.contains("Global"), "hover does not mention Global allocator");
    let ahov = response_of(o, "\"id\":12,");
    assert(ahov.contains("Arena"), "hover preserves custom Arena allocator");
}
