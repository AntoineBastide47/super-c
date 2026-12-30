// End-to-end CLI tests for `super-c doc` (site generation, `--markdown`, `--llms-txt`, `--check`,
// `--test`, `--inventory`, `--excuses`, `--strip`) and `super-c lint --docs`.
import std::platform::fs as pfs;
import tests::cli_harness as cli;

fn read_rel(dir: str, rel: str) String {
    let full = format("{}/{}", dir, rel);
    let mut f = switch pfs::open(&full, pfs::OpenOptions { read: true }) {
        Ok(fh) => fh,
        Err(_) => {
            return String::new();
        },
    };
    let mut out = String::new();
    let mut buf: [u8; 4096] = [0; 4096];
    let sl = unsafe SliceMut::<u8> { ptr: &mut buf[0], len: 4096 };
    loop {
        let n = switch f.read(sl) {
            Ok(k) => k,
            Err(_) => 0usize,
        };
        if n == 0 {
            break;
        }
        for i in 0..n {
            out.push_byte(buf[i]);
        }
    }
    let _ = f.close();
    return out;
}

@test
fn doc_cli_generates_site_markdown_llms_and_checks_links() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"demo\"\nroot = \"src/main.spc\"\n");
    p.mkfile(
        "src/main.spc",
        M"(// Demo package entry point.

/// Add two integers and return their sum.
///
/// ```superc
/// let s = 2 + 3;
/// assert(s == 5, "sum");
/// ```
pub fn add(a: i32, b: i32) i32 {
    return a + b;
}

/// Entry point calling [`add`].
pub fn main() i32 {
    return add(1, 2) - 3;
}
)",
    );
    let root = p.dir();

    // Generate HTML + Markdown + llms.txt.
    let rg = cli::superc_in(root, "doc -o out_docs --markdown --llms-txt");
    assert(rg.ok(), "super-c doc succeeds");
    let idx = read_rel(root, "out_docs/index.html");
    assert(idx.find("demo") >= 0, "index.html contains project name");
    let css = read_rel(root, "out_docs/style.css");
    assert(css.len() > 100, "style.css emitted");
    let sjson = read_rel(root, "out_docs/search-index.json");
    assert(sjson.find("add") >= 0, "search-index.json contains add");
    let llms = read_rel(root, "out_docs/llms.txt");
    assert(llms.find("add") >= 0, "llms.txt contains add");
    let md = read_rel(root, "out_docs/index.md");
    assert(md.find("demo") >= 0, "index.md emitted");

    // `--check` passes on clean docs and fails on broken intra-doc link.
    let rc_ok = cli::superc_in(root, "doc --check");
    assert(rc_ok.ok(), "doc --check passes on clean docs");

    p.mkfile(
        "src/broken.spc",
        M"(// Module with broken doc link.

/// References [`NonExistentTarget`].
pub fn broken() i32 {
    return 0;
}
)",
    );
    let rc_bad = cli::superc_in(root, "doc --check src/broken.spc");
    assert(!rc_bad.ok(), "doc --check fails on broken link");
    assert(rc_bad.out_has("NonExistentTarget"), "reports unresolved link target");
}

@test
fn doc_cli_doctest_inventory_strip_and_lint_docs() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"sample\"\nroot = \"src/main.spc\"\n");
    p.mkfile(
        "src/main.spc",
        M"(// Sample module for doc-test, strip, and lint --docs.

/// Compute double.
///
/// ```superc
/// let x = 21 * 2;
/// assert(x == 42, "double");
/// ```
///
/// ```superc,compile_fail
/// let bad: i32 = "not an int";
/// ```
pub fn dbl(x: i32) i32 {
    // HACK: temporary inline excuse comment
    let url = "https://example.com//not-a-comment";
    let _ = url;
    return x * 2;
}

pub fn main() i32 {
    return dbl(0);
}
)",
    );
    p.mkfile("GUIDE.md", M"(# Guide

```superc
assert(1 + 1 == 2, "md doctest");
```
)");
    let root = p.dir();

    // `super-c doc --test` runs fenced Super-C blocks from both .spc and .md.
    let rt = cli::superc_in(root, "doc --test src/main.spc GUIDE.md");
    assert(rt.ok(), "doc --test succeeds on valid spc + md snippets");
    assert(rt.out_has("3 passed, 0 failed"), "reports 3 passing doctests");

    // `super-c doc --excuses` flags the HACK comment in JSONL.
    let re = cli::superc_in(root, "doc --excuses src/main.spc");
    assert(re.ok(), "doc --excuses succeeds");
    assert(re.out_has("\"maybe_excuse\":true"), "excuse flagged");
    assert(re.out_has("temporary inline excuse"), "excuse text present");

    // `super-c doc --strip --keep-triple --keep-header` strips inline comments while preserving literals and `///`.
    let rs = cli::superc_in(root, "doc --strip --keep-triple --keep-header src/main.spc");
    assert(rs.ok(), "doc --strip succeeds");
    assert(rs.out_has("/// Compute double."), "keeps triple doc comments");
    assert(rs.out_has("// Sample module"), "keeps module header");
    assert(rs.out_has("https://example.com//not-a-comment"), "preserves string literal with //");
    assert(!rs.out_has("temporary inline excuse"), "strips inline comment");

    // `super-c lint --docs` catches undocumented pub items, private `///`, and missing headers.
    let rl_ok = cli::superc_in(root, "lint --docs src/main.spc");
    assert(rl_ok.ok(), "lint --docs passes on documented module");

    p.mkfile(
        "src/bad.spc",
        M"(pub fn undoc() i32 {
    return 1;
}

/// Misplaced doc comment on private helper.
fn priv_fn() i32 {
    return undoc();
}

pub fn main() i32 {
    return priv_fn() - 1;
}
)",
    );
    let rl_bad = cli::superc_in(root, "lint --docs src/bad.spc");
    assert(!rl_bad.ok(), "lint --docs fails on undocumented pub item and private ///");
    assert(rl_bad.out_has("missing"), "reports missing pub doc or header");
    assert(rl_bad.out_has("private"), "reports private item doc comment");
}

@test
fn doc_cli_guides_flag() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"guide_demo\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", M"(// Guide demo entry point.

/// Entry point.
pub fn main() i32 {
    return 0;
}
)");
    p.mkfile(
        "docs/guide/intro.md",
        M"(# Getting Started

Install Super-C and build a project. Read [ADR 0001](../adr/0001-design.md) and avoid <script>bad()</script>.

| Command | Action |
| --- | --- |
| `build` | Compile binary |
)",
    );
    p.mkfile("docs/adr/0001-design.md", M"(# 0001: Design Notes

Core compiler architecture invariants.
)");
    let root = p.dir();

    let rg = cli::superc_in(root, "doc -o out_docs --include=docs --markdown --llms-txt");
    assert(rg.ok(), "super-c doc --include=docs succeeds");

    let idx = read_rel(root, "out_docs/index.html");
    assert(idx.as_str().contains("<h2>Guides</h2>"), "index.html has Guides section");
    assert(idx.as_str().contains("guides/guide-intro.html"), "index.html links to intro guide");
    assert(idx.as_str().contains("guides/adr-0001-design.html"), "index.html links to ADR guide");

    let intro = read_rel(root, "out_docs/guides/guide-intro.html");
    assert(intro.as_str().contains("<h1>Getting Started</h1>"), "guide page renders H1");
    assert(intro.as_str().contains("href=\"adr-0001-design.html\""), "guide rewrites relative .md link");
    assert(intro.as_str().contains("<table class=\"dir-table\">"), "guide renders Markdown table");
    assert(!intro.as_str().contains("<script>bad()</script>"), "guide escapes raw HTML");
    assert(intro.as_str().contains("&lt;script&gt;bad()&lt;/script&gt;"), "escaped HTML present");

    let sjson = read_rel(root, "out_docs/search-index.json");
    assert(sjson.as_str().contains("\"kind\":\"guide\""), "search-index.json includes guide entries");
    assert(sjson.as_str().contains("Getting Started"), "search-index.json includes guide title");

    let llms = read_rel(root, "out_docs/llms.txt");
    assert(llms.as_str().contains("## Guides"), "llms.txt includes Guides section");
    assert(llms.as_str().contains("guides/guide-intro.html"), "llms.txt includes guide link");

    let md = read_rel(root, "out_docs/guides/guide-intro.md");
    assert(md.as_str().contains("# Getting Started"), "markdown export writes raw guide");
}

@test
fn doc_cli_defaults_search_js_include_and_manifest() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"auto_demo\"\nroot = \"src/main.spc\"\n");
    p.mkfile(
        "src/main.spc",
        M"(// Main module for default doc generation.

/// Compute square of `x`.
pub fn square(x: i32) i32 {
    return x * x;
}

/// Entry point.
pub fn main() i32 {
    return square(0);
}
)",
    );
    p.mkfile(
        "extra/helpers.spc",
        M"(// Extra directory included via `--include` or `[doc] include`.

/// Double an integer.
pub fn twice(x: i32) i32 {
    return x * 2;
}
)",
    );
    p.mkfile("docs/overview.md", M"(# Project Overview

Auto-discovered guide content.
)");
    p.mkfile("NOTES.md", M"(# Release Notes

Standalone markdown file included via --include or [doc] include.
)");
    let root = p.dir();

    // Bare `super-c doc` auto-discovers `docs/`, emits `search-index.js` + `search-index.json` + `llms.txt`,
    // and prints the output `index.html` path.
    let rb = cli::superc_in(root, "doc");
    assert(rb.ok(), "bare super-c doc succeeds");
    assert(rb.out_has("doc: wrote build/doc/index.html"), "prints output index.html path");
    let idx = read_rel(root, "build/doc/index.html");
    assert(idx.as_str().contains("auto_demo"), "uses manifest bin as title");
    assert(idx.as_str().contains("guides/overview.html"), "auto-includes docs/ guides");
    assert(!idx.as_str().contains("guides/NOTES.html"), "standalone .md excluded unless included");
    let sjs = read_rel(root, "build/doc/search-index.js");
    assert(sjs.as_str().starts_with("window.__SC_SEARCH_INDEX__="), "search-index.js wraps index");
    assert(sjs.as_str().contains("square"), "search-index.js contains project symbol");
    assert(!sjs.as_str().contains("twice"), "extra/ is excluded unless passed via --include or [doc] include");
    let search_script = read_rel(root, "build/doc/search.js");
    assert(search_script.as_str().contains("search-index.js"), "search.js loads search-index.js for file://");
    let llms = read_rel(root, "build/doc/llms.txt");
    assert(llms.as_str().contains("square"), "llms.txt emitted by default");

    // Explicit path + `--no-llms-txt` + `--include` overrides defaults cleanly (handles both `.spc` dirs and `.md` files).
    let ri = cli::superc_in(root, "doc src -o out_inc --no-llms-txt --include=extra --include=NOTES.md");
    assert(ri.ok(), "super-c doc --include succeeds");
    assert(ri.out_has("doc: wrote out_inc/index.html"), "prints custom output path");
    assert(read_rel(root, "out_inc/llms.txt").len() == 0, "--no-llms-txt suppresses llms.txt");
    let idx_inc = read_rel(root, "out_inc/index.html");
    assert(!idx_inc.as_str().contains("guides/overview.html"), "explicit src excludes auto docs/");
    assert(idx_inc.as_str().contains("guides/NOTES.html"), "--include=NOTES.md adds standalone markdown guide");
    let sjs_inc = read_rel(root, "out_inc/search-index.js");
    assert(sjs_inc.as_str().contains("twice"), "--include=extra indexes extra module");
    assert(sjs_inc.as_str().contains("Release Notes"), "--include=NOTES.md indexes guide title");

    // Missing `--include` path fails cleanly.
    let rbad = cli::superc_in(root, "doc --include=does_not_exist");
    assert(!rbad.ok(), "missing --include path fails");

    // `[doc]` section in `build.toml` configures defaults cleanly (unified `include` handles dirs and `.md`).
    p.mkfile(
        "build.toml",
        M"(bin = "auto_demo"
root = "src/main.spc"

[doc]
name = "Custom Site"
out-dir = "out_manifest"
include = ["extra", "NOTES.md"]
markdown = true
llms-txt = false
)",
    );
    let rm = cli::superc_in(root, "doc");
    assert(rm.ok(), "super-c doc with [doc] manifest succeeds");
    assert(rm.out_has("doc: wrote out_manifest/index.html"), "uses [doc] out-dir");
    let idx_m = read_rel(root, "out_manifest/index.html");
    assert(idx_m.as_str().contains("Custom Site"), "uses [doc] name");
    assert(idx_m.as_str().contains("guides/overview.html"), "auto-includes docs/ in whole-project mode");
    assert(idx_m.as_str().contains("guides/NOTES.html"), "uses [doc] include for standalone .md");
    assert(
        read_rel(root, "out_manifest/search-index.js").as_str().contains("twice"),
        "uses [doc] include for extra dir",
    );
    assert(read_rel(root, "out_manifest/index.md").as_str().contains("Custom Site"), "uses [doc] markdown");
    assert(read_rel(root, "out_manifest/llms.txt").len() == 0, "uses [doc] llms-txt = false");

    // CLI `--llms-txt` overrides `[doc] llms-txt = false`.
    let rmo = cli::superc_in(root, "doc --llms-txt");
    assert(rmo.ok(), "CLI --llms-txt override succeeds");
    assert(read_rel(root, "out_manifest/llms.txt").as_str().contains("twice"), "CLI overrides [doc] llms-txt");

    // `--wasm=PATH` and `[doc] playground-wasm` stage `play/super-c.wasm`, `play/std-bundle.json`, and `play/manifest.json`.
    p.mkfile("fake-super-c.wasm", "WASM_STUB_BYTES");
    let rw = cli::superc_in(root, "doc -o out_play --wasm=fake-super-c.wasm");
    assert(rw.ok(), "super-c doc --wasm succeeds");
    let play_html = read_rel(root, "out_play/play.html");
    assert(play_html.as_str().contains("data-bundled=\"true\""), "play.html marks wasm bundled");
    let staged_wasm = read_rel(root, "out_play/play/super-c.wasm");
    assert(staged_wasm.as_str() == "WASM_STUB_BYTES", "stages wasm compiler bytes");
    let staged_man = read_rel(root, "out_play/play/manifest.json");
    assert(staged_man.as_str().contains("\"bundled\":true"), "writes playground manifest");
    assert(staged_man.as_str().contains("\"wasm\":\"play/super-c.wasm?v="), "manifest versions wasm URL");
    assert(staged_man.as_str().contains("\"std\":\"play/std-bundle.json?v="), "manifest versions std URL");
    assert(staged_man.as_str().contains("\"worker\":\"play-worker.js?v="), "manifest versions worker URL");
    let staged_std = read_rel(root, "out_play/play/std-bundle.json");
    assert(staged_std.as_str().starts_with("{"), "writes std-bundle.json map");
    assert(staged_std.as_str().contains("std/"), "std-bundle.json includes std sources");

    p.mkfile(
        "build.toml",
        M"(bin = "auto_demo"
root = "src/main.spc"

[doc]
out-dir = "out_play_man"
playground-wasm = "fake-super-c.wasm"
)",
    );
    let rwm = cli::superc_in(root, "doc");
    assert(rwm.ok(), "super-c doc with [doc] playground-wasm succeeds");
    assert(read_rel(root, "out_play_man/play/super-c.wasm").as_str() == "WASM_STUB_BYTES", "manifest stages wasm");

    let rw_bad = cli::superc_in(root, "doc -o out_play_bad --wasm=no-such-file.wasm");
    assert(!rw_bad.ok(), "missing --wasm path fails cleanly");
}
