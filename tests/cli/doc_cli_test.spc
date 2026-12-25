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

    let rg = cli::superc_in(root, "doc -o out_docs --guides=docs --markdown --llms-txt");
    assert(rg.ok(), "super-c doc --guides succeeds");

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
