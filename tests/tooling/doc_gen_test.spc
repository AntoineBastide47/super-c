// Unit and integration tests for `doc::extract`, `doc::model`, `doc::html`, and `doc::driver`.
// Covers doc-comment extraction, multi-module AST model building, visibility filtering,
// intra-doc link resolution, HTML/Markdown/`llms.txt` rendering, HTML escaping, and determinism.

import doc::driver as ddrv;
import doc::extract as ext;
import doc::html as dhtml;
import doc::model as dmod;
import std::parallel::runtime as prt;
import tests::cli_harness as cli;

@test
fn extract_module_header_and_decl_docs() {
    let src = M"(// Geometry primitives for 2D scenes.
// See [`Vec2`] for vector operations.

/// Two-dimensional point with `i64` coordinates.
///
/// Panics: Never panics.
/// Safety: Plain value type with no aliasing invariants.
///
/// ```superc
/// # import math;
/// let p = Vec2 { x: 1, y: 2 };
/// ```
@derive(Copy, Clone)
@align(
    8
)
pub struct Vec2 {
    /// Horizontal coordinate.
    pub x: i64,
    pub y: i64, /// Vertical coordinate.
}

// Internal helper comment only.
pub fn helper() i32 {
    return 0;
}
)";

    let hdr = ext::extract_module_header(src);
    assert(hdr.kind == ext::DOC_DOUBLE, "module header kind");
    assert(hdr.summary.as_str().contains("Geometry primitives"), "module header summary");
    assert(hdr.links.len() == 1, "module header link count");
    assert(hdr.links.at(0).target.as_str() == "Vec2", "module header link target");

    let struct_pos = src.find("pub struct Vec2") as u32;
    let sdoc = ext::extract_decl_doc(src, struct_pos, struct_pos + 15, true);
    assert(sdoc.kind == ext::DOC_TRIPLE, "struct doc kind");
    assert(sdoc.summary.as_str() == "Two-dimensional point with `i64` coordinates.", "struct summary");
    assert(sdoc.sections.len() == 2, "lead-in sections count");
    assert(sdoc.sections.at(0).label.as_str() == "Panics", "first section label");
    assert(sdoc.sections.at(0).body.as_str() == "Never panics.", "first section body");
    assert(sdoc.sections.at(1).label.as_str() == "Safety", "second section label");
    assert(sdoc.fences.len() == 1, "fence count");
    assert(sdoc.fences.at(0).kind == ext::FENCE_RUN, "fence kind");
    assert(sdoc.fences.at(0).code.as_str().contains("import math;"), "hidden line kept in code");
    assert(!sdoc.fences.at(0).display_code.as_str().contains("import math;"), "hidden line omitted in display_code");
    assert(sdoc.fences.at(0).display_code.as_str().contains("let p = Vec2"), "visible line in display_code");

    // Trailing `///` comment on field `y`.
    let y_pos = src.find("pub y: i64,") as u32;
    let ydoc = ext::extract_decl_doc(src, y_pos, y_pos + 11, true);
    assert(ydoc.has_trailing, "trailing comment detected");
    assert(ydoc.summary.as_str() == "Vertical coordinate.", "trailing field doc");

    // `//` comment excluded when `only_triple == true`, included when `false`.
    let h_pos = src.find("pub fn helper()") as u32;
    let h_pub = ext::extract_decl_doc(src, h_pos, h_pos + 15, true);
    assert(h_pub.kind == ext::DOC_DOUBLE, "double slash detected");
    assert(h_pub.raw.len() == 0, "double slash excluded for only_triple");
    let h_priv = ext::extract_decl_doc(src, h_pos, h_pos + 15, false);
    assert(h_priv.summary.as_str() == "Internal helper comment only.", "double slash included when only_triple=false");
}

@test
fn extract_links_and_fence_kinds() {
    let md = M"(See [`Foo::bar`], [custom label](`pkg::Baz`), and ignore `[`NotALink`]`. 

```superc,no_run
# let setup = 1;
let visible = setup;
```
```superc,compile_fail
let bad: i32 = "nope";
```
```superc,ignore
let skipped = 0;
```
```c
# define KEEP_IN_C 1
```
)";

    let (_, _, links, fences) = ext::parse_doc_markdown(md, 0);
    assert(links.len() == 2, "two links outside inline code");
    assert(links.at(0).target.as_str() == "Foo::bar", "first link target");
    assert(links.at(0).display.as_str() == "Foo::bar", "first link display");
    assert(links.at(1).target.as_str() == "pkg::Baz", "second link target");
    assert(links.at(1).display.as_str() == "custom label", "second link display");

    assert(fences.len() == 4, "four fences");
    assert(fences.at(0).kind == ext::FENCE_NO_RUN, "no_run fence");
    assert(!fences.at(0).display_code.as_str().contains("setup = 1"), "hidden line omitted");
    assert(fences.at(1).kind == ext::FENCE_COMPILE_FAIL, "compile_fail fence");
    assert(fences.at(2).kind == ext::FENCE_IGNORE, "ignore fence");
    assert(fences.at(3).kind == ext::FENCE_OTHER, "non-superc fence");
    assert(fences.at(3).display_code.as_str().contains("# define KEEP_IN_C"), "non-superc keeps # lines");
}

fn make_fixture_project() cli::Proj {
    let p = cli::proj_new();
    p.mkfile(
        "math.spc",
        M"(// Numeric and vector primitives for geometry.

/// Maximum supported coordinate.
pub const MAX_COORD: i64 = 10000;

/// Mutable global counter for diagnostics.
pub static mut CALL_COUNT: u64 = 0;

/// Coordinate scalar alias.
pub type Scalar = i64;

/// Sealed metric interface.
pub sealed interface Metric {
    /// Squared norm of the value.
    fn norm_sq(self: &Self) i64;

    /// Returns true when the value is zero.
    fn is_zero(self: &Self) bool {
        return self.norm_sq() == 0;
    }
}

/// Generic pair holding `<A, B>` values and `<script>alert("xss")</script>` text.
///
/// Complexity: O(1) field access.
pub struct Pair<A, B> {
    /// First element.
    pub first: A,
    /// Read-only second element.
    pub(read) second: B,
    secret: i32,
}

/// 2D integer vector.
pub struct Vec2
    invariant self.x <= MAX_COORD
{
    /// X component.
    pub x: Scalar,
    /// Y component.
    pub y: Scalar,
}

extend Vec2 {
    /// Compute squared Euclidean length. See [`Vec2`] and [`clamp`].
    ///
    /// ```superc
    /// # let hidden_setup = 42;
    /// let v = Vec2 { x: 3, y: 4 };
    /// ```
    pub const fn len_sq(self: &Self) i64
        ensures |r| r >= 0
    {
        return self.x * self.x + self.y * self.y;
    }

    fn internal_dot(self: &Self) i64 {
        return self.x;
    }
}

extend Vec2 as Metric {
    pub fn norm_sq(self: &Self) i64 {
        return self.len_sq();
    }
}

/// Raw bit reinterpretation union.
pub union Bits32 {
    /// Unsigned integer view.
    pub u: u32,
    /// Float view.
    pub f: f32,
}

/// Clamp `v` to `[lo, hi]`.
///
/// Panics: When `lo > hi` in debug builds.
pub fn clamp(v: i64, lo: i64, hi: i64) i64
    requires lo <= hi
    ensures |r| r >= lo && r <= hi
{
    if v < lo {
        return lo;
    }
    if v > hi {
        return hi;
    }
    return v;
}

// Private helper omitted in public docs.
fn private_helper(x: i64) i64 {
    return x + 1;
}
)",
    );
    p.mkfile(
        "shapes.spc",
        M"(// 2D shape definitions built on [`math::Vec2`].
import math;

/// Geometric shape variants.
pub enum Shape {
    /// Point at a position.
    Point(math::Vec2),
    /// Circle with center and radius.
    Circle { center: math::Vec2, radius: i64 },
    /// Empty shape.
    Empty,
}

/// Compute bounding radius using [`math::Vec2::len_sq`] and [clamping](`math::clamp`).
///
/// Safety: Safe wrapper around pure geometry math.
pub unsafe fn raw_radius(v: &math::Vec2) i64 {
    return v.len_sq();
}
)",
    );
    return p;
}

@test
fn model_build_filtering_and_link_resolution() {
    let p = make_fixture_project();
    let root = p.dir();
    let mut files = Vector::<String>::new();
    files.push(format("{}/shapes.spc", root));
    files.push(format("{}/math.spc", root));

    // Public-only build.
    let mut opts = ddrv::default_opts();
    opts.site_name = String::from_str("GeoLib");
    opts.include_private = false;

    let (rc, site) = ddrv::load_and_build_site(&files, root, "", &opts);
    assert(rc == 0, "load_and_build_site failed");
    assert(site.modules.len() == 2, "two project modules");
    // Modules sorted alphabetically regardless of input file order.
    assert(site.modules.at(0).path.as_str() == "math", "first module is math");
    assert(site.modules.at(1).path.as_str() == "shapes", "second module is shapes");

    let math_m = site.modules.at(0);
    assert(math_m.doc.summary.as_str().contains("Numeric and vector primitives"), "math module header");

    // Verify private_helper is excluded, while public items + contracts + methods + conformances exist.
    let mut saw_private = false;
    let mut saw_vec2 = false;
    let mut saw_pair = false;
    let mut saw_bits = false;
    let mut saw_metric = false;
    let mut saw_clamp = false;
    let mut saw_scalar = false;
    let mut saw_max = false;
    let mut saw_static = false;
    for i in 0..math_m.items.len() {
        let it = math_m.items.at(i);
        if it.name.as_str() == "private_helper" {
            saw_private = true;
        } else if it.name.as_str() == "Vec2" {
            saw_vec2 = true;
            assert(it.kind == dmod::ITEM_STRUCT, "Vec2 kind");
            assert(it.fields.len() == 2, "Vec2 has 2 pub fields");
            assert(it.invariants.len() == 1, "Vec2 has 1 invariant");
            assert(it.methods.len() == 1, "Vec2 has 1 pub inherent method");
            assert(it.methods.at(0).name.as_str() == "len_sq", "Vec2 method name");
            assert(it.methods.at(0).is_const, "len_sq is const");
            assert(it.methods.at(0).ensures.len() == 1, "len_sq ensures contract");
            assert(it.conformances.len() == 1, "Vec2 has 1 conformance");
            assert(it.conformances.at(0).interface_name.as_str() == "Metric", "Vec2 conforms to Metric");
        } else if it.name.as_str() == "Pair" {
            saw_pair = true;
            assert(it.generics.as_str() == "A, B", "Pair generics");
            assert(it.has_private_fields, "Pair has private field");
            assert(it.fields.len() == 2, "Pair exposes pub and pub(read) fields");
            assert(it.fields.at(1).vis.as_str() == "pub(read)", "second field vis");
        } else if it.name.as_str() == "Bits32" {
            saw_bits = true;
            assert(it.kind == dmod::ITEM_UNION, "Bits32 is union");
            assert(it.fields.len() == 2, "Bits32 has 2 fields");
        } else if it.name.as_str() == "Metric" {
            saw_metric = true;
            assert(it.kind == dmod::ITEM_INTERFACE, "Metric is interface");
            assert(it.is_sealed, "Metric is sealed");
            assert(it.methods.len() == 2, "Metric has 2 methods");
        } else if it.name.as_str() == "clamp" {
            saw_clamp = true;
            assert(it.requires.len() == 1, "clamp requires");
            assert(it.ensures.len() == 1, "clamp ensures");
        } else if it.name.as_str() == "Scalar" {
            saw_scalar = true;
            assert(it.kind == dmod::ITEM_TYPE, "Scalar is type alias");
        } else if it.name.as_str() == "MAX_COORD" {
            saw_max = true;
            assert(it.kind == dmod::ITEM_CONST, "MAX_COORD is const");
        } else if it.name.as_str() == "CALL_COUNT" {
            saw_static = true;
            assert(it.kind == dmod::ITEM_STATIC, "CALL_COUNT is static");
        }
    }
    assert(!saw_private, "private_helper excluded when include_private=false");
    assert(
        saw_vec2 && saw_pair && saw_bits && saw_metric && saw_clamp && saw_scalar && saw_max && saw_static,
        "all public kinds present",
    );

    // Verify enum variants in shapes.
    let shapes_m = site.modules.at(1);
    assert(shapes_m.items.len() == 2, "shapes has Shape and raw_radius");
    assert(shapes_m.items.at(0).kind == dmod::ITEM_ENUM, "Shape is enum");
    assert(shapes_m.items.at(0).variants.len() == 3, "Shape has 3 variants");
    assert(shapes_m.items.at(1).is_unsafe, "raw_radius is unsafe");

    // Intra-doc link resolution tests.
    assert(dmod::resolve_link(&site, "math", "Vec2").as_str() == "#struct.Vec2", "same-mod struct link");
    assert(dmod::resolve_link(&site, "math", "Vec2::len_sq").as_str() == "#method.Vec2.len_sq", "same-mod method link");
    assert(
        dmod::resolve_link(&site, "shapes", "math::Vec2").as_str() == "math.html#struct.Vec2",
        "cross-mod struct link",
    );
    assert(
        dmod::resolve_link(&site, "shapes", "math::Vec2::len_sq").as_str() == "math.html#method.Vec2.len_sq",
        "cross-mod method link",
    );
    assert(
        dmod::resolve_link(&site, "shapes", "math::clamp()").as_str() == "math.html#fn.clamp",
        "trailing parens stripped",
    );
    assert(dmod::resolve_link(&site, "", "math::Vec2").as_str() == "mod/math.html#struct.Vec2", "root-relative link");
    assert(dmod::resolve_link(&site, "math", "DoesNotExist").len() == 0, "unresolved link returns empty");

    // Private build includes private_helper, internal_dot, and Pair.secret.
    opts.include_private = true;
    let (rc2, psite) = ddrv::load_and_build_site(&files, root, "", &opts);
    assert(rc2 == 0, "private build succeeds");
    let pmath = psite.modules.at(0);
    let mut found_priv_fn = false;
    let mut found_priv_field = false;
    let mut found_priv_meth = false;
    for i in 0..pmath.items.len() {
        let it = pmath.items.at(i);
        if it.name.as_str() == "private_helper" {
            found_priv_fn = true;
        }
        if it.name.as_str() == "Pair" && it.fields.len() == 3 {
            found_priv_field = true;
        }
        if it.name.as_str() == "Vec2" && it.methods.len() == 2 {
            found_priv_meth = true;
        }
    }
    assert(found_priv_fn, "include_private includes private_helper");
    assert(found_priv_field, "include_private includes Pair.secret");
    assert(found_priv_meth, "include_private includes Vec2.internal_dot");
}

fn read_rel(dir: str, rel: str) String {
    let p = format("{}/{}", dir, rel);
    return cli::read_text(&p);
}

@test
fn html_markdown_llms_escaping_and_determinism() {
    let p = make_fixture_project();
    let root = p.dir();
    let out1 = format("{}/docs1", root);
    let out2 = format("{}/docs2", root);
    let out_chk = format("{}/docs_chk", root);

    let mut files1 = Vector::<String>::new();
    files1.push(format("{}/math.spc", root));
    files1.push(format("{}/shapes.spc", root));

    let mut files2 = Vector::<String>::new();
    files2.push(format("{}/shapes.spc", root));
    files2.push(format("{}/math.spc", root));

    // check_only writes nothing.
    let mut chk_opts = ddrv::default_opts();
    chk_opts.out_dir = out_chk.clone();
    chk_opts.site_name = String::from_str("GeoLib");
    chk_opts.check_only = true;
    assert(ddrv::run_doc_files(&files1, root, "", &chk_opts) == 0, "check_only succeeds");
    let chk_idx = read_rel(&out_chk, "index.html");
    assert(chk_idx.len() == 0, "check_only writes no index.html");

    // Full run 1 (jobs=1).
    let mut opts1 = ddrv::default_opts();
    opts1.out_dir = out1.clone();
    opts1.site_name = String::from_str("GeoLib <v1>");
    opts1.emit_markdown = true;
    opts1.emit_llms = true;
    opts1.jobs = 1;
    assert(ddrv::run_doc_files(&files1, root, "", &opts1) == 0, "run 1 succeeds");

    // Full run 2 (reversed file order, jobs=2 on native).
    let mut opts2 = ddrv::default_opts();
    opts2.out_dir = out2.clone();
    opts2.site_name = String::from_str("GeoLib <v1>");
    opts2.emit_markdown = true;
    opts2.emit_llms = true;
    opts2.jobs = if cli::on_wasm() {
        1
    } else {
        2
    };
    assert(ddrv::run_doc_files(&files2, root, "", &opts2) == 0, "run 2 succeeds");
    if opts2.jobs > 1 {
        prt::shutdown();
    }

    // Verify all core static site files exist and are byte-identical across runs.
    let rels = [
        "index.html",
        "style.css",
        "search.js",
        "search-index.json",
        "mod/math.html",
        "mod/shapes.html",
        "index.md",
        "mod/math.md",
        "mod/shapes.md",
        "llms.txt",
    ];
    for k in 0..10usize {
        let p1 = format("{}/{}", out1.as_str(), rels[k]);
        let p2 = format("{}/{}", out2.as_str(), rels[k]);
        let b1 = cli::read_text(&p1);
        let b2 = cli::read_text(&p2);
        assert(b1.len() != 0, "generated file is non-empty");
        assert(b1.as_str() == b2.as_str(), "output must be byte-identical across runs and jobs");
    }

    // Verify HTML escaping, links, contracts, callouts, and hidden doc-test lines.
    let idx = read_rel(&out1, "index.html");
    assert(idx.as_str().contains("GeoLib &lt;v1&gt;"), "site name HTML-escaped");
    assert(idx.as_str().contains("mod/math.html"), "index links to math module");
    assert(idx.as_str().contains("mod/shapes.html"), "index links to shapes module");
    assert(idx.as_str().contains("search.js"), "index loads search.js");

    let math_html = read_rel(&out1, "mod/math.html");
    assert(math_html.as_str().contains("Pair&lt;A, B&gt;"), "generic angle brackets escaped");
    assert(!math_html.as_str().contains("<script>alert"), "raw XSS script tag must be escaped");
    assert(math_html.as_str().contains("&lt;script&gt;alert(&quot;xss&quot;)&lt;/script&gt;"), "XSS text escaped");
    assert(!math_html.as_str().contains("hidden_setup"), "hidden # line omitted from rendered HTML");
    assert(math_html.as_str().contains("let v = Vec2"), "visible doc code present in HTML");
    assert(math_html.as_str().contains("href=\"#struct.Vec2\""), "same-mod intra-doc link rendered");
    assert(math_html.as_str().contains("href=\"#fn.clamp\""), "same-mod fn link rendered");
    assert(math_html.as_str().contains("badge-req"), "requires contract badge present");
    assert(math_html.as_str().contains("badge-ens"), "ensures contract badge present");
    assert(math_html.as_str().contains("|r| r &gt;= 0"), "ensures binder preserved and escaped");
    assert(math_html.as_str().contains("badge-inv"), "invariant contract badge present");
    assert(math_html.as_str().contains("callout-panics"), "Panics callout present");
    assert(math_html.as_str().contains("callout-complexity"), "Complexity callout present");

    let shapes_html = read_rel(&out1, "mod/shapes.html");
    assert(shapes_html.as_str().contains("href=\"math.html#method.Vec2.len_sq\""), "cross-mod method link rendered");
    assert(shapes_html.as_str().contains("href=\"math.html#fn.clamp\""), "cross-mod labeled link rendered");
    assert(shapes_html.as_str().contains("callout-safety"), "Safety callout present");

    let sjson = read_rel(&out1, "search-index.json");
    assert(sjson.as_str().contains("\"name\":\"math::Vec2\""), "search index contains math::Vec2");
    assert(sjson.as_str().contains("\"name\":\"math::Vec2::len_sq\""), "search index contains method");
    assert(sjson.as_str().contains("\"url\":\"mod/math.html#struct.Vec2\""), "search index contains URL");

    let math_md = read_rel(&out1, "mod/math.md");
    assert(math_md.as_str().contains("# Module `math`"), "markdown module heading");
    assert(!math_md.as_str().contains("hidden_setup"), "hidden # line omitted from markdown");
    assert(math_md.as_str().contains("**requires** `lo <= hi`"), "markdown contract");

    let llms = read_rel(&out1, "llms.txt");
    assert(llms.as_str().contains("# GeoLib <v1>"), "llms.txt header");
    assert(llms.as_str().contains("pub const fn len_sq"), "llms.txt method signature");
    assert(llms.as_str().contains("requires: `lo <= hi`"), "llms.txt contract");

    // Direct `dhtml::write_site` check with emit_markdown=false, emit_llms=false.
    let (rc3, site3) = ddrv::load_and_build_site(&files1, root, "", &opts1);
    assert(rc3 == 0);
    let out3 = format("{}/docs_html_only", root);
    assert(dhtml::write_site(&site3, &out3, false, false) == 0, "write_site html-only succeeds");
    assert(read_rel(&out3, "index.html").len() != 0, "index.html written");
    assert(read_rel(&out3, "llms.txt").len() == 0, "llms.txt not written when false");
    assert(read_rel(&out3, "index.md").len() == 0, "index.md not written when false");
}
