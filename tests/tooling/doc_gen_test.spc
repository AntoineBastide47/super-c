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

extend<A, B> Pair<A, B> as Metric {
    pub fn norm_sq(self: &Self) i64 {
        return 0;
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
        "search.html",
        "play.html",
        "play.js",
        "play-worker.js",
        "style.css",
        "search.js",
        "search-index.json",
        "search-index.js",
        "mod/math.html",
        "mod/shapes.html",
        "index.md",
        "mod/math.md",
        "mod/shapes.md",
        "llms.txt",
    ];
    for k in 0..15usize {
        let p1 = format("{}/{}", out1.as_str(), rels[k]);
        let p2 = format("{}/{}", out2.as_str(), rels[k]);
        let b1 = cli::read_text(&p1);
        let b2 = cli::read_text(&p2);
        assert(b1.len() != 0, "generated file is non-empty");
        assert(b1.as_str() == b2.as_str(), "output must be byte-identical across runs and jobs");
    }
    assert(read_rel(&out1, "code.html").len() == 0, "code.html is not generated");
    let sjs = read_rel(&out1, "search-index.js");
    assert(sjs.as_str().starts_with("window.__SC_SEARCH_INDEX__="), "search-index.js prefix");

    // Verify HTML escaping, links, contracts, callouts, and hidden doc-test lines.
    let idx = read_rel(&out1, "index.html");
    assert(idx.as_str().contains("GeoLib &lt;v1&gt;"), "site name HTML-escaped");
    assert(idx.as_str().contains("<header class=\"mast\">"), "shared masthead present");
    assert(!idx.as_str().contains("href=\"code.html\""), "index does not link to deleted code.html");
    assert(idx.as_str().contains("href=\"#modules\""), "index hero links to modules section");
    assert(idx.as_str().contains("href=\"play.html\""), "index links to playground");
    assert(idx.as_str().contains("href=\"search.html\""), "index links to search page");
    assert(idx.as_str().contains("mod/math.html"), "index links to math module");
    assert(idx.as_str().contains("mod/shapes.html"), "index links to shapes module");
    assert(idx.as_str().contains("definitions"), "index shows definition counts");
    assert(idx.as_str().contains("search.js"), "index loads search.js");

    let search_html = read_rel(&out1, "search.html");
    assert(search_html.as_str().contains("page-search-input"), "search.html input present");
    assert(search_html.as_str().contains("kind-pill"), "search.html kind filters present");

    let play_html = read_rel(&out1, "play.html");
    assert(play_html.as_str().contains("play-code"), "play.html editor present");
    assert(play_html.as_str().contains("play-editor-stage"), "play.html editor stage present");
    assert(play_html.as_str().contains("play-sel-layer"), "play.html selection layer present");
    assert(play_html.as_str().contains("play-caret"), "play.html custom caret present");
    assert(play_html.as_str().contains("play-highlight"), "play.html semantic highlight layer present");
    assert(play_html.as_str().contains("play-lsp-badge"), "play.html LSP status badge present");
    assert(play_html.as_str().contains("play-hover"), "play.html hover popover present");
    assert(play_html.as_str().contains("play-complete"), "play.html completion menu present");
    assert(play_html.as_str().contains("play-sig"), "play.html signature help popover present");
    assert(play_html.as_str().contains("play-problems"), "play.html problems panel present");
    assert(play_html.as_str().contains("btn-inspect"), "play.html inspect button present");
    assert(play_html.as_str().contains("play-target"), "play.html target/arch selector present");
    assert(play_html.as_str().contains(">Linux (x86_64)<"), "play.html uses target (arch) label for Linux");
    assert(play_html.as_str().contains(">macOS (ARM64)<"), "play.html uses target (arch) label for macOS");
    assert(play_html.as_str().contains(">Windows (x86_64)<"), "play.html uses target (arch) label for Windows");
    assert(play_html.as_str().contains(">WASI (Wasm32)<"), "play.html uses target (arch) label for WASI");
    assert(!play_html.as_str().contains("macos:x86_64"), "play.html omits unsupported macOS x86_64 target");
    assert(!play_html.as_str().contains("windows:aarch64"), "play.html omits unsupported Windows ARM64 target");
    assert(play_html.as_str().contains("play-profile"), "play.html build profile selector present");
    assert(play_html.as_str().contains("play-flags"), "play.html custom compiler flags input present");
    assert(play_html.as_str().contains("btn-lint"), "play.html lint button present");
    assert(play_html.as_str().contains("btn-hotspot"), "play.html hotspot button present");
    assert(play_html.as_str().contains("btn-download-c"), "play.html download C11 button present");
    assert(!play_html.as_str().contains("play-emitc"), "play.html omits inline emitted C11 tab");
    assert(play_html.as_str().contains("play-hotspot"), "play.html hotspot output panel present");
    assert(play_html.as_str().contains("id=\"play-inspect\""), "play.html single Inspect panel present");
    assert(
        play_html.as_str().contains("play-stage-btn"),
        "play.html inline Assembly/Opt LIR/LIR stage switcher present",
    );
    assert(play_html.as_str().contains("play-inspect-body"), "play.html Inspect output container present");
    assert(
        !play_html.as_str().contains("data-tab=\"lir\""),
        "play.html uses single Inspect tab instead of separate LIR tab",
    );
    assert(!play_html.as_str().contains("play-compiler-bar"), "target and flags bar lives inside Inspect panel only");
    assert(play_html.as_str().contains("play.js?v="), "play.html loads versioned play.js");
    assert(play_html.as_str().contains("data-worker=\"play-worker.js?v="), "play.html versions worker URL");
    assert(play_html.as_str().contains("data-bundled=\"false\""), "unbundled playground flagged");

    let play_js = read_rel(&out1, "play.js");
    assert(play_js.as_str().contains("highlightSuperC"), "play.js syntax-highlights hover code");
    assert(play_js.as_str().contains("hover-row"), "play.js renders sectioned VS Code hover rows");
    assert(play_js.as_str().contains("comp-doc"), "play.js renders completion detail/doc pane");
    assert(play_js.as_str().contains("scoreCompletion"), "play.js ranks and highlights completions");
    assert(play_js.as_str().contains("isInsideCommentOrString"), "play.js skips completion in strings/comments");
    assert(play_js.as_str().contains("performUndo"), "play.js implements undo history");
    assert(play_js.as_str().contains("performRedo"), "play.js implements redo history");
    assert(play_js.as_str().contains("updateCompleteSelection"), "play.js navigates completions without DOM rebuild");
    assert(play_js.as_str().contains("suppressNextContextMenu"), "play.js handles Ctrl+Click on macOS");
    assert(play_js.as_str().contains("hintsByLine: hintsByLine"), "play.js passes inlay hints to shared renderer");
    assert(
        read_rel(&out1, "search.js").as_str().contains("inlay-hint"),
        "shared renderer emits inline VS Code inlay hint pills",
    );
    assert(!play_js.as_str().contains("tok-hint"), "play.js removes trailing comment-style inlay hints");
    assert(play_js.as_str().contains("posToSurfaceCoords"), "play.js computes inlay-aware surface coordinates");
    assert(play_js.as_str().contains("renderCaretAndSelection"), "play.js renders custom caret and selections");
    assert(play_js.as_str().contains("play-prob-file"), "play.js renders VS Code problems file header");
    assert(play_js.as_str().contains("examples-lsp.json"), "play.js loads precomputed initial LSP snapshots");
    assert(play_js.as_str().contains("SharedWorker"), "play.js connects to shared prewarmed worker");
    assert(play_js.as_str().contains("buildTarArchive"), "play.js builds POSIX tar archive for C11 download");
    assert(play_js.as_str().contains("shiftCachedLspOverlays"), "play.js edit-shifts cached LSP tokens to avoid flash");
    assert(play_js.as_str().contains("renderInspectStage"), "play.js renders Godbolt-style IR/asm stages");
    assert(play_js.as_str().contains("parseCompilerFlags"), "play.js parses custom compiler flags");
    assert(play_js.as_str().contains("syncProfileControls"), "play.js toggles custom flags for profile dropdown");
    assert(play_js.as_str().contains("'--profile='"), "play.js passes selected build profile flag");
    assert(play_js.as_str().contains("setGbHoverLine"), "play.js links source and IR/asm hover lines");
    assert(
        play_js.as_str().contains("setInspectStage"),
        "play.js switches LIR/Opt LIR/Assembly inside single Inspect tab",
    );
    assert(play_js.as_str().contains("retriggerCurrentView"), "play.js re-runs current view when switching examples");
    assert(play_js.as_str().contains("pendingTabAction"), "play.js runs Hotspot/Inspect on navbar tab click");

    let worker_js = read_rel(&out1, "play-worker.js");
    assert(worker_js.as_str().contains("wasi_snapshot_preview1"), "play-worker.js implements WASI shim");
    assert(worker_js.as_str().contains("WASI_SYSROOT=/sysroot"), "play-worker.js sets virtual sysroot");
    assert(worker_js.as_str().contains("createLspClient"), "play-worker.js includes LSP client");
    assert(worker_js.as_str().contains("sc_lsp_step"), "play-worker.js supports persistent step LSP");
    assert(worker_js.as_str().contains("cache-bundle.json"), "play-worker.js fetches bundled std cache");
    assert(worker_js.as_str().contains("super-c-play-cache-v1"), "play-worker.js persists cache in IndexedDB");
    assert(worker_js.as_str().contains("warmup"), "play-worker.js supports background warmup compilation");
    assert(worker_js.as_str().contains("SharedWorkerGlobalScope"), "play-worker.js supports SharedWorker");
    assert(worker_js.as_str().contains("prewarm"), "play-worker.js supports site-wide prewarm");
    assert(worker_js.as_str().contains(".play_wasm/"), "play-worker.js caches compiled wasm in IndexedDB");
    assert(
        worker_js.as_str().contains("--out-dir=/tmp/cache/.play_build"),
        "play-worker.js persists build .tu_cache and .opt_cache under /tmp/cache/.play_build",
    );
    assert(
        !worker_js.as_str().contains("removeTree('/work/build')"),
        "play-worker.js never wipes the incremental build cache between compiles",
    );
    assert(
        worker_js.as_str().contains("scheduleFlushCacheToIdb"),
        "play-worker.js defers IndexedDB cache flush until after posting results to UI",
    );
    assert(worker_js.as_str().contains("emittedCFiles"), "play-worker.js returns full C11 file list for tar download");
    assert(worker_js.as_str().contains("'--const', '--proofs'"), "play-worker.js wires super-c lint --const --proofs");
    assert(worker_js.as_str().contains("'hotspot', '--static'"), "play-worker.js wires super-c hotspot --static");
    assert(worker_js.as_str().contains("'inspect', '--json'"), "play-worker.js wires super-c inspect --json");
    assert(worker_js.as_str().contains("sanitizeUserFlags"), "play-worker.js forwards custom compiler flags");
    assert(
        worker_js.as_str().contains("Failed to load playground Wasm: "),
        "play-worker.js surfaces real Wasm load/compile errors instead of not-bundled",
    );

    let search_js = read_rel(&out1, "search.js");
    assert(search_js.as_str().contains("prewarm"), "search.js prewarms playground on site load");

    let math_html = read_rel(&out1, "mod/math.html");
    assert(math_html.as_str().contains("Pair&lt;A, B&gt;"), "generic angle brackets escaped");
    assert(
        math_html.as_str().contains("extend&lt;A, B&gt; Pair&lt;A, B&gt;"),
        "generic conformance angle brackets escaped",
    );
    assert(!math_html.as_str().contains("extend<A, B>"), "no raw angle brackets in generic conformance");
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

@test
fn guides_dir_rendering_links_search_llms_and_escaping() {
    let p = make_fixture_project();
    let root = p.dir();
    p.mkfile(
        "docs/guide/tour.md",
        M"(# Language Tour <v1>

Explore Super-C syntax, **ownership**, *slices*, and `Vec2` with <script>alert("xss")</script>.

## Overview

See [ADR 0001](../adr/0001-layout.md#decision), [plain guide](../plain.md), and [`math::Vec2`].
Also [blocked](javascript:alert(1)) and [external](https://example.com/docs).

### Feature Table

| Feature | Type | Notes |
| --- | --- | --- |
| Vectors | `Vec2` | Uses `<i64>` coords |
| Lists | **ordered** | See below |

#### Quick Checklist

- First bullet with `code`
- Second bullet

1. Step one
2. Step two

```` ```superc,compile_fail ```` inline code span at line start must not open a fence.

```superc
// <script>no_exec()</script>
let v = Vec2 { x: 1, y: 2 };
```

## After Inline Ticks

Trailing prose stays outside the code block.
)",
    );
    p.mkfile(
        "docs/adr/0001-layout.md",
        M"(# 0001: Layout Contract

Deterministic layout guarantees for self-hosting builds.

## Decision

Keep enum discriminants append-only. Return to [Language Tour](../guide/tour.md).
)",
    );
    p.mkfile("docs/plain.md", M"(Fallback title guide without an H1 heading.
)");

    let mut files = Vector::<String>::new();
    files.push(format("{}/math.spc", root));
    files.push(format("{}/shapes.spc", root));

    let out1 = format("{}/site_g1", root);
    let out2 = format("{}/site_g2", root);
    let guides_dir = format("{}/docs", root);

    let mut opts1 = ddrv::default_opts();
    opts1.out_dir = out1.clone();
    opts1.site_name = String::from_str("GeoLib");
    opts1.guide_paths.push(guides_dir.clone());
    opts1.emit_markdown = true;
    opts1.emit_llms = true;
    opts1.jobs = 1;
    assert(ddrv::run_doc_files(&files, root, "", &opts1) == 0, "guides run 1 succeeds");

    let mut opts2 = ddrv::default_opts();
    opts2.out_dir = out2.clone();
    opts2.site_name = String::from_str("GeoLib");
    opts2.guide_paths.push(guides_dir.clone());
    opts2.emit_markdown = true;
    opts2.emit_llms = true;
    opts2.jobs = if cli::on_wasm() {
        1
    } else {
        2
    };
    assert(ddrv::run_doc_files(&files, root, "", &opts2) == 0, "guides run 2 succeeds");
    if opts2.jobs > 1 {
        prt::shutdown();
    }

    let rels = [
        "index.html",
        "search-index.json",
        "llms.txt",
        "index.md",
        "guides/adr-0001-layout.html",
        "guides/guide-tour.html",
        "guides/plain.html",
        "guides/adr-0001-layout.md",
        "guides/guide-tour.md",
        "guides/plain.md",
    ];
    for k in 0..10usize {
        let b1 = read_rel(&out1, rels[k]);
        let b2 = read_rel(&out2, rels[k]);
        assert(b1.len() != 0, "guide output file non-empty");
        assert(b1.as_str() == b2.as_str(), "guide output byte-identical across jobs");
    }

    let idx = read_rel(&out1, "index.html");
    let guides_pos = idx.as_str().find("<h2>Guides</h2>");
    let mods_pos = idx.as_str().find("<h2>Modules</h2>");
    assert(guides_pos >= 0 && mods_pos > guides_pos, "index shows Guides above Modules");
    let sb_guides = idx.as_str().find("<h4>Guides</h4>");
    let sb_mods = idx.as_str().find("<h4>Modules</h4>");
    assert(sb_guides >= 0 && sb_mods > sb_guides, "sidebar shows Guides above Modules");
    assert(idx.as_str().contains("guides/guide-tour.html"), "index links to tour guide");
    assert(idx.as_str().contains("guides/adr-0001-layout.html"), "index links to ADR guide");
    assert(idx.as_str().contains("Language Tour &lt;v1&gt;"), "guide title escaped in index");
    assert(!idx.as_str().contains("<script>alert"), "XSS escaped in index summary");

    let tour = read_rel(&out1, "guides/guide-tour.html");
    assert(tour.as_str().contains("<h1>Language Tour &lt;v1&gt;</h1>"), "H1 rendered and escaped");
    assert(tour.as_str().contains("raw-md-link"), "raw .md link emitted when emit_markdown");
    assert(tour.as_str().contains("chapter-pager"), "chapter prev/next navigation emitted");
    assert(tour.as_str().contains("href=\"../guides/adr-0001-layout.html\""), "prev chapter link rendered");
    assert(tour.as_str().contains("href=\"../guides/plain.html\""), "next chapter link rendered");
    assert(tour.as_str().contains("<h2 id=\"overview\">Overview</h2>"), "H2 rendered");
    assert(tour.as_str().contains("<h3 id=\"feature-table\">Feature Table</h3>"), "H3 rendered");
    assert(tour.as_str().contains("<h4 id=\"quick-checklist\">Quick Checklist</h4>"), "H4 rendered");
    assert(tour.as_str().contains("<strong>ownership</strong>"), "bold rendered");
    assert(tour.as_str().contains("<em>slices</em>"), "italic rendered");
    assert(tour.as_str().contains("href=\"adr-0001-layout.html#decision\""), "relative .md link rewritten");
    assert(tour.as_str().contains("href=\"plain.html\""), "relative sibling .md link rewritten");
    assert(tour.as_str().contains("href=\"../mod/math.html#struct.Vec2\""), "intra-doc symbol link resolved");
    assert(tour.as_str().contains("href=\"https://example.com/docs\""), "https link preserved");
    assert(!tour.as_str().contains("javascript:alert"), "javascript URL blocked");
    assert(tour.as_str().contains("<table class=\"dir-table\"><thead><tr><th>Feature</th>"), "pipe table rendered");
    assert(tour.as_str().contains("<code>&lt;i64&gt;</code>"), "table cell code escaped");
    assert(tour.as_str().contains("<ul>\n<li>First bullet"), "unordered list rendered");
    assert(tour.as_str().contains("<ol>\n<li>Step one</li>"), "ordered list rendered");
    assert(
        tour.as_str().contains("data-lang=\"superc\"><code>// &lt;script&gt;no_exec()&lt;/script&gt;"),
        "fence escaped",
    );
    assert(
        tour.as_str().contains("<code>```superc,compile_fail</code>"),
        "line-leading 4-tick inline span rendered as code",
    );
    assert(
        tour.as_str().contains("<h2 id=\"after-inline-ticks\">After Inline Ticks</h2>"),
        "heading after 4-tick inline span preserved",
    );
    assert(!tour.as_str().contains("<script>alert"), "no raw script tag in guide HTML");
    assert(!tour.as_str().contains("<script>no_exec"), "no raw script tag in code block");

    let plain = read_rel(&out1, "guides/plain.html");
    assert(plain.as_str().contains("<h1>plain</h1>"), "fallback filename stem title used");

    let sjson = read_rel(&out1, "search-index.json");
    assert(sjson.as_str().contains("\"kind\":\"guide\""), "search index has guide kind");
    assert(sjson.as_str().contains("\"url\":\"guides/guide-tour.html\""), "search index has guide URL");
    assert(sjson.as_str().contains("\"name\":\"0001: Layout Contract\""), "search index has ADR title");

    let llms = read_rel(&out1, "llms.txt");
    let llms_g = llms.as_str().find("## Guides");
    let llms_m = llms.as_str().find("## Modules");
    assert(llms_g >= 0 && llms_m > llms_g, "llms.txt has Guides before Modules");
    assert(llms.as_str().contains("[Language Tour <v1>](guides/guide-tour.html)"), "llms.txt lists guide");

    let tour_md = read_rel(&out1, "guides/guide-tour.md");
    assert(tour_md.as_str().contains("# Language Tour <v1>"), "raw guide markdown written");

    // Missing guides directory fails cleanly.
    let mut bad_opts = ddrv::default_opts();
    bad_opts.out_dir = format("{}/site_bad", root);
    bad_opts.guide_paths.push(format("{}/does_not_exist", root));
    assert(ddrv::run_doc_files(&files, root, "", &bad_opts) != 0, "missing guide path returns error");
}

@test
fn module_tree_ui_hierarchy_auto_expand_and_controls() {
    let p = cli::proj_new();
    let root = p.dir();
    let mut files = Vector::<String>::new();

    // 15 modules across nested namespaces (including `net` which is both a module and parent dir)
    // so large-project default-collapsed mode (> 12 modules) is exercised.
    let mods = [
        "net.spc",
        "net/tcp.spc",
        "net/http/client.spc",
        "net/http/server.spc",
        "alpha/a1.spc",
        "alpha/a2.spc",
        "alpha/a3.spc",
        "alpha/a4.spc",
        "beta/b1.spc",
        "beta/b2.spc",
        "beta/b3.spc",
        "beta/b4.spc",
        "std/demo_io.spc",
        "std/collections/demo_vec.spc",
        "util.spc",
    ];
    for i in 0..15usize {
        let rel = mods[i];
        p.mkfile(rel, "// Module summary.\n\n/// Public symbol.\npub fn ping() i32 {\n    return 1;\n}\n");
        files.push(format("{}/{}", root, rel));
    }

    let out = format("{}/site", root);
    let mut opts = ddrv::default_opts();
    opts.out_dir = out.clone();
    opts.site_name = String::from_str("TreeDemo");
    opts.include_std = true;
    opts.jobs = 1;
    assert(ddrv::run_doc_files(&files, root, "", &opts) == 0, "tree site builds");

    let idx = read_rel(&out, "index.html");
    assert(idx.as_str().contains("<ul class=\"tree-list\">"), "sidebar renders module tree");
    assert(idx.as_str().contains("data-tree-toggle=\"open\""), "expand all control present");
    assert(idx.as_str().contains("data-tree-toggle=\"close\""), "collapse all control present");
    assert(idx.as_str().contains("<div class=\"code-tree\">"), "index renders collapsible module tree");
    assert(!idx.as_str().contains("<table class=\"dir-table\">"), "index replaces flat table with tree");
    assert(
        idx.as_str().contains(
            "<details class=\"tree-dir\" data-default-open=\"0\"><summary class=\"tree-summary\"><span class=\"tree-chev\" aria-hidden=\"true\"></span><a class=\"tree-link\" href=\"mod/net.html\" title=\"net\">net</a><span class=\"tree-count\">4</span></summary>",
        ),
        "parent module renders link + subtree count and starts collapsed on large index",
    );
    assert(
        idx.as_str().contains(
            "<span class=\"tree-folder\" title=\"net::http\">http</span><span class=\"tree-count\">2</span>",
        ),
        "virtual namespace renders folder label + count",
    );

    // On a deeply nested module page, ancestor branches open automatically while sibling branches stay collapsed.
    let client = read_rel(&out, "mod/net-http-client.html");
    assert(
        client.as_str().contains(
            "<details class=\"tree-dir\" data-default-open=\"1\" open><summary class=\"tree-summary\"><span class=\"tree-chev\" aria-hidden=\"true\"></span><a class=\"tree-link\" href=\"../mod/net.html\" title=\"net\">net</a>",
        ),
        "net ancestor auto-opens for net::http::client",
    );
    assert(
        client.as_str().contains(
            "<details class=\"tree-dir\" data-default-open=\"1\" open><summary class=\"tree-summary\"><span class=\"tree-chev\" aria-hidden=\"true\"></span><span class=\"tree-folder\" title=\"net::http\">http</span>",
        ),
        "net::http ancestor auto-opens for net::http::client",
    );
    assert(
        client.as_str().contains(
            "<li class=\"tree-leaf active\"><a href=\"../mod/net-http-client.html\" title=\"net::http::client\">client</a></li>",
        ),
        "active leaf highlights short segment name with full title",
    );
    assert(
        client.as_str().contains(
            "<details class=\"tree-dir\" data-default-open=\"0\"><summary class=\"tree-summary\"><span class=\"tree-chev\" aria-hidden=\"true\"></span><span class=\"tree-folder\" title=\"alpha\">alpha</span>",
        ),
        "unrelated alpha branch stays collapsed",
    );

    // Sidebar splits Standard Library and Project Modules as separate collapsible trees when both exist.
    assert(read_rel(&out, "code.html").len() == 0, "code.html is not generated");
    assert(idx.as_str().contains("<h4>Standard Library</h4>"), "sidebar has Standard Library group");
    assert(idx.as_str().contains("<h4>Project Modules</h4>"), "sidebar has Project Modules group");
    assert(idx.as_str().contains("data-tree-target=\".mod-tree-std\""), "sidebar has std expand/collapse controls");
    assert(idx.as_str().contains("data-tree-target=\".mod-tree-proj\""), "sidebar has project expand/collapse controls");
    assert(
        idx.as_str().contains("<details class=\"code-tree-dir\" data-mod=\"net\" data-default-open=\"0\">"),
        "project namespace starts collapsed in large tree",
    );
    assert(
        client.as_str().contains("<a href=\"../index.html#modules\">Modules</a>"),
        "module breadcrumb links to index modules section",
    );

    // Cache-busting asset hashes prevent stale CSS/JS across root and nested pages.
    assert(idx.as_str().contains("href=\"style.css?v="), "index.html versioned style.css link");
    assert(idx.as_str().contains("src=\"search.js?v="), "index.html versioned search.js script");
    assert(client.as_str().contains("href=\"../style.css?v="), "module page versioned style.css link");
    assert(client.as_str().contains("src=\"../search.js?v="), "module page versioned search.js script");
    let css = read_rel(&out, "style.css");
    assert(css.as_str().contains(".sidebar ul.tree-children"), "nested tree ul overrides sidebar ul padding");
    assert(css.as_str().contains(".tree-summary::marker"), "native details marker suppressed");
}

@test
fn book_tree_ui_chapters_auto_expand_and_pager() {
    let p = cli::proj_new();
    let root = p.dir();

    p.mkfile("src/lib.spc", "// Demo crate.\n\n/// Demo entry.\npub fn demo() i32 { return 1; }\n");
    p.mkfile("docs/book/SUMMARY.md", "# The Demo Book\n\nTable of contents for the demo book.\n");
    p.mkfile("docs/book/01-getting-started/01-install.md", "# 1.1 Installation\n\nInstall instructions.\n");
    p.mkfile(
        "docs/book/01-getting-started/02-hello.md",
        "# 1.2 Hello World\n\nFirst program.\n\n```superc\n# import std::math;\nprintln(\"hi\");\n```\n\n```superc,hotspot,inspect\nfn hot() i32 { return 1; }\n```\n\n```superc,compile_fail\nlet x: i32 = \"bad\";\n```\n\n```superc,no_run\nfn demo_only() {}\n```\n\n```superc,ignore\nnot valid syntax\n```\n",
    );
    p.mkfile("docs/book/02-project-cli/01-args.md", "# 2.1 Parsing CLI Args\n\nCommand line arguments.\n");
    p.mkfile("docs/guide/tour.md", "# Language Tour\n\nQuick tour.\n");

    let mut files = Vector::<String>::new();
    files.push(format("{}/src/lib.spc", root));
    let out = format("{}/site", root);
    let mut opts = ddrv::default_opts();
    opts.out_dir = out.clone();
    opts.site_name = String::from_str("BookDemo");
    opts.guide_paths.push(format("{}/docs", root));
    opts.jobs = 1;
    assert(ddrv::run_doc_files(&files, root, "", &opts) == 0, "book site builds");

    let idx = read_rel(&out, "index.html");
    assert(idx.as_str().contains(">Book</a>"), "masthead has Book link");
    assert(idx.as_str().contains(">Guides</a>"), "masthead has Guides link");
    assert(idx.as_str().contains("Table of contents &rarr;"), "Book section links to table of contents");
    assert(idx.as_str().contains("<nav class=\"book-tree\">"), "sidebar renders book tree");
    assert(idx.as_str().contains("data-tree-target=\".book-tree\""), "book tree has expand/collapse controls");
    assert(idx.as_str().contains("01. Getting Started"), "formatted chapter label in book tree");
    assert(idx.as_str().contains("02. Project CLI"), "acronym uppercased in chapter label");
    assert(idx.as_str().contains("<section class=\"book-list\">"), "index has dedicated The Book section");
    assert(idx.as_str().contains("2 sections"), "chapter card summarizes section count");

    // SUMMARY.md sorts first among book pages; next goes to 01-install.
    let summary = read_rel(&out, "guides/book-SUMMARY.html");
    assert(
        summary.as_str().contains("href=\"../guides/book-01-getting-started-01-install.html\""),
        "SUMMARY next link goes to first chapter section",
    );

    // Chapter 1 auto-opens on a Chapter 1 page while Chapter 2 stays collapsed.
    let hello = read_rel(&out, "guides/book-01-getting-started-02-hello.html");
    assert(
        hello.as_str().contains(
            "<details class=\"tree-dir\" data-default-open=\"1\" open><summary class=\"tree-summary\"><span class=\"tree-chev\" aria-hidden=\"true\"></span><span class=\"tree-folder\" title=\"01. Getting Started\">01. Getting Started</span>",
        ),
        "active book chapter auto-opens",
    );
    assert(
        hello.as_str().contains(
            "<details class=\"tree-dir\" data-default-open=\"0\"><summary class=\"tree-summary\"><span class=\"tree-chev\" aria-hidden=\"true\"></span><span class=\"tree-folder\" title=\"02. Project CLI\">02. Project CLI</span>",
        ),
        "inactive book chapter stays collapsed",
    );

    // Pager stays inside book/ and does not jump into guide/tour.md at the end of the book.
    let last_book = read_rel(&out, "guides/book-02-project-cli-01-args.html");
    assert(!last_book.as_str().contains("pager-next"), "last book page has no next pager into Guides");
    assert(
        last_book.as_str().contains("href=\"../guides/book-01-getting-started-02-hello.html\""),
        "last book page prev link stays inside Book",
    );

    // Inline snippet runner metadata: hidden `# ` lines stripped from display but kept in data-code-b64,
    // fence modifiers preserved in data-fence, and search.js / style.css wire Run + output + Edit.
    assert(!hello.as_str().contains("import std::math"), "hidden setup line omitted from raw displayed HTML");
    assert(
        hello.as_str().contains("data-lang=\"superc\" data-code-b64=\"") && hello.as_str().contains(
            "><code>println(&quot;hi&quot;);\n</code>",
        ),
        "hidden setup line encoded in data-code-b64 while visible code displays cleanly",
    );
    assert(
        hello.as_str().contains("data-lang=\"superc\" data-tools=\"hotspot,inspect\""),
        "hotspot and inspect fence tools emitted in data-tools",
    );
    assert(
        hello.as_str().contains("data-lang=\"superc\" data-fence=\"compile_fail\""),
        "compile_fail fence attribute emitted",
    );
    assert(hello.as_str().contains("data-lang=\"superc\" data-fence=\"no_run\""), "no_run fence attribute emitted");
    assert(hello.as_str().contains("data-lang=\"superc\" data-fence=\"ignore\""), "ignore fence attribute emitted");

    let js = read_rel(&out, "search.js");
    assert(js.as_str().contains("window.__SC_CODE__"), "search.js exports shared code highlighter/viewer helpers");
    assert(js.as_str().contains("play-editor-readonly"), "search.js uses unified readonly playground editor DOM");
    assert(js.as_str().contains("COPY_ICON_SVG"), "search.js uses standardized copy icon SVG");
    assert(js.as_str().contains("fallbackCopyText"), "search.js includes clipboard fallback for non-secure contexts");
    assert(js.as_str().contains("cls = 'tok-var'"), "lexLineSpans colors variables immediately without waiting for LSP");
    assert(js.as_str().contains("code-tool-run"), "search.js wires Run button");
    assert(js.as_str().contains("code-tool-test"), "search.js wires Test button");
    assert(js.as_str().contains("code-tool-bench"), "search.js wires Bench button");
    assert(js.as_str().contains("code-tool-hotspot"), "search.js wires Hotspot button");
    assert(js.as_str().contains("code-tool-inspect"), "search.js wires Inspect button");
    assert(js.as_str().contains("code-inspect-panel"), "search.js renders inline inspect controls");
    assert(js.as_str().contains("code-tool-lint"), "search.js wires Lint button");
    assert(js.as_str().contains("code-tool-edit"), "search.js wires Edit button");
    assert(js.as_str().contains("code-output-body"), "search.js renders inline output panel");
    assert(js.as_str().contains("type: 'exec', id: id, mode: mode"), "search.js executes snippets in worker");
    assert(js.as_str().contains("execSnippet('lint'"), "search.js runs lint mode from Lint button");
    assert(js.as_str().contains("execSnippet('test'"), "search.js runs test mode from Test button");
    assert(js.as_str().contains("execSnippet('bench'"), "search.js runs bench mode from Bench button");
    assert(js.as_str().contains("execSnippet('hotspot'"), "search.js runs hotspot mode from Hotspot button");
    assert(js.as_str().contains("execSnippet('inspect'"), "search.js runs inspect mode from Inspect button");
    assert(
        js.as_str().contains("Compiler crash (exit "),
        "search.js treats compiler crashes as errors even on compile_fail",
    );
    assert(
        js.as_str().contains("ev.key === 'ArrowLeft'") && js.as_str().contains("a.pager-prev[href]"),
        "search.js navigates to previous chapter on Left arrow",
    );
    assert(
        js.as_str().contains("ev.key === 'ArrowRight'") && js.as_str().contains("a.pager-next[href]"),
        "search.js navigates to next chapter on Right arrow",
    );
    assert(js.as_str().contains("type: 'prewarm', baseUrl: ''"), "prewarm uses worker-relative baseUrl");
    assert(js.as_str().contains("decodeSemTokens"), "search.js decodes LSP semantic tokens for snippet coloring");
    assert(js.as_str().contains("wantTokens: true"), "search.js requests semantic tokens from worker LSP");
    assert(js.as_str().contains("wantHints: false"), "search.js leaves out inlay hints and diagnostics on snippets");
    assert(js.as_str().contains("function softNavigate("), "search.js implements same-origin soft navigation");
    assert(js.as_str().contains("history.pushState"), "search.js updates browser history on soft navigation");
    assert(js.as_str().contains("acquireWorker"), "search.js shares a persistent worker across soft navigations");
    assert(idx.as_str().contains("<script defer src=\"search.js?v="), "index.html defers search.js");
    let play_html = read_rel(&out, "play.html");
    assert(play_html.as_str().contains("id=\"btn-test\""), "play.html has Test button");
    assert(play_html.as_str().contains("id=\"btn-bench\""), "play.html has Bench button");
    assert(play_html.as_str().contains("<script defer src=\"play.js?v="), "play.html defers play.js");
    let play_js = read_rel(&out, "play.js");
    assert(play_js.as_str().contains("SC_CODE.renderCodeLines"), "play.js reuses shared renderCodeLines");
    assert(
        play_js.as_str().contains("__scMountPlay") && play_js.as_str().contains("__scUnmountPlay"),
        "play.js supports mount/unmount across soft navigation",
    );
    assert(play_js.as_str().contains("syncTestBenchButtons"), "play.js toggles Test and Bench buttons");
    assert(!play_js.as_str().contains("function lexLineSpans"), "play.js does not duplicate lexLineSpans");
    let worker_js = read_rel(&out, "play-worker.js");
    assert(
        worker_js.as_str().contains("__sc_bundle_url__"),
        "play-worker.js skips refetching cache-bundle.json when already seeded in IndexedDB",
    );
    assert(worker_js.as_str().contains("if (mode === 'test')"), "play-worker.js supports test mode");
    assert(worker_js.as_str().contains("if (mode === 'bench')"), "play-worker.js supports bench mode");
    assert(
        worker_js.as_str().contains("fetch(joinBase(baseUrl, 'play/manifest.json'), { cache: 'no-cache' })"),
        "play-worker.js fetches manifest.json with no-cache for versioned bundle URLs",
    );
    assert(
        worker_js.as_str().contains("computeCacheNamespace(wasmBuf, stdObj)"),
        "play-worker.js hashes std bundle contents into IndexedDB cache namespace",
    );
    let search_js = read_rel(&out, "search.js");
    assert(
        search_js.as_str().contains("function tryStartMatchertext("),
        "search.js lexes verbatim and interpolating matchertext literals",
    );
    let css = read_rel(&out, "style.css");
    assert(css.as_str().contains(".code-output-body"), "style.css styles inline output drawer");
    assert(css.as_str().contains(".code-tool-run"), "style.css styles Run button");
    assert(css.as_str().contains(".play-editor-readonly"), "style.css styles unified readonly snippet editor");
    assert(
        css.as_str().contains(".code-wrap.code-wrap-sc .code-pane-head { position: sticky; top: var(--mast-h);"),
        "style.css makes snippet header sticky below masthead",
    );
    assert(css.as_str().contains(".code-tool-copy"), "style.css styles copy icon button");
}

@test
fn superc_site_pages_seo_sitemap_and_footer() {
    let p = cli::proj_new();
    let root = p.dir();
    p.mkfile("src/lib.spc", "// Core demo module.\n\n/// Demo entry.\npub fn demo() i32 { return 1; }\n");
    p.mkfile("docs/book/SUMMARY.md", "# The Super-C Book\n\nComplete systems programming guide.\n");

    let mut files = Vector::<String>::new();
    files.push(format("{}/src/lib.spc", root));
    let out = format("{}/site", root);
    let mut opts = ddrv::default_opts();
    opts.out_dir = out.clone();
    opts.site_name = String::from_str("Super-C");
    opts.guide_paths.push(format("{}/docs", root));
    opts.jobs = 1;
    assert(ddrv::run_doc_files(&files, root, "", &opts) == 0, "Super-C site builds");

    let idx = read_rel(&out, "index.html");
    assert(idx.as_str().contains("rel=\"icon\" type=\"image/svg+xml\""), "inline SVG favicon emitted");
    assert(idx.as_str().contains("rel=\"canonical\""), "canonical link emitted on Super-C home");
    assert(idx.as_str().contains("property=\"og:title\""), "Open Graph title emitted");
    assert(idx.as_str().contains("name=\"twitter:card\""), "Twitter card meta emitted");
    assert(idx.as_str().contains("application/ld+json"), "JSON-LD structured data emitted");
    assert(idx.as_str().contains(">Home</a>"), "masthead includes explicit Home link");
    assert(idx.as_str().contains("href=\"compare.html\""), "masthead links to Compare");
    assert(idx.as_str().contains("href=\"benchmarks.html\""), "masthead links to Benchmarks");
    assert(idx.as_str().contains("href=\"install.html\""), "masthead links to Install");
    assert(idx.as_str().contains("href=\"status.html\""), "masthead links to Status");
    assert(idx.as_str().contains("<footer class=\"site-footer\">"), "site footer emitted");
    assert(idx.as_str().contains("id=\"sc-hero-install\""), "home hero includes host-aware Install button");
    assert(idx.as_str().contains("STAGE 01 / 05"), "home pipeline starts on Stage 01");
    assert(idx.as_str().contains("pub fn clamp_percent"), "home pipeline pre-renders Stage 01 HTML for crawlers");

    let cmp = read_rel(&out, "compare.html");
    assert(cmp.as_str().contains("Super-C vs C, C++, Rust, Zig, Go, and Odin"), "compare.html heading present");
    assert(cmp.as_str().contains("site-page-wide"), "compare.html uses wide page container for 8-column matrix");
    assert(cmp.as_str().contains("cmp-matrix"), "compare.html applies fixed-layout matrix class");
    assert(!cmp.as_str().contains("cmp-col-sc"), "compare.html keeps Super-C column visually neutral");
    assert(cmp.as_str().contains("data-cmp-focus=\"rust\""), "compare.html Rust focus filter present");
    assert(cmp.as_str().contains("data-cmp-focus=\"go\""), "compare.html Go focus filter present");
    assert(cmp.as_str().contains("data-cmp-focus=\"odin\""), "compare.html Odin focus filter present");

    let inst = read_rel(&out, "install.html");
    assert(inst.as_str().contains("super-c-macos-arm64.tar.gz"), "install.html links macOS release asset");
    assert(inst.as_str().contains("super-c-windows-x86_64.zip"), "install.html links Windows release asset");
    assert(inst.as_str().contains("id=\"inst-detected-pill\""), "install.html exposes host-detection badge hook");
    assert(inst.as_str().contains("data-target-id=\"macos-arm64\""), "install.html tags archive rows by host target");
    assert(
        inst.as_str().contains("export PATH=\"$HOME/.super-c/bin:$PATH\""),
        "install.html exports PATH in quickstart",
    );
    assert(
        inst.as_str().contains("https://antoinebastide47.github.io/super-c/install.sh"),
        "install.html uses hosted install.sh URL",
    );

    let bench = read_rel(&out, "benchmarks.html");
    assert(bench.as_str().contains("0.82&times;"), "benchmarks.html includes measured geomean");
    assert(bench.as_str().contains("Clang 23.1.7"), "benchmarks.html cites Clang 23.1.7 baseline");
    assert(bench.as_str().contains("-flto=full"), "benchmarks.html cites full LTO baseline");
    assert(bench.as_str().contains("12 / 13 kernels"), "benchmarks.html includes updated win tally");
    assert(bench.as_str().contains("n = 100,000,000"), "benchmarks.html uses scaled divisor_sum input");
    assert(bench.as_str().contains("n = 4,096"), "benchmarks.html uses scaled walsh_hadamard input");
    assert(bench.as_str().contains("5,545"), "benchmarks.html includes std::json On-Demand throughput");
    assert(bench.as_str().contains("2,606"), "benchmarks.html includes std::json Arena DOM throughput");
    assert(bench.as_str().contains("84/84 OK"), "benchmarks.html reports 84/84 verified JSON lanes");
    assert(bench.as_str().contains("On-Demand (1T"), "benchmarks.html lists On-Demand layer");
    assert(bench.as_str().contains("Typed / SoA (1T)"), "benchmarks.html lists Typed / SoA layer");
    assert(bench.as_str().contains("Tape DOM (1T, read-only)"), "benchmarks.html lists read-only Tape DOM layer");
    assert(bench.as_str().contains("Arena DOM (1T, mutable)"), "benchmarks.html lists mutable Arena DOM layer");
    assert(bench.as_str().contains("Serialize (1T)"), "benchmarks.html lists Serialize layer");
    assert(bench.as_str().contains("Parallel NDJSON (MT)"), "benchmarks.html lists Parallel NDJSON layer");
    assert(bench.as_str().contains("Parallel Array (MT)"), "benchmarks.html lists Parallel Array layer");
    assert(bench.as_str().contains("Peak RSS (MB)"), "benchmarks.html includes Peak RSS column");
    assert(bench.as_str().contains("simdjson 4.6.4"), "benchmarks.html compares std::json against pinned simdjson");
    assert(bench.as_str().contains("Glaze 9.1.0"), "benchmarks.html compares std::json against pinned Glaze");
    assert(bench.as_str().contains("yyjson 0.13.0"), "benchmarks.html compares std::json against pinned yyjson");
    assert(bench.as_str().contains("sonic-rs 0.5.13"), "benchmarks.html compares std::json against pinned sonic-rs");
    assert(bench.as_str().contains("orjson 3.13.0"), "benchmarks.html compares std::json against pinned orjson");
    assert(!bench.as_str().contains("bench-notes"), "benchmarks.html omits prose bullet block under JSON table");
    assert(bench.as_str().contains("0.43 s"), "benchmarks.html includes sub-second incremental edit time");
    assert(bench.as_str().contains("bench/compare/json/run.sh"), "benchmarks.html includes JSON reproduction command");
    assert(
        bench.as_str().contains("bench/compare/compress/run.sh"),
        "benchmarks.html includes std::compress reproduction command",
    );
    assert(bench.as_str().contains("bench/native_suite/run.py"), "benchmarks.html includes reproduction command");
    assert(bench.as_str().contains("liblz4 1.11.1"), "benchmarks.html compares std::compress against liblz4");
    assert(bench.as_str().contains("libzstd 1.6.0"), "benchmarks.html compares std::compress against libzstd");
    assert(bench.as_str().contains("libdeflate 1.27"), "benchmarks.html compares std::compress against libdeflate");
    assert(bench.as_str().contains("zlib-ng 2.3.3"), "benchmarks.html compares std::compress against zlib-ng");
    assert(bench.as_str().contains("85/85 OK"), "benchmarks.html reports 85/85 verified compression lanes");
    assert(bench.as_str().contains("LZ4 Block (fast, 1T)"), "benchmarks.html lists LZ4 Block row");
    assert(bench.as_str().contains("DEFLATE L6 (1T)"), "benchmarks.html lists DEFLATE L6 row");
    assert(bench.as_str().contains("Zstd Parallel L1 (MT)"), "benchmarks.html lists Zstd Parallel L1 row");
    let native_pos = bench.as_str().find("id=\"bench-native-h\"");
    let compile_pos = bench.as_str().find("id=\"bench-compile-h\"");
    let json_pos = bench.as_str().find("id=\"bench-json-h\"");
    let compress_pos = bench.as_str().find("id=\"bench-compress-h\"");
    assert(
        native_pos >= 0 && compile_pos > native_pos && json_pos > compile_pos && compress_pos > json_pos,
        "benchmarks.html orders Native, Compiler, JSON, then Compress",
    );

    let stat = read_rel(&out, "status.html");
    assert(!stat.as_str().contains("FAQPage"), "status.html omits removed FAQPage JSON-LD");
    assert(!stat.as_str().contains("Frequently Asked Questions"), "status.html omits removed FAQ section");
    assert(stat.as_str().contains("class=\"rm-timeline\""), "status.html renders visual timeline roadmap");
    assert(stat.as_str().contains("CompCert-style"), "status.html describes CompCert-style formal verification");
    assert(stat.as_str().contains("Clang, Rust, Odin"), "status.html lists external compiler backend targets");
    assert(
        stat.as_str().contains("Fully self-contained standard library"),
        "status.html includes self-contained std milestone",
    );
    assert(stat.as_str().contains("arm64-apple-macos11.0"), "status.html lists target table triples");

    let search = read_rel(&out, "search.html");
    assert(search.as_str().contains("content=\"noindex, follow\""), "search.html sets noindex for crawlers");

    let sm = read_rel(&out, "sitemap.xml");
    assert(sm.as_str().contains("<urlset xmlns=\"http://www.sitemaps.org/schemas/sitemap/0.9\">"), "sitemap.xml header");
    assert(sm.as_str().contains("compare.html</loc>"), "sitemap.xml indexes compare.html");
    assert(!sm.as_str().contains("search.html</loc>"), "sitemap.xml omits noindex search.html");

    let rb = read_rel(&out, "robots.txt");
    assert(rb.as_str().contains("Disallow: /play/"), "robots.txt skips large Wasm bundle directory");
    assert(rb.as_str().contains("Sitemap: https://"), "robots.txt points to sitemap.xml");

    let sidx = read_rel(&out, "search-index.json");
    assert(sidx.as_str().contains("\"compare.html\""), "search index includes compare.html");
    assert(sidx.as_str().contains("\"install.html\""), "search index includes install.html");
    assert(sidx.as_str().contains("\"benchmarks.html\""), "search index includes benchmarks.html");
    assert(sidx.as_str().contains("\"status.html\""), "search index includes status.html");
}
