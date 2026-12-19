// Cross-module custom attribute discovery (`Reflect::annotated::<A>()`,
// `Reflect::annotated_fns::<A, F>()`), canonical deterministic ordering, `InstGraph` liveness roots,
// unused-item lint exemption, `@platform` exclusion, signature diagnostics, incremental TU cache
// invalidation, and LSP hover/completion docs.
import tests::harness as h;
import tests::cli_harness as cli;
import ast::ast as ast;
import lsp::features as lfeat;

@test
fn m4_single_module_runtime_batch() {
    let mut b = h::ExitBatch::new();
    b.add(
        "Reflect::annotated all 7 ItemKinds, TypeInfo, repeatable, @platform exclusion, CTFE",
        M"(@attribute(repeatable = true)
struct Reg {
    id: i32,
}

@Reg(id = 1)
@Reg(id = 2)
struct ConcreteRec {
    a: i32,
    b: i32,
}

@Reg(id = 3)
struct GenBox<T> {
    v: T,
}

@Reg(id = 4)
enum Color {
    Red,
    Blue,
}

@Reg(id = 5)
union RawBits {
    u: u32,
    f: f32,
}

@Reg(id = 6)
interface Runnable {
    fn go(self: &Self) i32;
}

@Reg(id = 7)
fn plain_fn() i32 {
    return 7;
}

@Reg(id = 8)
const MAGIC: i32 = 8;

@Reg(id = 9)
static mut GLOBAL_V: i32 = 9;

@platform(ios)
@Reg(id = 99)
struct OnlyOnIos {
    x: i32,
}

const CT_COUNT: usize = Reflect::annotated::<Reg>().len();
const CT_FIRST_ID: i32 = Reflect::annotated::<Reg>()[0].attr.id;

fn main() i32 {
    let items = Reflect::annotated::<Reg>();
    if CT_COUNT != 9 || CT_FIRST_ID != 1 {
        return 1;
    }
    if items.len() != 9 {
        return 2;
    }
    // Verify canonical source order + repeatable preservation + ItemKind + TypeInfo.
    if items[0].attr.id != 1 || items[0].name != "ConcreteRec" || items[0].kind != ItemKind::Struct {
        return 3;
    }
    if items[1].attr.id != 2 || items[1].name != "ConcreteRec" || items[1].kind != ItemKind::Struct {
        return 4;
    }
    switch items[0].type_info {
        Some(ti) => {
            if ti.name != "ConcreteRec" || ti.fields.len() != 2 {
                return 5;
            }
        },
        None => {
            return 6;
        },
    }
    // Generic struct has type_info == None.
    if items[2].attr.id != 3 || items[2].name != "GenBox" || items[2].kind != ItemKind::Struct || items[2].type_info.is_some() {
        return 7;
    }
    // Enum has Some(TypeInfo).
    if items[3].attr.id != 4 || items[3].name != "Color" || items[3].kind != ItemKind::Enum {
        return 8;
    }
    switch items[3].type_info {
        Some(ti) => {
            if ti.name != "Color" || ti.variants.len() != 2 {
                return 9;
            }
        },
        None => {
            return 10;
        },
    }
    // Union has Some(TypeInfo).
    if items[4].attr.id != 5 || items[4].name != "RawBits" || items[4].kind != ItemKind::Union || !items[4].type_info.is_some() {
        return 11;
    }
    // Interface, Fn, Const, Static have type_info == None.
    if items[5].attr.id != 6 || items[5].name != "Runnable" || items[5].kind != ItemKind::Interface || items[5].type_info.is_some() {
        return 12;
    }
    if items[6].attr.id != 7 || items[6].name != "plain_fn" || items[6].kind != ItemKind::Fn || items[6].type_info.is_some() {
        return 13;
    }
    if items[7].attr.id != 8 || items[7].name != "MAGIC" || items[7].kind != ItemKind::Const || items[7].type_info.is_some() {
        return 14;
    }
    if items[8].attr.id != 9 || items[8].name != "GLOBAL_V" || items[8].kind != ItemKind::Static || items[8].type_info.is_some() {
        return 15;
    }
    return 0;
}
)",
        0,
    );
    b.add(
        "Reflect::annotated_fns single-module dispatch, unreferenced private fn liveness, CTFE call",
        M"(@attribute(targets = [Fn])
struct Route {
    path: str<'static>,
    weight: i32,
}

fn private_helper(v: i32) i32 {
    return v * 3;
}

@Route(path = "/a", weight = 10)
fn handle_a(x: i32) i32 {
    return private_helper(x) + 1;
}

@Route(path = "/b", weight = 20)
pub fn handle_b(x: i32) i32 {
    return x + 2;
}

@platform(ios)
@Route(path = "/ios", weight = 99)
fn handle_ios(x: i32) i32 {
    return x + 99;
}

const CT_RES: i32 = Reflect::annotated_fns::<Route, fn(i32) i32>()[0].func(4);

fn main() i32 {
    let routes = Reflect::annotated_fns::<Route, fn(i32) i32>();
    if routes.len() != 2 {
        return 1;
    }
    if CT_RES != 13 {
        return 2;
    }
    if routes[0].attr.path != "/a" || routes[0].name != "handle_a" || routes[0].attr.weight != 10 {
        return 3;
    }
    if routes[1].attr.path != "/b" || routes[1].name != "handle_b" || routes[1].attr.weight != 20 {
        return 4;
    }
    let ra = routes[0].func(5); // 5 * 3 + 1 = 16
    let rb = routes[1].func(5); // 5 + 2 = 7
    if ra != 16 || rb != 7 {
        return 5;
    }
    return 0;
}
)",
        0,
    );
    b.run();
}

@test
fn m4_multi_module_discovery_native_c_lint_cache() {
    let p = cli::proj_new();
    p.mkfile("build.toml", M"(bin = "m4demo"
root = "src/main.spc"
)");
    p.mkfile(
        "src/attrs.spc",
        M"(@attribute(targets = [Fn])
pub struct Route {
    pub path: str<'static>,
}

@attribute(targets = [Struct])
pub struct Entity {
    pub table: str<'static>,
}
)",
    );
    p.mkfile(
        "src/alpha.spc",
        M"(import attrs as *;

fn alpha_internal(x: i32) i32 {
    return x + 100;
}

@Route(path = "/alpha")
fn alpha_handler(x: i32) i32 {
    return alpha_internal(x);
}

@Entity(table = "alpha_tbl")
struct AlphaEntity {
    pub id: i32,
}
)",
    );
    p.mkfile(
        "src/middle.spc",
        M"(import attrs as *;

@Route(path = "/middle")
fn middle_handler(x: i32) i32 {
    return x + 200;
}
)",
    );
    p.mkfile(
        "src/zeta.spc",
        M"(import attrs as *;

@Route(path = "/zeta")
fn zeta_handler(x: i32) i32 {
    return x + 300;
}
)",
    );
    // Import in reverse alphabetical order to prove canonical `(module.path, offset)` order.
    p.mkfile(
        "src/main.spc",
        M"(import attrs as *;
import zeta;
import middle;
import alpha;

fn main() i32 {
    let routes = Reflect::annotated_fns::<Route, fn(i32) i32>();
    for i in 0..routes.len() {
        let r = routes[i];
        let v = r.func(1);
        print("{}:{}:{}={}\n", r.module, r.name, r.attr.path, v);
    }
    let ents = Reflect::annotated::<Entity>();
    for i in 0..ents.len() {
        let e = ents[i];
        print("E:{}:{}:{}\n", e.module, e.name, e.attr.table);
    }
    return 0;
}
)",
    );

    let want = "alpha:alpha_handler:/alpha=101\nmiddle:middle_handler:/middle=201\nzeta:zeta_handler:/zeta=301\nE:alpha:AlphaEntity:alpha_tbl\n";

    // 1. Native LIR build with --jobs=1.
    let nb1 = p.native_build("--jobs=1", "src/main.spc");
    assert(nb1.ok(), "native --jobs=1 build succeeds");
    let nr1 = p.run_bin_env("");
    assert(nr1.ok(), "native --jobs=1 binary exits 0");
    assert(nr1.text() == want, "native --jobs=1 canonical order and dispatch match");

    // 2. Native LIR build with --jobs=4 (determinism).
    let nb4 = p.native_build("--jobs=4", "src/main.spc");
    assert(nb4.ok(), "native --jobs=4 build succeeds");
    let nr4 = p.run_bin_env("");
    assert(nr4.ok(), "native --jobs=4 binary exits 0");
    assert(nr4.text() == want, "native --jobs=4 matches --jobs=1 exactly");

    // 3. C backend build (--emit-c always; cc_build + run when SC_TEST_CC is configured).
    let cb = cli::superc_in(p.dir(), "build --emit-c");
    assert(cb.ok(), "C emit build succeeds");
    if cli::has_cc() {
        let cc = p.cc_build("");
        assert(cc.ok(), "C compilation and link succeed");
        let cr = p.run_bin_env("");
        assert(cr.ok(), "C backend binary exits 0");
        assert(cr.text() == want, "C backend matches native backend output");
    }

    // 4. Unused-item lint exemption: private @Route handlers & @Entity struct must not warn.
    // Absolute path so the wasm guest (`wasmtime --dir=/`, no host cwd) opens the directory too.
    let lr = cli::superc_in(p.dir(), format("lint \"{}/src\"", p.dir()).as_str());
    assert(lr.ok(), "lint exits 0 on M4 project");
    assert(!lr.out_has("unused"), "annotated private handlers and entities produce zero unused warnings");

    // 5. Incremental TU cache invalidation: edit zeta.spc to change path and add a second handler.
    p.mkfile(
        "src/zeta.spc",
        M"(import attrs as *;

@Route(path = "/zeta_v2")
fn zeta_handler(x: i32) i32 {
    return x + 350;
}

@Route(path = "/zeta_extra")
fn zeta_extra(x: i32) i32 {
    return x + 400;
}
)",
    );
    let want2 = "alpha:alpha_handler:/alpha=101\nmiddle:middle_handler:/middle=201\nzeta:zeta_handler:/zeta_v2=351\nzeta:zeta_extra:/zeta_extra=401\nE:alpha:AlphaEntity:alpha_tbl\n";
    let nb_inc = p.native_build("", "src/main.spc");
    assert(nb_inc.ok(), "incremental rebuild after adding route succeeds");
    let nr_inc = p.run_bin_env("");
    assert(nr_inc.ok(), "incremental binary exits 0");
    assert(nr_inc.text() == want2, "incremental TU cache invalidated and picked up updated routes");
}

@test
fn m4_diagnostics() {
    h::expect_err_msg(
        "annotated_fns rejects mismatched handler parameter type",
        M"(@attribute(targets = [Fn])
struct Route { path: str<'static> }

@Route(path = "/bad")
fn bad_handler(x: i64) i32 {
    return x as i32;
}

fn main() i32 {
    let _ = Reflect::annotated_fns::<Route, fn(i32) i32>();
    return 0;
}
)",
        "does not match expected signature",
    );
    h::expect_err_msg(
        "annotated_fns rejects generic annotated function",
        M"(@attribute(targets = [Fn])
struct Route { path: str<'static> }

@Route(path = "/gen")
fn gen_handler<T>(x: T) T {
    return x;
}

fn main() i32 {
    let _ = Reflect::annotated_fns::<Route, fn(i32) i32>();
    return 0;
}
)",
        "cannot be discovered by 'Reflect::annotated_fns'",
    );
    h::expect_err_msg(
        "annotated_fns rejects non-fn second type argument",
        M"(@attribute(targets = [Fn])
struct Route { path: str<'static> }

fn main() i32 {
    let _ = Reflect::annotated_fns::<Route, i32>();
    return 0;
}
)",
        "second type argument must be a function pointer type",
    );
    h::expect_err_msg(
        "annotated rejects non-@attribute schema type",
        M"(struct Plain { x: i32 }

fn main() i32 {
    let _ = Reflect::annotated::<Plain>();
    return 0;
}
)",
        "is not a custom attribute",
    );
    h::expect_err_msg(
        "annotated rejects value arguments",
        M"(@attribute
struct Tag {}

fn main() i32 {
    let _ = Reflect::annotated::<Tag>(1);
    return 0;
}
)",
        "takes one type argument",
    );
}

@test
fn m4_lsp_docs() {
    let src = M"(@attribute
struct Tag {}

fn main() i32 {
    let _ = Reflect::annotated::<Tag>();
    return 0;
}
)";
    let mut c = h::compile_ast(src, h::STAGE_TYPECHECK);
    assert(c.errors == 0, "LSP M4 sample compiles");
    let uidx = c.pkg.modules.len() - 1;
    let a = replace(&mut c.ast, ast::Ast::new(0));
    let _ = replace(c.pkg.modules[uidx].ast.get_mut(), a);
    let needle = "Reflect::";
    let pos = src.find(needle);
    assert(pos >= 0, "found Reflect:: site");
    let off = (pos as usize + needle.len()) as u32;
    let items = lfeat::complete_member(&c.pkg, uidx, off);
    let mut saw_ann = false;
    let mut saw_ann_fns = false;
    for i in 0..items.len() {
        let lbl = items.at(i).label.as_str();
        if lbl == "annotated" {
            saw_ann = true;
        }
        if lbl == "annotated_fns" {
            saw_ann_fns = true;
        }
    }
    assert(saw_ann && saw_ann_fns, "LSP Reflect:: completions include annotated and annotated_fns");
}
