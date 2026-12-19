// Typed custom attributes (`@attribute(...)`, `@Attr(...)`), `Reflect::type_id/has_attr/attr/attrs`,
// `Reflect::fn_has_attr/fn_attr/fn_attrs`, `inline for` binder custom attribute queries,
// `TypeInfo`/`FieldInfo`/`VariantInfo`/`MethodInfo` `.attrs`/`.attr()`, diagnostics, formatter,
// LSP features, and `api dump/diff` semver rules.
import tests::harness as h;
import fmt::builder as fbld;
import driver::api_diff as api;
import lsp::features as lfeat;
import module::loader as loader;

fn m1_end_to_end(b: &mut h::ExitBatch) {
    b.add(
        "M1 schemas, named/bool/default/CTFE args, generics, repeatable, Reflect::*, binders, TypeInfo",
        M"(const fn doubled(x: usize) usize {
    return x * 2;
}

@attribute(targets = [Struct])
struct Table {
    name: str<'static>,
    schema: str<'static>,
    version: u32,
}

@attribute(targets = [Field])
struct PrimaryKey {}

@attribute(targets = [Field])
struct Validate {
    required: bool,
    max_length: usize,
}

@attribute(targets = [Field, Method, Fn], repeatable = true)
struct Tag {
    key: str<'static>,
    priority: i32,
}

@attribute(targets = [Field])
struct Input<T> {
    label: str<'static>,
    max_items: usize,
}

@attribute(targets = [Variant])
struct HttpStatus {
    code: i32,
}

@Table(name = "users", schema = "public")
struct User {
    @PrimaryKey
    @Tag(key = "id", priority = 1)
    @Tag(key = "indexed", priority = 2)
    pub id: i64,

    @Validate(required, max_length = doubled(128))
    pub email: str<'static>,

    @Input::<i32>(label = "age", max_items = 1)
    pub age: i32,
}

enum ApiError {
    @HttpStatus(code = 404)
    NotFound,
    @HttpStatus(code = 500)
    Internal,
}

@Tag(key = "handler", priority = 10)
@Tag(key = "public", priority = 20)
fn handle_user() i32 {
    return 42;
}

extend User {
    @Tag(key = "method_tag", priority = 7)
    pub fn greet(self: &User) i32 {
        return self.age;
    }
}

struct InputFieldsOnly {
    inline for f in Reflect::fields_of::<User>() {
        if f.has_attr::<Input<i32>>() {
            pub f.name: f.type,
        }
    }
}

const HAS_TABLE: bool = Reflect::has_attr::<User, Table>();
const TABLE_NAME: str<'static> = Reflect::attr::<User, Table>().unwrap().name;
const TABLE_VER: u32 = Reflect::attr::<User, Table>().unwrap().version;
const FN_HAS_TAG: bool = Reflect::fn_has_attr::<Tag>(handle_user);
const FN_TAG_N: usize = Reflect::fn_attrs::<Tag>(handle_user).len;
const TID_USER: u64 = Reflect::type_id::<User>();
const TID_TABLE: u64 = Reflect::type_id::<Table>();
const TI_NAME_CTFE: str<'static> = Reflect::type_info::<User>().attr::<Table>().unwrap().name;
const TI_PK_CTFE: bool = Reflect::type_info::<User>().field("id").unwrap().has_attr::<PrimaryKey>();
const TI_TAG1_CTFE: str<'static> = Reflect::type_info::<User>().field("id").unwrap().attr_at::<Tag>(1).unwrap().key;

fn check_has_table<T>() bool {
    if Reflect::has_attr::<T, Table>() {
        return true;
    }
    return false;
}

fn main() i32 {
    if !HAS_TABLE || TABLE_NAME != "users" || TABLE_VER != 0 {
        return 1;
    }
    if !FN_HAS_TAG || FN_TAG_N != 2 || TID_USER == TID_TABLE || TID_USER == 0 {
        return 2;
    }
    if TI_NAME_CTFE != "users" || !TI_PK_CTFE || TI_TAG1_CTFE != "indexed" {
        return 3;
    }
    if !check_has_table::<User>() || check_has_table::<ApiError>() {
        return 4;
    }
    let tbl = Reflect::attr::<User, Table>().unwrap();
    if tbl.name != "users" || tbl.schema != "public" || tbl.version != 0 {
        return 5;
    }
    if Reflect::attr::<ApiError, Table>().is_some() {
        return 6;
    }
    let ftags = Reflect::fn_attrs::<Tag>(handle_user);
    if ftags.len != 2 || ftags[0].key != "handler" || ftags[1].priority != 20 {
        return 7;
    }
    let u = User { id: 1, email: "a@b.c", age: 30 };
    let mut pk_n: i32 = 0;
    let mut max_l: usize = 0;
    let mut id_tags: usize = 0;
    let mut inp_lbl: str<'static> = "";
    inline for f in Reflect::fields(&u) {
        if f.has_attr::<PrimaryKey>() {
            pk_n += 1;
            let _pk = f.attr::<PrimaryKey>().unwrap();
            id_tags = f.attrs::<Tag>().len;
        }
        if f.has_attr::<Validate>() {
            let v = f.attr::<Validate>().unwrap();
            if !v.required {
                return 8;
            }
            max_l = v.max_length;
        }
        if f.has_attr::<Input<i32>>() {
            inp_lbl = f.attr::<Input<i32>>().unwrap().label;
        }
    }
    if pk_n != 1 || max_l != 256 || id_tags != 2 || inp_lbl != "age" {
        return 9;
    }
    let e = ApiError::NotFound;
    let mut code: i32 = 0;
    inline for v in Reflect::variants(&e) {
        if v.is_active && v.has_attr::<HttpStatus>() {
            code = v.attr::<HttpStatus>().unwrap().code;
        }
    }
    if code != 404 {
        return 10;
    }
    let ti = Reflect::type_info::<User>();
    if !ti.has_attr::<Table>() || ti.attr::<Table>().unwrap().name != "users" {
        return 11;
    }
    let fid = ti.field("id").unwrap();
    if !fid.has_attr::<PrimaryKey>() || fid.attr_count::<Tag>() != 2
        || fid.attr_at::<Tag>(1).unwrap().key != "indexed" {
        return 12;
    }
    let mg = ti.method("greet").unwrap();
    if !mg.has_attr::<Tag>() || mg.attr::<Tag>().unwrap().priority != 7 {
        return 13;
    }
    let ev = Reflect::type_info::<ApiError>().variant("Internal").unwrap();
    if !ev.has_attr::<HttpStatus>() || ev.attr::<HttpStatus>().unwrap().code != 500 {
        return 14;
    }
    let only = InputFieldsOnly { age: 99 };
    if only.age != 99 || Reflect::type_info::<InputFieldsOnly>().fields.len != 1 {
        return 15;
    }
    return 0;
}
)",
        0,
    );
}

fn m1_all_targets_and_bare_schema(b: &mut h::ExitBatch) {
    b.add(
        "M1 default @attribute (All targets) on struct, enum, union, interface, extend, const, static, fn",
        M"(@attribute
struct Note {
    label: str<'static>,
}

@Note(label = "s")
struct S {
    @Note(label = "f")
    pub x: i32,
}

@Note(label = "e")
enum E {
    @Note(label = "v")
    A,
}

@Note(label = "u")
union U {
    pub a: i32,
    pub b: f32,
}

@Note(label = "i")
interface I {
    fn ping(self: &Self) i32;
}

@Note(label = "ext")
extend S as I {
    @Note(label = "m")
    fn ping(self: &Self) i32 {
        return self.x;
    }
}

@Note(label = "c")
const C: i32 = 1;

@Note(label = "st")
static mut ST: i32 = 2;

@Note(label = "fn")
fn f() i32 {
    return C + unsafe ST;
}

fn main() i32 {
    if Reflect::attr::<S, Note>().unwrap().label != "s" {
        return 1;
    }
    if Reflect::attr::<E, Note>().unwrap().label != "e" {
        return 2;
    }
    if Reflect::attr::<U, Note>().unwrap().label != "u" {
        return 3;
    }
    if Reflect::fn_attr::<Note>(f).unwrap().label != "fn" {
        return 4;
    }
    return 0;
}
)",
        0,
    );
}

@test
fn m1_runtime_batch() {
    let mut b = h::ExitBatch::new();
    m1_end_to_end(&mut b);
    m1_all_targets_and_bare_schema(&mut b);
    b.run();
}

@test
fn m1_parser_and_typechecker_diagnostics() {
    // @attribute placement rules
    h::expect_err_msg("@attribute on fn rejected", "@attribute\nfn foo() {}\n", "@attribute");
    h::expect_err_msg("@attribute on enum rejected", "@attribute\nenum Foo { A }\n", "@attribute");
    h::expect_err_msg("@attribute on union rejected", "@attribute\nunion Foo { a: i32 }\n", "@attribute");
    h::expect_err_msg("@attribute on lowercase struct rejected", "@attribute\nstruct bad { x: i32 }\n", "uppercase");
    h::expect_err_msg(
        "@attribute unknown target rejected",
        "@attribute(targets = [Bogus])\nstruct Good { x: i32 }\n",
        "unknown '@attribute' target",
    );

    // Non-Copy attribute struct rejected
    h::expect_err_msg(
        "non-Copy @attribute struct rejected",
        "@attribute\nstruct Owned { s: String }\nfn main() i32 { return 0; }\n",
        "Copy",
    );

    // Using non-@attribute struct as custom attribute rejected
    h::expect_err_msg(
        "plain struct cannot be used as custom attribute",
        "struct Plain { x: i32 }\n@Plain(x = 1)\nstruct S { a: i32 }\nfn main() i32 { return 0; }\n",
        "@attribute",
    );

    // Target mismatch rejected
    h::expect_err_msg(
        "target mismatch rejected",
        "@attribute(targets = [Struct])\nstruct OnlyStruct {}\nstruct S { @OnlyStruct a: i32 }\nfn main() i32 { return 0; }\n",
        "cannot be applied to a field",
    );

    // Duplicate non-repeatable custom attribute rejected
    h::expect_err_msg(
        "duplicate non-repeatable custom attribute rejected",
        "@attribute(targets = [Struct])\nstruct Once { x: i32 }\n@Once(x = 1)\n@Once(x = 2)\nstruct S { a: i32 }\nfn main() i32 { return 0; }\n",
        "duplicate attribute '@Once'",
    );

    // Non-const argument expression rejected (reading static mut)
    h::expect_err_msg(
        "non-const custom attribute argument rejected",
        "static mut G: i32 = 1;\nfn runtime_val() i32 { return unsafe G; }\n@attribute\nstruct Dyn { x: i32 }\n@Dyn(x = runtime_val())\nstruct S { a: i32 }\nfn main() i32 { return 0; }\n",
        "compile-time constant",
    );

    // Trapping constant argument rejected cleanly
    h::expect_err_msg(
        "trapping custom attribute argument rejected",
        "@attribute\nstruct Div { x: i32 }\n@Div(x = 1 / 0)\nstruct S { a: i32 }\nfn main() i32 { return 0; }\n",
        "division by zero",
    );

    // Reflect::has_attr with non-@attribute type rejected
    h::expect_err_msg(
        "Reflect::has_attr with non-@attribute rejected",
        "struct Plain { x: i32 }\nstruct S { a: i32 }\nfn main() i32 { let _ = Reflect::has_attr::<S, Plain>(); return 0; }\n",
        "@attribute",
    );

    // Reflect::fn_has_attr with non-function rejected
    h::expect_err_msg(
        "Reflect::fn_has_attr with non-fn rejected",
        "@attribute\nstruct Tag {}\nfn main() i32 { let x: i32 = 1; let _ = Reflect::fn_has_attr::<Tag>(x); return 0; }\n",
        "function declaration",
    );
}

@test
fn m1_formatter_idempotence() {
    let src = M"(@attribute(targets = [Field])
struct Validate {
    required: bool,
    max_length: usize,
}

@attribute(targets = [Field])
struct Input<T> {
    label: str<'static>,
}

struct User {
    @Validate(
        required,
        max_length = 255,
    )
    pub email: str<'static>,
    @Input::<i32>(label = "age")
    pub age: i32,
}
)";
    let p1 = h::parse_ast_for_fmt(src);
    let mut f1 = String::new();
    let _ = fbld::format_program(&p1.ast, src, 100, &mut f1);
    let p2 = h::parse_ast_for_fmt(&f1);
    let mut f2 = String::new();
    let _ = fbld::format_program(&p2.ast, &f1, 100, &mut f2);
    assert(f1.as_str() == f2.as_str(), "formatter is idempotent on custom attributes");
    assert(f1.as_str().contains("@attribute(targets = [Field])"), "keeps @attribute schema");
    assert(f1.as_str().contains("@Validate("), "keeps multi-line custom attribute");
    assert(f1.as_str().contains("max_length = 255,"), "keeps multi-line custom attribute body");
    assert(f1.as_str().contains("@Input::<i32>(label = \"age\")"), "keeps generic custom attribute");
}

@test
fn m1_api_diff_attribute_schema_rules() {
    let old_src = M"(@attribute(targets = [Struct, Field], repeatable = true)
pub struct Tag {
    pub key: str<'static>,
}
)";
    let narrow_tgt = M"(@attribute(targets = [Struct], repeatable = true)
pub struct Tag {
    pub key: str<'static>,
}
)";
    let widen_tgt = M"(@attribute(targets = [Struct, Field, Fn], repeatable = true)
pub struct Tag {
    pub key: str<'static>,
}
)";
    let narrow_rep = M"(@attribute(targets = [Struct, Field], repeatable = false)
pub struct Tag {
    pub key: str<'static>,
}
)";
    let removed_marker = M"(pub struct Tag {
    pub key: str<'static>,
}
)";

    let p_old = loader::package_from_source(old_src, "", 0);
    let s_old = api::extract_package(&p_old);
    // JSON round-trip
    let dumped = api::snapshot_to_json(&s_old);
    let parsed = api::snapshot_from_json(&dumped).unwrap();
    assert(parsed.structs.len() == 1, "round-trip struct count");
    assert(parsed.structs.at(0).is_attribute, "round-trip is_attribute");
    assert(parsed.structs.at(0).attr_repeatable, "round-trip attr_repeatable");
    assert(parsed.structs.at(0).attr_targets == (1 | 8), "round-trip attr_targets");

    let p_nt = loader::package_from_source(narrow_tgt, "", 0);
    let s_nt = api::extract_package(&p_nt);
    let r_nt = api::diff_snapshots(&parsed, &s_nt);
    assert(r_nt.bump == api::BUMP_MAJOR, "narrowing @attribute targets is MAJOR");

    let p_wt = loader::package_from_source(widen_tgt, "", 0);
    let s_wt = api::extract_package(&p_wt);
    let r_wt = api::diff_snapshots(&parsed, &s_wt);
    assert(r_wt.bump == api::BUMP_MINOR, "widening @attribute targets is MINOR");

    let p_nr = loader::package_from_source(narrow_rep, "", 0);
    let s_nr = api::extract_package(&p_nr);
    let r_nr = api::diff_snapshots(&parsed, &s_nr);
    assert(r_nr.bump == api::BUMP_MAJOR, "repeatable true->false is MAJOR");

    let p_rm = loader::package_from_source(removed_marker, "", 0);
    let s_rm = api::extract_package(&p_rm);
    let r_rm = api::diff_snapshots(&parsed, &s_rm);
    assert(r_rm.bump == api::BUMP_MAJOR, "removing @attribute marker is MAJOR");
}

@test
fn m1_lsp_docs_and_completions() {
    let h_attr = lfeat::attribute_hover("@attribute(targets = [Struct])", 3);
    assert(h_attr.is_some(), "LSP hover documents @attribute");
    assert(h_attr.unwrap().as_str().contains("custom attribute"), "hover mentions custom attribute");

    let schema_args = lfeat::complete_attribute_schema_args();
    let mut has_targets = false;
    let mut has_field = false;
    for i in 0..schema_args.len() {
        if schema_args.at(i).label.as_str() == "targets" {
            has_targets = true;
        }
        if schema_args.at(i).label.as_str() == "Field" {
            has_field = true;
        }
    }
    assert(has_targets && has_field, "LSP completes @attribute schema arguments and targets");

    // In-process Package check for complete_custom_attributes
    let src = "@attribute\nstruct MyTag { x: i32 }\nstruct Plain { y: i32 }\nfn main() i32 { return 0; }\n";
    let p = loader::package_from_source(src, "", 0);
    let uidx = p.modules.len() - 1;
    let mut out = Vector::<lfeat::CompItem>::new();
    lfeat::complete_custom_attributes(&p, uidx, &mut out);
    let mut saw_my = false;
    let mut saw_plain = false;
    for i in 0..out.len() {
        if out.at(i).label.as_str() == "MyTag" {
            saw_my = true;
        }
        if out.at(i).label.as_str() == "Plain" {
            saw_plain = true;
        }
    }
    assert(saw_my && !saw_plain, "LSP @ completion suggests @attribute structs and excludes plain structs");
}
