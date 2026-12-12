// Tests for `@caller_location` / `Caller` and `--diagnostics-json[=PATH]`.
import tests::cli_harness as cli;

@test
fn caller_location_direct_propagated_generic_and_explicit() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(@caller_location
fn leaf(tag: i32, loc: Caller) (i32, u32) {
    return (tag, loc.line);
}

@caller_location
fn wrap(tag: i32, loc: Caller) (i32, u32) {
    return leaf(tag);
}

@caller_location
fn gen_loc<T>(x: T, loc: Caller) (T, u32) {
    return (x, loc.line);
}

struct Boxed {
    val: i32,
}

extend Boxed {
    @caller_location
    fn check(self: &Boxed, loc: Caller) u32 {
        return loc.line;
    }
}

fn main() i32 {
    let (t1, l1) = leaf(1);
    if t1 != 1 || l1 != 28 {
        return 1;
    }
    let (t2, l2) = wrap(2);
    if t2 != 2 || l2 != 32 {
        return 2;
    }
    let (t3, l3) = gen_loc(77);
    if t3 != 77 || l3 != 36 {
        return 3;
    }
    let b = Boxed { val: 5 };
    let l4 = b.check();
    if l4 != 41 {
        return 4;
    }
    let explicit = Caller::new("custom.spc", 999, 7);
    let (_, l5) = leaf(5, explicit);
    if l5 != 999 {
        return 5;
    }
    return 0;
}
)",
    );
    let b = p.native_build("", "main.spc");
    assert(b.ok(), "caller_location program builds");
    assert_eq(p.run_bin(), 0);

    // Format round-trip keeps `@caller_location` intact.
    let fmt_r = cli::superc_in(p.dir(), "fmt --check main.spc");
    assert(fmt_r.ok(), "fmt accepts @caller_location");
}

@test
fn caller_location_rejects_missing_caller_param_and_diagnostics_json_emits_jsonl() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile(
        "src/main.spc",
        M"(@caller_location
fn bad(x: i32) i32 {
    return x;
}

fn main() i32 {
    return bad(1);
}
)",
    );
    let root = p.dir();
    let r = cli::superc_in(root, "lint --diagnostics-json");
    assert(r.exit != 0, "invalid @caller_location fails lint");
    assert(r.out_shows("\"schema_version\":1"), "JSONL includes schema_version");
    assert(r.out_shows("\"severity\":\"error\""), "JSONL includes severity");
    assert(r.out_shows("\"code_name\":\"caller_location_needs_caller_param\""), "JSONL includes stable code_name");
    assert(r.out_shows("\"line\":2"), "JSONL includes exact line");

    // Writing to a file via `--diagnostics-json=PATH`.
    let r2 = cli::superc_in(root, "lint --diagnostics-json=diags.jsonl");
    assert(r2.exit != 0, "invalid @caller_location fails with file sink");
    let dp = format("{}/diags.jsonl", root);
    let content = cli::read_text(&dp);
    assert(
        content.as_str().contains("\"code_name\":\"caller_location_needs_caller_param\""),
        "file sink contains JSONL record",
    );
}
