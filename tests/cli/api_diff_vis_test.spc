// Tests for `pub(read)` fields, `sealed interface`, and contract-aware `super-c api dump` / `diff`.
import tests::cli_harness as cli;

@test
fn pub_read_fields_allow_read_and_invariant_but_block_external_write_mut_construct_move() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile(
        "src/counter.spc",
        M"(pub struct Counter
    invariant self.count >= 0
{
    pub(read) count: i32,
    pub(read) label: String,
}

extend Counter {
    pub fn new(n: i32) Counter {
        let v = if n < 0 { 0 } else { n };
        return Counter { count: v, label: String::from_str("ok") };
    }

    pub fn inc(self: &mut Counter) {
        if self.count < 1000000 {
            self.count = self.count + 1;
        }
    }
}
)",
    );
    // Valid external read + &read + method mutation + fmt check.
    p.mkfile(
        "src/main.spc",
        M"(import counter as c;

fn main() i32 {
    let mut x = c::Counter::new(5);
    let r: &i32 = &x.count;
    if *r != 5 || x.label.as_str() != "ok" {
        return 1;
    }
    x.inc();
    if x.count != 6 {
        return 2;
    }
    return 0;
}
)",
    );
    let root = p.dir();
    let ok = cli::superc_in(root, "run");
    assert(ok.ok(), "valid pub(read) external reads and internal writes run cleanly");

    let fmt_run = cli::superc_in(root, "fmt src/counter.spc");
    assert(fmt_run.ok(), "fmt formats pub(read) fields");
    let fmt_ok = cli::superc_in(root, "fmt --check src/counter.spc");
    assert(fmt_ok.ok(), "fmt --check is idempotent on pub(read) fields");
    let cpath = format("{}/src/counter.spc", root);
    let csrc = cli::read_text(&cpath);
    assert(csrc.as_str().contains("pub(read) count: i32"), "fmt preserves pub(read)");

    // External direct write must fail.
    p.mkfile(
        "src/main.spc",
        M"(import counter as c;
fn main() i32 {
    let mut x = c::Counter::new(1);
    x.count = 99;
    return x.count;
}
)",
    );
    let w = cli::superc_in(root, "lint");
    assert(w.exit != 0, "external assignment to pub(read) field rejected");

    // External &mut borrow must fail.
    p.mkfile(
        "src/main.spc",
        M"(import counter as c;
fn main() i32 {
    let mut x = c::Counter::new(1);
    let p = &mut x.count;
    *p = 2;
    return x.count;
}
)",
    );
    let m = cli::superc_in(root, "lint");
    assert(m.exit != 0, "external &mut of pub(read) field rejected");

    // External struct literal construction must fail.
    p.mkfile(
        "src/main.spc",
        M"(import counter as c;
fn main() i32 {
    let x = c::Counter { count: 1, label: String::from_str("bad") };
    return x.count;
}
)",
    );
    let cstr = cli::superc_in(root, "lint");
    assert(cstr.exit != 0, "external struct literal with pub(read) field rejected");
    assert(cstr.out_shows("cannot initialize 'pub(read)' field"), "reports pub(read) construction error");

    // External move out of non-Copy pub(read) field must fail.
    p.mkfile(
        "src/main.spc",
        M"(import counter as c;
fn take(s: String) usize {
    return s.len();
}
fn main() i32 {
    let x = c::Counter::new(1);
    let _n = take(x.label);
    return 0;
}
)",
    );
    let mv = cli::superc_in(root, "lint");
    assert(mv.exit != 0, "external move out of non-Copy pub(read) field rejected");
}

@test
fn sealed_interface_allows_same_package_and_blocks_cross_package() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"main.spc\"\n");
    p.mkfile(
        "vendor/proto/proto.spc",
        M"(pub sealed interface Codec {
    fn tag(self: &Self) i32;
}

pub struct BuiltinCodec {}

extend BuiltinCodec as Codec {
    pub fn tag(self: &BuiltinCodec) i32 {
        return 7;
    }
}
)",
    );
    // Same-package impl works and contextual identifier `sealed` still works.
    p.mkfile(
        "main.spc",
        M"(import vendor::proto::proto as proto;

fn main() i32 {
    let sealed = 7;
    let b = proto::BuiltinCodec {};
    if b.tag() != sealed {
        return 1;
    }
    return 0;
}
)",
    );
    let root = p.dir();
    let ok = cli::superc_in(root, "run");
    assert(ok.ok(), "same-package sealed impl and local var named sealed work");

    let fmt_ok = cli::superc_in(root, "fmt --check vendor/proto/proto.spc");
    assert(fmt_ok.ok(), "fmt accepts pub sealed interface");

    // Cross-package impl of sealed interface must fail.
    p.mkfile(
        "main.spc",
        M"(import vendor::proto::proto as proto;

struct Rogue {}

extend Rogue as proto::Codec {
    pub fn tag(self: &Rogue) i32 {
        return 99;
    }
}

fn main() i32 {
    let r = Rogue {};
    return r.tag();
}
)",
    );
    let bad = cli::superc_in(root, "lint");
    assert(bad.exit != 0, "cross-package impl of sealed interface rejected");
    assert(bad.out_shows("cannot implement sealed interface outside its declaring package"), "reports sealed error");
}

@test
fn api_dump_and_diff_detect_contracts_pub_read_and_sealed_semver() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile(
        "v1.spc",
        M"(pub struct Config {
    pub timeout: i32,
    pub(read) id: i32,
}

pub sealed interface Driver {
    fn id(self: &Self) i32;
}

pub fn divide(a: i32, b: i32) i32
    requires b != 0
    ensures |r| r == a / b
{
    return a / b;
}
)",
    );
    // Minor-only evolution: widen pub(read)->pub, add required method to SEALED interface,
    // weaken requires (none), add ensures, add new public fn.
    p.mkfile(
        "v2_minor.spc",
        M"(pub struct Config {
    pub timeout: i32,
    pub id: i32,
}

pub sealed interface Driver {
    fn id(self: &Self) i32;
    fn name(self: &Self) str;
}

pub fn divide(a: i32, b: i32) i32
    ensures |r| r == a / b
    ensures |r| r >= -2147483647
{
    if b == 0 {
        return 0;
    }
    return a / b;
}

pub fn extra() i32 {
    return 1;
}
)",
    );
    // Major breaking evolution: strengthen requires, remove ensures, narrow pub -> pub(read).
    p.mkfile(
        "v2_major.spc",
        M"(pub struct Config {
    pub(read) timeout: i32,
    pub(read) id: i32,
}

pub sealed interface Driver {
    fn id(self: &Self) i32;
}

pub fn divide(a: i32, b: i32) i32
    requires b > 0
{
    return a / b;
}
)",
    );
    let root = p.dir();
    let dump = cli::superc_in(root, "api dump v1.spc -o v1.json");
    assert(dump.ok(), "api dump writes v1.json");

    let diff_minor = cli::superc_in(root, "api diff v1.json v2_minor.spc --json --fail-on-breaking");
    assert(diff_minor.ok(), "minor-only diff passes --fail-on-breaking");
    assert(diff_minor.out_shows("\"required_bump\":\"minor\""), "classifies minor bump");
    assert(diff_minor.out_shows("widened from pub(read) to pub"), "detects pub(read)->pub widening");
    assert(diff_minor.out_shows("precondition removed"), "detects weakened requires");
    assert(diff_minor.out_shows("postcondition added"), "detects strengthened ensures");

    let diff_major = cli::superc_in(root, "api diff v1.json v2_major.spc --json --fail-on-breaking");
    assert_eq(diff_major.exit, 1);
    assert(diff_major.out_shows("\"required_bump\":\"major\""), "classifies major bump");
    assert(diff_major.out_shows("narrowed from pub to pub(read)"), "detects pub->pub(read) narrowing");
    assert(diff_major.out_shows("precondition added or strengthened"), "detects strengthened requires");
    assert(diff_major.out_shows("postcondition removed or weakened"), "detects weakened ensures");
}

@test
fn api_dump_jobs_flag_and_src_layout() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/a.spc", "pub fn alpha(x: i32) i32 {\n    return x + 1;\n}\n");
    p.mkfile("src/b.spc", "pub struct Beta {\n    pub val: i32,\n}\n");
    p.mkfile(
        "src/main.spc",
        M"(import a;
import b;

pub fn entry(x: i32) b::Beta {
    return b::Beta { val: a::alpha(x) };
}

fn main() i32 {
    return entry(0).val;
}
)",
    );
    let root = p.dir();
    let d1 = cli::superc_in(root, "api dump --jobs=1");
    let d4 = cli::superc_env_in(root, "SC_JOBSERVER", "none", "api dump --jobs=4");
    assert(d1.ok(), "api dump --jobs=1 succeeds on src/ manifest project");
    assert(d4.ok(), "api dump --jobs=4 succeeds on src/ manifest project");
    assert(d1.text() == d4.text(), "api dump --jobs=4 matches --jobs=1 output");
    assert(d1.out_shows("alpha"), "snapshot contains src/a.spc public fn");
    assert(d1.out_shows("Beta"), "snapshot contains src/b.spc public struct");
    assert_eq(cli::superc_in(root, "api dump --jobs=0").exit, 1);
}
