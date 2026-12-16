// CLI tests for native memory/performance diagnostics:
// - `--layout-report[=PATH]` / `SC_LAYOUT_REPORT`: `pahole`-style JSONL struct layout report
//   (size, align, pad_bytes, holes, 64B/128B cache lines & crossings) with zero effect on emitted bytes.
// - `-fbranch-hint-check` / `SC_BRANCH_HINTS`: runtime `likely()`/`unlikely()` accuracy verifier.
import tests::cli_harness as cli;

@test
fn layout_report_jsonl_and_byte_identity() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(@ordered
struct Holed {
    a: u8,
    b: u64,
    c: u8,
}

struct Reordered {
    a: u8,
    b: u64,
    c: u8,
}

@ordered
struct WideLine {
    head: [u8; 60],
    cross64: u64,
    pad: [u8; 56],
    cross128: u64,
}

fn main() i32 {
    let h = Holed { a: 1, b: 2, c: 3 };
    let r = Reordered { a: 1, b: 2, c: 3 };
    let w = WideLine { head: [0; 60], cross64: 4, pad: [0; 56], cross128: 5 };
    return (h.a as i32) - (r.a as i32) + (w.cross64 as i32 - 4);
}
)",
    );

    let rep_path = format("{}/layout.jsonl", p.dir());
    let bin_path = format("{}/bin{}", p.dir(), unsafe str::from_cstr(cli::binext()));

    let r1 = p.native_build("--profile=debug", "main.spc");
    assert(r1.ok(), "plain build succeeds");
    let b1 = cli::read_text(&bin_path);

    let r2 = p.native_build(format("--profile=debug --layout-report={}", rep_path.as_str()).as_str(), "main.spc");
    assert(r2.ok(), "layout-report build succeeds");
    let b2 = cli::read_text(&bin_path);

    // Verify emitted binaries are byte-identical.
    assert(b1.len() > 0 && b1.len() == b2.len(), "layout-report does not change binary size");
    for i in 0..b1.len() {
        assert(b1.as_str().byte_at(i) == b2.as_str().byte_at(i), "layout-report does not change emitted bytes");
    }

    // Verify JSONL contents for Holed (24B, 14B pad, 2 holes), Reordered (16B, 6B pad), WideLine (crossings).
    let txt = cli::read_text(&rep_path);
    assert(
        txt.as_str().contains("\"name\":\"Holed\"") && txt.as_str().contains("\"size\":24,\"align\":8,\"pad_bytes\":14"),
        "Holed size/align/pad_bytes reported",
    );
    assert(
        txt.as_str().contains("\"holes\":[{\"offset\":1,\"size\":7},{\"offset\":17,\"size\":7}]"),
        "Holed internal and tail holes reported",
    );
    assert(
        txt.as_str().contains("\"name\":\"Reordered\"") && txt.as_str().contains(
            "\"size\":16,\"align\":8,\"pad_bytes\":6",
        ),
        "Reordered size/align/pad_bytes reported",
    );
    assert(
        txt.as_str().contains("\"name\":\"WideLine\"") && txt.as_str().contains("\"crosses_64\":") && txt.as_str().contains(
            "\"cache_lines_64\":3",
        ) && txt.as_str().contains("\"cache_lines_128\":2"),
        "WideLine cache lines and crossings reported",
    );
}

@test
fn branch_hint_check_reports_accurate_and_inverted_hints() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(fn work(n: i32) i32 {
    let mut acc: i32 = 0;
    for i in 0..n {
        if likely(i >= 0) {
            acc += 1;
        }
        if unlikely(i < n) {
            acc += 2;
        }
    }
    return acc;
}

fn main() i32 {
    let r = work(100);
    assert(r == 300, "work result");
    return 0;
}
)",
    );

    let r_build = p.native_build("-fbranch-hint-check", "main.spc");
    assert(r_build.ok(), "native build with -fbranch-hint-check succeeds");

    let out_path = format("{}/hints.jsonl", p.dir());
    let env_str = format("SC_BRANCH_HINTS={}", out_path.as_str());
    let r_run = p.run_bin_env(&env_str);
    assert(r_run.ok(), "instrumented binary runs and exits 0");

    let txt = cli::read_text(&out_path);
    assert(
        txt.as_str().contains(
            "\"hint\":\"unlikely\",\"correct\":0,\"miss\":100,\"total\":100,\"accuracy_pct\":0.0,\"inverted\":true",
        ),
        "inverted unlikely hint detected",
    );
    assert(
        txt.as_str().contains(
            "\"hint\":\"likely\",\"correct\":100,\"miss\":0,\"total\":100,\"accuracy_pct\":100.0,\"inverted\":false",
        ),
        "accurate likely hint verified",
    );
    // Sorted by descending miss count: the inverted unlikely hint appears before the accurate likely hint.
    let pos_inv = txt.as_str().find("\"inverted\":true");
    let pos_ok = txt.as_str().find("\"inverted\":false");
    assert(pos_inv >= 0 && pos_ok >= 0 && pos_inv < pos_ok, "worst mispredicted hint sorted first");
}
