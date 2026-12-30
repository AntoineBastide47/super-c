// Compile-fail tests verifying that non-disjoint writes in `parallel for` are rejected.
import tests::cli_harness as cli;

fn expect_build_fail(src: str, want: str, msg: str) {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", src);
    let r = cli::superc_in(p.dir(), "build");
    assert(!r.ok() && r.out_has(want), msg);
}

fn expect_build_fail_all(src: str, want1: str, want2: str, want3: str, msg: str) {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", src);
    let r = cli::superc_in(p.dir(), "build");
    assert(!r.ok() && r.out_has(want1) && r.out_has(want2) && r.out_has(want3), msg);
}

@test
fn parfor_rejects_non_disjoint_writes() {
    if cli::on_wasm() {
        return;
    }

    // 1. Constant index write (`out[0] = i`) races across all iterations.
    expect_build_fail_all(
        M"(import std::parallel::disjoint;
fn main() i32 {
    let mut out = Vector::<i64>::new();
    for _ in 0..16 { out.push(0); }
    parallel for i in 0..16usize {
        out[0] = i as i64;
    }
    return 0;
}
)",
        "cannot prove writes to 'out' in 'parallel for' are disjoint across iterations",
        "index does not depend on the parallel loop variable",
        "does not satisfy bound 'Sync'",
        "constant index out[0] must report disjoint error and Sync bound error",
    );

    // 2. Non-injective division index (`out[i / 2] = i`) races across adjacent iterations.
    expect_build_fail_all(
        M"(import std::parallel::disjoint;
fn main() i32 {
    let mut out = Vector::<i64>::new();
    for _ in 0..16 { out.push(0); }
    parallel for i in 0..16usize {
        out[i / 2] = i as i64;
    }
    return 0;
}
)",
        "cannot prove writes to 'out' in 'parallel for' are disjoint across iterations",
        "index is not a provably injective expression of the parallel loop variable",
        "does not satisfy bound 'Sync'",
        "division index out[i / 2] must report disjoint error and Sync bound error",
    );

    // 3. Cross-iteration overlap (`out[i + 1] = out[i]`) has offset spread 1 >= stride 1.
    expect_build_fail_all(
        M"(import std::parallel::disjoint;
fn main() i32 {
    let mut out = Vector::<i64>::new();
    for _ in 0..32 { out.push(1); }
    parallel for i in 0..16usize {
        out[i + 1] = out[i];
    }
    return 0;
}
)",
        "cannot prove writes to 'out' in 'parallel for' are disjoint across iterations",
        "access offsets overlap across adjacent iterations of the parallel loop",
        "does not satisfy bound 'Sync'",
        "overlapping affine out[i + 1] = out[i] must report disjoint error and Sync bound error",
    );

    // 4. Overlapping tile (`W = 5 > S = 4`).
    expect_build_fail_all(
        M"(import std::parallel::disjoint;
fn main() i32 {
    let mut out = Vector::<i64>::new();
    for _ in 0..64 { out.push(0); }
    parallel for i in 0..8usize {
        for j in 0..5usize {
            out[i * 4 + j] = i as i64;
        }
    }
    return 0;
}
)",
        "cannot prove writes to 'out' in 'parallel for' are disjoint across iterations",
        "inner tile span exceeds the outer iteration stride",
        "does not satisfy bound 'Sync'",
        "overlapping tile W > S must report disjoint error and Sync bound error",
    );

    // 5. Unchecked `Vector<usize>` used as scatter index instead of `Distinct<usize>`.
    expect_build_fail(
        M"(import std::parallel::disjoint;
fn main() i32 {
    let mut out = Vector::<i64>::new();
    let mut idx = Vector::<usize>::new();
    for i in 0..16usize {
        out.push(0);
        idx.push(i);
    }
    parallel for i in 0..16usize {
        out[idx[i]] = i as i64;
    }
    return 0;
}
)",
        "expected '&Distinct<usize>', found '&Vector<usize, Global>'",
        "plain Vector<usize> scatter index must be rejected without Distinct<usize>",
    );

    // 6. Unchecked `Vector<(usize, usize)>` used as range loop instead of `DisjointRanges<usize>`.
    expect_build_fail(
        M"(import std::parallel::disjoint;
fn main() i32 {
    let mut out = Vector::<i64>::new();
    for _ in 0..16 { out.push(0); }
    let mut ranges = Vector::<(usize, usize)>::new();
    ranges.push((0, 8));
    ranges.push((8, 16));
    parallel for i in 0..ranges.len() {
        let (lo, hi) = ranges[i];
        for j in lo..hi {
            out[j] = i as i64;
        }
    }
    return 0;
}
)",
        "expected '&DisjointRanges<usize>', found '&Vector<(usize, usize), Global>'",
        "plain Vector<(usize, usize)> range loop must be rejected without DisjointRanges<usize>",
    );

    // 7. Live shared alias `let r = &out;` during disjoint write must fail borrowck.
    expect_build_fail(
        M"(import std::parallel::disjoint;
fn main() i32 {
    let mut out = Vector::<i64>::new();
    for _ in 0..16 { out.push(1); }
    let r = &out;
    parallel for i in 0..16usize {
        out[i] = r[i] + 1;
    }
    return 0;
}
)",
        "cannot borrow this value as mutable while it is already borrowed as immutable",
        "aliasing shared borrow during disjoint parallel for write must be rejected",
    );
}
