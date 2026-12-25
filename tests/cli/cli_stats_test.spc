// The compiler's diagnostic-counter env switches print to stderr during a build: SC_BCE_STATS (per-owner
// bounds-check tallies), SC_INLINE_STATS (inliner decisions), and SC_CEMIT_STATS (per-stage timings).
// A program with a bounds-checked loop and an inlinable helper exercises all three.
import tests::cli_harness as cli;

const PROG: str = "fn add(a: i32, b: i32) i32 {\n    return a + b;\n}\nfn main() i32 {\n    let mut v = Vector::<i32>::new();\n    for i in 0..32 {\n        v.push(i);\n    }\n    let mut t = 0;\n    for i in 0..v.len() {\n        t = add(t, v[i]);\n    }\n    return t - 496;\n}\n";

// A void callee has no return slot while its call keeps one void destination: the inliner accepts
// that shape, so `main`'s one call splices in.
@test
fn inline_splices_a_void_callee() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile(
        "src/main.spc",
        "fn bump(p: &mut i32) {\n    *p = *p + 1;\n}\nfn main() i32 {\n    let mut x = 1;\n    bump(&mut x);\n    return x - 2;\n}\n",
    );
    let root = p.dir();
    let r = cli::superc_env_in(root, "SC_INLINE_STATS", "1", "build --emit-c");
    assert(r.ok(), "the build succeeds");
    assert(r.out_has("inline considered 1 inlined 1 "), "the void call is inlined");
}

// One build with every report switch on. SC_BUILD_STATS names a sink for one JSON object per engine build:
// every phase of the partition, the objects, and the cache switches ("-" is stderr, which the harness
// captures). SC_BCE_STATS, SC_INLINE_STATS, SC_CEMIT_STATS, and SC_BORROW_STATS print their own lines.
@test
fn stats_switches_report_in_one_build() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", PROG);
    let root = p.dir();
    let r = cli::superc_env_in(
        root,
        "SC_BUILD_STATS",
        "- SC_BCE_STATS=1 SC_INLINE_STATS=1 SC_CEMIT_STATS=1 SC_BORROW_STATS=1",
        "build",
    );
    assert(r.ok(), "the build succeeds");
    assert(r.out_has("bce total"), "the bounds-check stats line is printed");
    assert(r.out_has("inline considered"), "the inliner stats line is printed");
    assert(r.out_has("cemit-stage write:"), "a cemit stage timing is printed");
    assert(r.out_shows("{\"v\":2,\"ok\":true,\"profile\":\"debug\""), "the record opens with its version and outcome");
    assert(r.out_has("\"ms\":{\"setup\":"), "the phase partition starts at the setup");
    assert(r.out_has(",\"stamp\":"), "the stamp check is a phase of its own after the setup");
    assert(r.out_has(",\"link\":"), "and ends at the link");
    assert(r.out_has(",\"total\":"), "the total is reported");
    assert(r.out_has("\"mem\":{\"on\":false"), "memory tracking is off without SC_BUILD_MEM");
    assert(r.out_has("\"emit_cache\":true"), "the cache switches are recorded");
    assert(
        r.out_has("\"units\":") && !r.out_has("\"units\":0,") && r.out_has("\"stale\":") && !r.out_has("\"stale\":0,"),
        "a cold build writes every object the link takes",
    );
    // SC_BORROW_STATS reads every slot after the stage, its retained scratch included.
    assert(r.out_has("borrow-probe"), "the probe report is printed");
    assert(r.out_has("retained scratch: forest "), "the report reads the slot's retained scratch");
    let t = r.text();
    assert(probe_calls(t, "publish") == 1, "the type publication is timed once");
    assert(probe_calls(t, "reach") == 1, "the prologue scans are timed once");
    assert(probe_calls(t, "setup") > 1, "each module's checker setup is timed");
    assert(probe_calls(t, "keep") > 1, "every kept copy is timed");
    assert(probe_calls(t, "tail") > 1, "the tail-call conversion is timed");
}

// Builds and non-std lints lower only the std bodies they reach (`Package::bc_lazy`): an empty program
// lowers a small part of what `SC_PROVE_FULL_STD=1` lowers, which checks every std body.
@test
fn a_build_lowers_only_the_std_bodies_it_reaches() {
    // The wasm guest has no stable cwd: the lint of the working directory runs on native and Windows only.
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", "fn main() i32 {\n    return 0;\n}\n");
    let root = p.dir();
    let b = cli::superc_env_in(root, "SC_BORROW_STATS", "1", "build");
    assert(b.ok(), "the build succeeds");
    let l = cli::superc_env_in(root, "SC_BORROW_STATS", "1", "lint");
    assert(l.ok(), "the lint succeeds");
    let f = cli::superc_env_in(root, "SC_BORROW_STATS", "1 SC_PROVE_FULL_STD=1", "lint");
    assert(f.ok(), "the full-std lint succeeds");
    let built = probe_calls(b.text(), "lower");
    let linted = probe_calls(l.text(), "lower");
    let full = probe_calls(f.text(), "lower");
    assert(built != 0 && built * 4 < full, "the build lowers a small part of the std bodies");
    assert(linted != 0 && linted * 4 < full, "a non-std lint also lowers only reached std bodies");
}

// The calls column of the borrow probe's row `name` in output `t`; 0 when the row is absent.
const fn probe_calls(t: str, name: str) u64 {
    for ln in t.lines() {
        let s = ln.trim();
        if !s.starts_with(name) || !s.slice(name.len(), s.len()).starts_with(" ") {
            continue;
        }
        let mut k = 0;
        for w in s.split(" ") {
            if w.len() == 0 {
                continue;
            }
            if k == 2 {
                return w.parse_u64().unwrap_or(0);
            }
            k += 1;
        }
    }
    return 0;
}

// SC_BUILD_MEM turns the runtime allocation tracker on for the build: the record then carries the
// allocation calls, requested bytes, live bytes and the per-phase survivors at every memory boundary.
@test
fn build_mem_records_allocation_counters() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", PROG);
    let root = p.dir();
    // The child environment is a space-separated NAME=VALUE list, so the value carries the second switch.
    let r = cli::superc_env_in(root, "SC_BUILD_STATS", "- SC_BUILD_MEM=1", "build");
    assert(r.ok(), "the build succeeds");
    assert(r.out_shows("\"mem\":{\"on\":true"), "memory tracking is on");
    assert(r.out_has("{\"at\":\"frontend\",\"rss_mib\":"), "the frontend boundary is sampled");
    assert(r.out_has("{\"at\":\"build\",\"rss_mib\":"), "and the build-complete boundary");
    assert(!r.out_has("\"alloc_n\":0,"), "every boundary saw allocation calls");
    assert(
        r.out_has("\"survivors\":[{\"from\":\"frontend\""),
        "survivors are attributed to the phase that allocated them",
    );
}

// A method whose signature computes a width (`V<{N + 1}>`) gives a speculative instance no new width:
// the instance graph would otherwise chain V<3>, V<4>, ... until its walk budget stops it. The called
// width is still defined.
@test
fn computed_width_signature_does_not_chain() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile(
        "src/main.spc",
        "struct V<const N: usize> {\n    pub e: [i32; N],\n}\nextend<const N: usize> V<N> {\n    fn grow(self: V<N>, s: i32) V<{N + 1}> {\n        let mut r = V::<{N + 1}> { e: [s; N + 1] };\n        for i in 0..N {\n            unsafe {\n                r.e[i] = self.e[i];\n            }\n        }\n        return r;\n    }\n}\nfn main() i32 {\n    let v = V::<2> { e: [1, 2] };\n    let w = v.grow(3);\n    return w.e[0] + w.e[1] + w.e[2] - 6;\n}\n",
    );
    let root = p.dir();
    let r = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", "run");
    assert(r.ok(), "the program builds and returns 0");
    assert(r.out_has("cemit-stage collect:"), "the collect line is printed");
    assert(!r.out_has("budget exhausted"), "the instance graph closes within its budget");
}

// SC_VEC_REPORT prints why each loop the vectorizer leaves stays scalar, once, with the reason of the round
// that refused it: the 64-bit unsigned quotients (no lane division) are reported though a later round
// interleaves scalar copies of the loop; the sum, which vectorizes, is not.
@test
fn vector_report_names_each_scalar_loop_once() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile(
        "src/main.spc",
        "@noinline\nfn d11(c: []mut u64, a: []u64) {\n    for i in 0..c.len() {\n        c[i] = a[i] / (c[i] | 1);\n    }\n}\n@noinline\nfn sum(a: []i32) i32 {\n    let mut s: i32 = 0;\n    for x in a {\n        s = s.wrapping_add(x);\n    }\n    return s;\n}\nfn main() i32 {\n    let mut a = Vector::<u64>::new();\n    let mut c = Vector::<u64>::new();\n    let mut b = Vector::<i32>::new();\n    for i in 0..64 {\n        a.push(i as u64);\n        c.push(0);\n        b.push(i);\n    }\n    d11(c.index_range_mut(0..64), a[0..64]);\n    return sum(b[0..64]) - 2016 + (c[3] as i32) - 3;\n}\n",
    );
    let root = p.dir();
    let r = cli::superc_env_in(root, "SC_VEC_REPORT", "1", "build -O3");
    assert(r.ok(), "the build succeeds");
    let needle = ":3:5: not vectorized: an instruction it does not widen (`udiv`)";
    let out = r.text();
    let first = out.find(needle);
    assert(first >= 0, "the quotients' loop is reported");
    let rest = out.slice(first as usize + needle.len(), out.len());
    assert(rest.find(needle) < 0, "the quotients' loop is reported once");
    assert(!r.out_has(":10:5: not vectorized"), "the sum's loop is not");
}
