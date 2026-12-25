// Static complexity (Big-O + full symbolic expression) linked with native runtime block-count
// profiling (`super-c hotspot [<file>] [--static] [--profile-file=P] [--top=N] [--std] [--json]`).
import tests::cli_harness as cli;

const SAMPLE_SRC: str = M"(fn const_loop(x: i64) i64 {
    let mut s: i64 = x;
    for i in 0..8 {
        s += i;
    }
    return s;
}

fn halving_loop(mut n: i64) i64 {
    let mut c: i64 = 0;
    while n > 1 {
        n = n >> 1;
        c += 1;
    }
    return c;
}

fn binary_search_like(n: i64) i64 {
    let mut lo: i64 = 0;
    let mut hi: i64 = n;
    let mut steps: i64 = 0;
    while lo < hi {
        let mid = lo + ((hi - lo) >> 1);
        if mid * mid < n {
            lo = mid + 1;
        } else {
            hi = mid;
        }
        steps += 1;
    }
    return steps;
}

fn linear_scan(n: i64) i64 {
    let mut acc: i64 = 0;
    for i in 0..n {
        acc += i * 3 + 1;
    }
    return acc;
}

fn quad_caller(n: i64) i64 {
    let mut total: i64 = 0;
    for i in 0..n {
        total += linear_scan(n) + i;
    }
    return total;
}

fn nlogn_caller(n: i64) i64 {
    let mut total: i64 = 0;
    for i in 0..n {
        total += halving_loop(n) + i;
    }
    return total;
}

fn nested_cubic(n: i64) i64 {
    let mut s: i64 = 0;
    for i in 0..n {
        for j in 0..n {
            for k in 0..n {
                s += i + j + k;
            }
        }
    }
    return s;
}

fn fib_branch(n: i64) i64 {
    if n <= 1 {
        return n;
    }
    return fib_branch(n - 1) + fib_branch(n - 2);
}

fn main(argv: Vector<str>) i32 {
    let n: i64 = if argv.len() > 1 {
        argv[1].parse_i64().unwrap_or(40)
    } else {
        40
    };
    let a = const_loop(5);
    let b = binary_search_like(4096);
    let c = nlogn_caller(n);
    let d = quad_caller(n);
    let e = nested_cubic(4);
    let f = fib_branch(10);
    println("sum={}", a + b + c + d + e + f);
    return 0;
}
)";

@test
fn hotspot_static_complexity_and_linking() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"main.spc\"\n");
    p.mkfile("main.spc", SAMPLE_SRC);
    let root = p.dir();

    // Text static report (manifest mode; defaults to release / -O3 with post-opt LIR).
    let rt = cli::superc_in(root, "hotspot --static");
    assert(rt.ok(), "hotspot --static succeeds");
    assert(rt.out_has("hotspot [release, -O3, post-opt LIR] static"), "static mode release header");
    assert(rt.out_has("Hot Call Chains:"), "prints hot call chains section");
    assert(rt.out_has("Alerts"), "prints alerts section");
    assert(rt.out_has("[exponential-recursion]"), "flags branching recursion");
    assert(rt.out_has("[amplified-call]"), "flags loop-amplified callee");

    // `--verbose` prints full polynomial expressions alongside Big-O.
    let rv = cli::superc_in(root, "hotspot --static --verbose");
    assert(rv.ok(), "hotspot --static --verbose succeeds");
    assert(rv.out_has("self=O(2^n) ["), "verbose mode shows raw polynomial expression");

    // Structured JSON static report: verify every complexity class + full expression + call links.
    let rj = cli::superc_in(root, "hotspot --static --json");
    assert(rj.ok(), "hotspot --static --json succeeds");
    assert(rj.out_has("\"schema_version\":1,\"mode\":\"static\""), "json static schema");
    assert(
        rj.out_has("\"profile\":\"release\",\"opt_level\":3,\"post_opt\":true"),
        "json records release post-opt metadata",
    );
    assert(rj.out_has("\"name\":\"const_loop\""), "const_loop present");
    assert(rj.out_has("\"self_big_o\":\"O(1)\""), "const_loop is O(1)");
    assert(rj.out_has("\"name\":\"halving_loop\""), "halving_loop present");
    assert(rj.out_has("\"name\":\"binary_search_like\""), "binary_search_like present");
    assert(rj.out_has("\"self_big_o\":\"O(log n)\""), "log n classification");
    assert(rj.out_has("log(n)"), "full expression carries log(n)");
    assert(rj.out_has("\"name\":\"linear_scan\""), "linear_scan present");
    assert(rj.out_has("\"name\":\"quad_caller\""), "quad_caller present");
    assert(rj.out_has("\"incl_big_o\":\"O(n^2)\""), "quad_caller inclusive O(n^2)");
    assert(rj.out_has("*n^2 +"), "full expression shows n^2 and lower-order terms");
    assert(rj.out_has("\"name\":\"nlogn_caller\""), "nlogn_caller present");
    assert(rj.out_has("\"incl_big_o\":\"O(n log n)\""), "nlogn_caller inclusive O(n log n)");
    assert(rj.out_has("*n*log(n)"), "full expression shows n*log(n)");
    assert(rj.out_has("\"name\":\"nested_cubic\""), "nested_cubic present");
    assert(rj.out_has("\"self_big_o\":\"O(n^3)\""), "nested_cubic is O(n^3)");
    assert(rj.out_has("\"name\":\"fib_branch\""), "fib_branch present");
    assert(rj.out_has("\"self_big_o\":\"O(2^n)\""), "fib_branch is O(2^n)");
    assert(rj.out_has("\"recursion\":\"branching\""), "fib_branch recursion kind");
    assert(rj.out_has("\"amplified_big_o\":\"O(n^2)\""), "callee edge shows O(n^2) amplification");

    // `--top=2` bounds the returned hotspot list; `--top=0 --json` returns all visible functions;
    // `--sort=incl` ranks by inclusive complexity; `--std` includes std functions.
    let rtop = cli::superc_in(root, "hotspot --static --top=2 --json");
    assert(rtop.ok(), "hotspot --top=2 succeeds");
    assert(rtop.out_has("\"rank\":2"), "top=2 includes rank 2");
    assert(!rtop.out_has("\"rank\":3"), "top=2 omits rank 3");

    let rall = cli::superc_in(root, "hotspot --static --top=0 --json");
    assert(rall.ok(), "hotspot --top=0 --json succeeds");
    assert(rall.out_has("\"rank\":1"), "top=0 --json returns non-empty hotspot list");
    assert(rall.out_has("\"name\":\"const_loop\""), "top=0 --json includes every visible function");

    let rsort = cli::superc_in(root, "hotspot --static --sort=incl --top=3 --json");
    assert(rsort.ok(), "hotspot --sort=incl succeeds");
    assert(rsort.out_has("\"rank\":1"), "sort=incl returns ranked results");

    let rstd = cli::superc_in(root, "hotspot --static --std --top=5 --json");
    assert(rstd.ok(), "hotspot --std succeeds");
    assert(rstd.out_has("\"include_std\":true"), "include_std flag set");
}

@test
fn hotspot_live_runtime_profile_and_arg_forwarding() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"main.spc\"\n");
    p.mkfile("main.spc", SAMPLE_SRC);
    let root = p.dir();

    // Live exact block-count static+runtime JSON run in manifest mode (child prints `sum=...` to
    // stdout, which must NOT leak into JSON stdout!).
    let rj = cli::superc_in(root, "hotspot --block-counts --json -- 60");
    assert(rj.ok(), "live hotspot --block-counts --json succeeds");
    assert(rj.out_has("\"mode\":\"static+runtime\",\"profile_source\":\"live\""), "live static+runtime mode");
    assert(rj.out_has("\"profile_mode\":\"block-counts\""), "block-counts profile mode");
    assert(!rj.out_has("sum="), "child stdout does not corrupt --json output");
    assert(rj.out_has("\"name\":\"main\""), "main present");
    assert(rj.out_has("\"runtime_incl_pct\":100.0"), "main accounts for 100% inclusive user work");
    assert(rj.out_has("\"name\":\"fib_branch\""), "fib_branch present");
    assert(rj.out_has("\"runtime_calls\":177"), "exact 177 runtime calls for fib_branch(10)");
    assert(rj.out_has("\"name\":\"quad_caller\""), "quad_caller present");
    assert(rj.out_has("\"incl_big_o\":\"O(n^2)\""), "quad_caller keeps static O(n^2)");

    // Live `--block-counts --sort=calls` ranks `fib_branch` (177 calls) #1.
    let rcalls = cli::superc_in(root, "hotspot --block-counts --sort=calls --top=1 --json -- 25");
    assert(rcalls.ok(), "live hotspot --block-counts --sort=calls succeeds");
    assert(rcalls.out_has("\"rank\":1,\"name\":\"fib_branch\""), "sort=calls puts fib_branch (177 calls) at rank 1");

    // Single-file mode with live block-count text output (default release profile).
    let rs = cli::superc_in(root, "hotspot main.spc --block-counts -- 25");
    assert(rs.ok(), "single-file live block-counts hotspot succeeds");
    assert(rs.out_has("hotspot [release, -O3, post-opt LIR] live"), "live text release header");
    assert(rs.out_has("Hot Call Chains:"), "live hot call chains");
    assert(rs.out_has("-> linear_scan @"), "links quad_caller to linear_scan");
    assert(rs.out_has("hot block @ L"), "reports hottest block line");
}

@test
fn hotspot_native_sampling_profiler() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"sampler_app\"\nroot = \"main.spc\"\n");
    p.mkfile(
        "main.spc",
        M"(@noinline
fn cpu_kernel(iters: i64) i64 {
    let mut x: i64 = 1;
    for i in 0..iters {
        x = x.wrapping_mul(6364136223846793005i64).wrapping_add(i);
        x = x ^ (x >> 17);
    }
    return x;
}

@noinline
fn driver_loop(iters: i64) i64 {
    let mut s: i64 = 0;
    for _ in 0..20 {
        s = s.wrapping_add(cpu_kernel(iters));
    }
    return s;
}

@noinline
fn cold_helper(x: i64) i64 {
    return x + 1;
}

fn main(argv: Vector<str>) i32 {
    let iters: i64 = if argv.len() > 1 {
        argv[1].parse_i64().unwrap_or(25000000)
    } else {
        25000000
    };
    let r = driver_loop(iters) + cold_helper(7);
    println("done={}", r & 1);
    return 0;
}
)",
    );
    let root = p.dir();

    // Default live mode uses native statistical sampling (zero external tools).
    let rt = cli::superc_in(root, "hotspot --top=5 -- 25000000");
    assert(rt.ok(), "default native sampling hotspot succeeds");
    assert(rt.out_shows("hotspot [release, -O3, post-opt LIR] sample"), "sample text release header");
    assert(rt.out_shows("@ 999 Hz"), "default 999 Hz sampling frequency");
    assert(rt.out_shows("cpu_kernel"), "identifies hot leaf function cpu_kernel");
    assert(rt.out_shows("driver_loop"), "attributes inclusive samples through clone-suffix caller driver_loop");
    assert(rt.out_shows("hot pc @ +0x"), "reports hottest machine PC offset");

    // Explicit `--sample=1000 --json`: child stdout must not leak, cpu_kernel ranks #1 by Self%.
    let rj = cli::superc_in(root, "hotspot --sample=1000 --json -- 25000000");
    assert(rj.ok(), "hotspot --sample=1000 --json succeeds");
    assert(rj.out_shows("\"mode\":\"static+runtime\",\"profile_source\":\"live\""), "live runtime json");
    assert(rj.out_shows("\"profile_mode\":\"sample\",\"sample_hz\":1000"), "sample mode + 1000 Hz metadata");
    assert(!rj.out_has("\"total_samples\":0"), "collected non-zero CPU samples");
    assert(!rj.out_has("done="), "child stdout does not corrupt --json output");
    assert(rj.out_shows("\"rank\":1,\"name\":\"cpu_kernel\""), "cpu_kernel ranks #1 by real self CPU samples");
    assert(rj.out_shows("\"external_hotspots\":["), "json carries external_hotspots array");

    // Offline `--profile-file` auto-detects `SC_SAMPLE_PROFILE 1` files with `SYM` records.
    p.mkfile(
        "offline.sprof",
        "SC_SAMPLE_PROFILE 1\nHZ 500\nSLIDE 0\nTOTAL 10\nSYM 100010 100000 main__cpu_kernel\nSYM 100050 100040 main__driver_loop.cp1\nSYM 7fff0010 7fff0000 malloc\nSTACK 8 100010 100050\nSTACK 2 7fff0010 100050\n",
    );
    let ro = cli::superc_in(root, "hotspot --profile-file=offline.sprof --json");
    assert(ro.ok(), "hotspot --profile-file on sample profile succeeds");
    assert(
        ro.out_has("\"profile_source\":\"file\",\"profile_mode\":\"sample\",\"sample_hz\":500,\"total_samples\":10"),
        "parses offline sample header",
    );
    assert(ro.out_has("\"rank\":1,\"name\":\"cpu_kernel\""), "cpu_kernel ranks #1 from offline sample file");
    assert(
        ro.out_has("\"runtime_self_ops\":8,\"runtime_incl_ops\":8,\"runtime_self_pct\":80.0"),
        "80% self samples for cpu_kernel",
    );
    assert(ro.out_has("\"name\":\"driver_loop\""), "driver_loop matched through .cp1 suffix");
    assert(
        ro.out_has("\"name\":\"malloc\",\"self_samples\":2,\"incl_samples\":2,\"self_pct\":20.0"),
        "tracks external libc hotspots",
    );
}

@test
fn hotspot_reads_existing_profile_file() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile(
        "prog.spc",
        M"(fn hot_work(n: i64) i64 {
    let mut s: i64 = 0;
    for i in 0..n {
        s += i;
    }
    return s;
}

fn main() i32 {
    return if hot_work(10) > 0 { 0 } else { 1 };
}
)",
    );
    p.mkfile("sample.prof", "__sc_user_main\t1 1 1 1\nprog__hot_work\t5 500 495 495 5\n");
    let root = p.dir();

    let r = cli::superc_in(root, "hotspot prog.spc --profile-file=sample.prof --json");
    assert(r.ok(), "hotspot --profile-file succeeds");
    assert(r.out_has("\"mode\":\"static+runtime\",\"profile_source\":\"file\""), "file profile source");
    assert(r.out_has("\"name\":\"hot_work\""), "hot_work present");
    assert(r.out_has("\"runtime_calls\":5"), "reads exact call count from profile file");
}

@test
fn hotspot_rewrite_suggestions_order_coeff_and_soundness() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile(
        "rewrites.spc",
        M"(static mut GLOBAL_SIDE: i64 = 0;

fn pure_linear(n: i64) i64 {
    let mut s: i64 = 0;
    for i in 0..n {
        s += i;
    }
    return s;
}

const fn pure_const_helper(x: i64) i64 {
    return x * x + 7;
}

fn impure_linear(n: i64) i64 {
    let mut s: i64 = 0;
    for i in 0..n {
        s += i;
        unsafe {
            GLOBAL_SIDE += 1;
        }
    }
    return s;
}

// Order reduction (exact): pure_linear(n) is loop-invariant -> hoist O(n^2) -> O(n).
fn order_hoist(n: i64) i64 {
    let mut tot: i64 = 0;
    for i in 0..n {
        tot += pure_linear(n) + i;
    }
    return tot;
}

// Coefficient reduction (exact): pure_const_helper(k) is loop-invariant O(1) -> hoist.
fn coeff_hoist_const_call(n: i64, k: i64) i64 {
    let mut tot: i64 = 0;
    for i in 0..n {
        tot += pure_const_helper(k) + i;
    }
    return tot;
}

// Order reduction (advisory): loop-variant pure_linear(i) must NOT be hoisted, should suggest index/lookup.
fn variant_linear_call(n: i64) i64 {
    let mut tot: i64 = 0;
    for i in 0..n {
        tot += pure_linear(i);
    }
    return tot;
}

// Soundness guard: impure_linear(n) writes static mut -> must NEVER suggest hoist-invariant-call.
fn impure_in_loop(n: i64) i64 {
    let mut tot: i64 = 0;
    for i in 0..n {
        tot += impure_linear(n);
    }
    return tot;
}

// Coefficient reduction (exact): Vector::push in counted RangeLoop without reserve.
fn unreserved_push(n: i64) i64 {
    let mut out = Vector::<i64>::new();
    for i in 0..n {
        out.push(i * 2);
    }
    return out.len() as i64;
}

// Soundness guard: Vector already preallocated via reserve -> must NOT suggest preallocate-loop.
fn reserved_push(n: i64) i64 {
    let mut out = Vector::<i64>::new();
    out.reserve(n as usize);
    for i in 0..n {
        out.push(i * 2);
    }
    return out.len() as i64;
}

// Coefficient reduction (exact): duplicate contains_key + get on same map and key in loop.
fn double_map_lookup(m: &Map<i64, i64>, n: i64) i64 {
    let mut tot: i64 = 0;
    for i in 0..n {
        let k = i;
        if m.contains_key(&k) {
            if let Some(v) = m.get(&k) {
                tot += *v;
            }
        }
    }
    return tot;
}

// Coefficient reduction (exact): loop-invariant division inside loop.
fn invariant_div(n: i64, a: i64, b: i64) i64 {
    let mut tot: i64 = 0;
    for i in 0..n {
        let q = a / b;
        tot += i + q;
    }
    return tot;
}

// Order reduction (exact): pure 1-arg linear recurrence -> matrix-exponentiation (O(2^n) -> O(log n)).
fn fib_pure(n: i64) i64 {
    if n <= 1 {
        return n;
    }
    return fib_pure(n - 1) + fib_pure(n - 2);
}

// Order reduction (advisory): multi-arg pure branching recursion -> memoize-recursion (O(2^n) -> O(n^2)).
fn choose_pure(n: i64, k: i64) i64 {
    if k <= 0 || k >= n {
        return 1;
    }
    return choose_pure(n - 1, k - 1) + choose_pure(n - 1, k);
}

fn main() i32 {
    let mut m = Map::<i64, i64>::new();
    m.insert(1, 10);
    let r = order_hoist(10) + coeff_hoist_const_call(10, 3) + variant_linear_call(10) + impure_in_loop(5) + unreserved_push(10) + reserved_push(10) + double_map_lookup(&m, 10) + invariant_div(10, 100, 7) + fib_pure(6) + choose_pure(5, 2);
    return if r > 0 { 0 } else { 1 };
}
)",
    );
    let root = p.dir();

    // JSON suggestions check at `--profile=debug` (-O0 pre-opt): verifies every pre-opt detector
    // (including trivial helper inlining & invariant div hoisting before LIR opts eliminate them).
    let rj = cli::superc_in(root, "hotspot rewrites.spc --static --profile=debug --json");
    assert(rj.ok(), "hotspot --static --profile=debug --json on rewrites succeeds");
    assert(rj.out_has("\"profile\":\"debug\",\"opt_level\":0,\"post_opt\":false"), "debug profile is pre-opt -O0");
    assert(rj.out_has("\"suggestions\":["), "json includes suggestions array");

    // 1. Order hoist (exact): order_hoist O(n^2) -> O(n).
    assert(
        rj.out_has(
            "\"kind\":\"hoist-invariant-call\",\"reduction\":\"order\",\"confidence\":\"exact\",\"function\":\"order_hoist\"",
        ),
        "exact order hoist for order_hoist",
    );
    assert(rj.out_has("\"before_big_o\":\"O(n^2)\",\"after_big_o\":\"O(n)\""), "reports O(n^2) -> O(n) delta");

    // 2. Coefficient hoist (exact): coeff_hoist_const_call O(n) -> O(n) lower coef.
    assert(
        rj.out_has(
            "\"kind\":\"hoist-invariant-call\",\"reduction\":\"coefficient\",\"confidence\":\"exact\",\"function\":\"coeff_hoist_const_call\"",
        ),
        "exact coefficient hoist for pure O(1) const fn",
    );

    // 3. Variant linear call: must NOT hoist, suggests index-linear-lookup instead.
    assert(
        !rj.out_has(
            "\"kind\":\"hoist-invariant-call\",\"reduction\":\"order\",\"confidence\":\"exact\",\"function\":\"variant_linear_call\"",
        ),
        "never hoists loop-variant call",
    );
    assert(
        rj.out_has(
            "\"kind\":\"index-linear-lookup\",\"reduction\":\"order\",\"confidence\":\"advisory\",\"function\":\"variant_linear_call\"",
        ),
        "advises indexed lookup for loop-variant O(n) call",
    );

    // 4. Soundness guard: impure_in_loop must NEVER emit hoist-invariant-call.
    assert(
        !rj.out_has(
            "\"kind\":\"hoist-invariant-call\",\"reduction\":\"order\",\"confidence\":\"exact\",\"function\":\"impure_in_loop\"",
        ),
        "never hoists impure static-mut call",
    );

    // 5. Preallocate-loop: fires on unreserved_push, must NOT fire on reserved_push.
    assert(
        rj.out_has(
            "\"kind\":\"preallocate-loop\",\"reduction\":\"coefficient\",\"confidence\":\"exact\",\"function\":\"unreserved_push\"",
        ),
        "suggests reserve before counted loop",
    );
    assert(rj.out_has("out.reserve(n)"), "reserve rewrite names exact container and bound");
    assert(
        !rj.out_has(
            "\"kind\":\"preallocate-loop\",\"reduction\":\"coefficient\",\"confidence\":\"exact\",\"function\":\"reserved_push\"",
        ),
        "does not suggest reserve when already reserved",
    );

    // 6. Double map lookup deduplication.
    assert(
        rj.out_has(
            "\"kind\":\"dedup-map-lookup\",\"reduction\":\"coefficient\",\"confidence\":\"exact\",\"function\":\"double_map_lookup\"",
        ),
        "detects duplicate contains_key + get in loop",
    );

    // 7. Loop-invariant division hoisting.
    assert(
        rj.out_has(
            "\"kind\":\"hoist-invariant-expr\",\"reduction\":\"coefficient\",\"confidence\":\"exact\",\"function\":\"invariant_div\"",
        ),
        "detects loop-invariant division inside loop",
    );

    // 8. Pure 1-arg linear recurrence -> exact O(log n) matrix exponentiation.
    assert(
        rj.out_has(
            "\"kind\":\"matrix-exponentiation\",\"reduction\":\"order\",\"confidence\":\"exact\",\"function\":\"fib_pure\"",
        ),
        "exact matrix exponentiation for pure 1-arg linear recurrence",
    );
    assert(rj.out_has("\"before_big_o\":\"O(2^n)\",\"after_big_o\":\"O(log n)\""), "reports O(2^n) -> O(log n) delta");

    // 9. Multi-arg pure branching recursion -> advisory memoization.
    assert(
        rj.out_has(
            "\"kind\":\"memoize-recursion\",\"reduction\":\"order\",\"confidence\":\"advisory\",\"function\":\"choose_pure\"",
        ),
        "suggests memoization for general pure branching recursion",
    );

    // `--suggest` prints only the rewrite suggestions section (no function table).
    let rs = cli::superc_in(root, "hotspot rewrites.spc --static --profile=debug --suggest");
    assert(rs.ok(), "hotspot --suggest succeeds");
    assert(rs.out_has("Rewrite Suggestions ("), "suggest mode prints suggestions header");
    assert(!rs.out_has("Hot Call Chains:"), "suggest mode omits full table/links");

    // Default release (-O3) post-opt LIR filtering: trivial O(1) helper (`pure_const_helper`)
    // and loop-invariant division (`invariant_div`) are eliminated by LIR inlining/LICM and must
    // NOT be suggested under default release, while genuine algorithmic/allocation rewrites remain.
    let rrel = cli::superc_in(root, "hotspot rewrites.spc --static --json");
    assert(rrel.ok(), "hotspot --static (default release) on rewrites succeeds");
    assert(
        rrel.out_has("\"profile\":\"release\",\"opt_level\":3,\"post_opt\":true"),
        "default release runs post-opt LIR",
    );
    assert(
        !rrel.out_has(
            "\"kind\":\"hoist-invariant-call\",\"reduction\":\"coefficient\",\"confidence\":\"exact\",\"function\":\"coeff_hoist_const_call\"",
        ),
        "post-opt release drops O(1) helper already inlined by lir::opt",
    );
    assert(
        !rrel.out_has(
            "\"kind\":\"hoist-invariant-expr\",\"reduction\":\"coefficient\",\"confidence\":\"exact\",\"function\":\"invariant_div\"",
        ),
        "post-opt release drops invariant div already hoisted/folded by lir::opt",
    );
    assert(
        rrel.out_has(
            "\"kind\":\"matrix-exponentiation\",\"reduction\":\"order\",\"confidence\":\"exact\",\"function\":\"fib_pure\"",
        ),
        "post-opt release keeps genuine O(2^n) -> O(log n) rewrite",
    );
    assert(
        rrel.out_has(
            "\"kind\":\"preallocate-loop\",\"reduction\":\"coefficient\",\"confidence\":\"exact\",\"function\":\"unreserved_push\"",
        ),
        "post-opt release keeps genuine container preallocation rewrite",
    );
}

@test
fn hotspot_mut_param_soundness_and_set_lookup() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile(
        "sound.spc",
        M"(// Soundness: `out` is `&mut String` mutated via `out.pop()` inside the loop -> must NEVER
// suggest hoisting `out.len()`.
fn trim_trailing(out: &mut String) i64 {
    let mut dropped: i64 = 0;
    while out.len() != 0 {
        let _ = out.pop();
        dropped += 1;
    }
    return dropped;
}

// Soundness: `seen.contains(&i)` is O(1) hash lookup on `Set<i64>` -> must NEVER suggest
// `index-linear-lookup` ("Index into a Set/Map").
fn check_set(seen: &Set<i64>, n: i64) i64 {
    let mut hits: i64 = 0;
    for i in 0..n {
        if seen.contains(&i) {
            hits += 1;
        }
    }
    return hits;
}

fn main() i32 {
    let mut s = String::from_str("hello");
    let mut seen = Set::<i64>::new();
    seen.insert(2);
    let r = trim_trailing(&mut s) + check_set(&seen, 10);
    return if r > 0 { 0 } else { 1 };
}
)",
    );
    let root = p.dir();
    let rj = cli::superc_in(root, "hotspot sound.spc --static --profile=debug --json");
    assert(rj.ok(), "hotspot on soundness fixture succeeds");
    assert(
        !rj.out_has(
            "\"kind\":\"hoist-invariant-call\",\"reduction\":\"coefficient\",\"confidence\":\"exact\",\"function\":\"trim_trailing\"",
        ),
        "never suggests hoisting out.len() when &mut param out is mutated in loop",
    );
    assert(
        !rj.out_has(
            "\"kind\":\"index-linear-lookup\",\"reduction\":\"order\",\"confidence\":\"advisory\",\"function\":\"check_set\"",
        ),
        "never suggests indexing an O(1) Set::contains lookup",
    );
}

@test
fn hotspot_higher_complexity_classes_and_rewrites() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile(
        "higher.spc",
        M"(// O(n!) shrinking-start permutation recursion -> bitmask-dp
fn permute_start(a: &mut Vector<i64>, start: usize, n: usize) i64 {
    if start >= n {
        return 1;
    }
    let mut tot: i64 = 0;
    for i in start..n {
        let tmp = a[start];
        a.set(start, a[i]);
        a.set(i, tmp);
        tot += permute_start(a, start + 1, n);
        a.set(i, a[start]);
        a.set(start, tmp);
    }
    return tot;
}

// O(n!) shrinking-end recursion -> bitmask-dp
fn fact_end(rem: usize) i64 {
    if rem == 0 {
        return 1;
    }
    let mut s: i64 = 0;
    for _i in 0..rem {
        s += fact_end(rem - 1);
    }
    return s;
}

// O(n!) visited-bitmask TSP recursion -> Held-Karp bitmask-dp
fn tsp_rec(mask: usize, cur: usize, n: usize) i64 {
    if mask == (1usize << n) - 1 {
        return cur as i64;
    }
    let mut best: i64 = 1000000;
    for next in 0..n {
        if (mask & (1usize << next)) == 0 {
            let v = tsp_rec(mask | (1usize << next), next, n) + 1;
            if v < best {
                best = v;
            }
        }
    }
    return best;
}

// O(n^n) full-width non-shrinking loop recursion -> memoize-recursion
fn tuples_nn(depth: usize, n: usize) i64 {
    if depth == 0 {
        return 1;
    }
    let mut s: i64 = 0;
    for _i in 0..n {
        s += tuples_nn(depth - 1, n);
    }
    return s;
}

// O(3^n) constant-bounded loop recursion -> memoize-recursion
fn ternary_rec(n: usize) i64 {
    if n == 0 {
        return 1;
    }
    let mut s: i64 = 0;
    for _d in 0..3 {
        s += ternary_rec(n - 1);
    }
    return s;
}

// O(2^n) explicit 1 << n loop -> meet-in-the-middle
fn subset_loop(a: &Vector<i64>, n: usize) i64 {
    let mut tot: i64 = 0;
    for mask in 0..(1usize << n) {
        tot += (mask as i64) + a[0];
    }
    return tot;
}

// O(n * 2^n) explicit 1 << n loop with inner 0..n loop -> meet-in-the-middle
fn subset_sum_loop(a: &Vector<i64>, n: usize) i64 {
    let mut best: i64 = 0;
    for mask in 0..(1usize << n) {
        let mut s: i64 = 0;
        for i in 0..n {
            if (mask & (1usize << i)) != 0 {
                s += a[i];
            }
        }
        if s > best {
            best = s;
        }
    }
    return best;
}

// O(4^n) nested 0..(1 << n) with submask filter -> exact submask-iteration (O(4^n)->O(3^n)) + sos-dp
fn nested_submask(dp: &Vector<i64>, n: usize) i64 {
    let mut tot: i64 = 0;
    for m1 in 0..(1usize << n) {
        for m2 in 0..(1usize << n) {
            if (m2 & m1) == m2 {
                tot += dp[m2];
            }
        }
    }
    return tot;
}

// O(3^n) submask enumeration inside 0..(1 << n) -> sos-dp (O(3^n)->O(n * 2^n))
fn submask_sos(dp: &Vector<i64>, n: usize) i64 {
    let mut tot: i64 = 0;
    for mask in 0..(1usize << n) {
        let mut sub = mask;
        while sub > 0 {
            tot += dp[sub];
            sub = (sub - 1) & mask;
        }
    }
    return tot;
}

// O(n^2) loop-independent inner loop -> exact hoist-invariant-loop (O(n^2)->O(n))
fn hoist_inner(a: &Vector<i64>, n: usize) i64 {
    let mut total: i64 = 0;
    for i in 0..n {
        let mut inner_sum: i64 = 0;
        for j in 0..n {
            inner_sum += a[j];
        }
        total += inner_sum + i as i64;
    }
    return total;
}

// O(n^2) pure inner range-sum loop -> exact prefix-sum (O(n^2)->O(n))
fn range_prefix(a: &Vector<i64>, n: usize) i64 {
    let mut total: i64 = 0;
    for i in 0..n {
        let mut s: i64 = 0;
        for j in 0..i {
            s += a[j];
        }
        total += s;
    }
    return total;
}

// Soundness guard: outer-dependent non-additive inner loop must NOT trigger hoist-invariant-loop or prefix-sum.
fn dep_mul(a: &Vector<i64>, n: usize) i64 {
    let mut total: i64 = 0;
    for i in 0..n {
        let mut s: i64 = 0;
        for j in 0..n {
            s += a[i] * a[j];
        }
        total += s;
    }
    return total;
}

fn main() i32 {
    let mut v = Vector::<i64>::new();
    for i in 0..16 {
        v.push(i as i64 + 1);
    }
    let r = permute_start(&mut v, 0, 3) + fact_end(3) + tsp_rec(1, 0, 3) + tuples_nn(2, 2) + ternary_rec(2) + subset_loop(&v, 2) + subset_sum_loop(&v, 2) + nested_submask(&v, 2) + submask_sos(&v, 2) + hoist_inner(&v, 4) + range_prefix(&v, 4) + dep_mul(&v, 4);
    return if r > 0 { 0 } else { 1 };
}
)",
    );
    let root = p.dir();

    let rj = cli::superc_in(root, "hotspot higher.spc --static --top=20 --json");
    assert(rj.ok(), "hotspot --static --json on higher complexity suite succeeds");

    // 1. Complexity classifications.
    assert(rj.out_has("\"name\":\"tuples_nn\""), "tuples_nn present");
    assert(rj.out_has("\"self_big_o\":\"O(n^n)\""), "classifies O(n^n)");
    assert(rj.out_has("\"recursion\":\"super-exponential\""), "super-exponential recursion label");
    assert(rj.out_has("\"kind\":\"super-exponential-recursion\""), "emits super-exponential alert");

    assert(rj.out_has("\"name\":\"permute_start\""), "permute_start present");
    assert(rj.out_has("\"name\":\"fact_end\""), "fact_end present");
    assert(rj.out_has("\"name\":\"tsp_rec\""), "tsp_rec present");
    assert(rj.out_has("\"self_big_o\":\"O(n!)\""), "classifies O(n!)");
    assert(rj.out_has("\"recursion\":\"factorial\""), "factorial recursion label");
    assert(rj.out_has("\"kind\":\"factorial-recursion\""), "emits factorial alert");

    assert(rj.out_has("\"name\":\"ternary_rec\""), "ternary_rec present");
    assert(rj.out_has("\"recursion\":\"branching-in-const-loop\""), "const-loop branching recursion label");
    assert(rj.out_has("\"self_big_o\":\"O(3^n)\""), "classifies O(3^n)");

    assert(rj.out_has("\"name\":\"subset_loop\""), "subset_loop present");
    assert(rj.out_has("\"self_big_o\":\"O(2^n)\""), "classifies 1<<n loop as O(2^n)");
    assert(rj.out_has("\"name\":\"subset_sum_loop\""), "subset_sum_loop present");
    assert(rj.out_has("\"self_big_o\":\"O(n * 2^n)\""), "classifies nested 1<<n + 0..n as O(n * 2^n)");
    assert(rj.out_has("\"name\":\"nested_submask\""), "nested_submask present");
    assert(rj.out_has("\"self_big_o\":\"O(4^n)\""), "classifies nested 1<<n loops as O(4^n)");
    assert(rj.out_has("\"name\":\"submask_sos\""), "submask_sos present");

    // 2. Rewrite suggestions: exact + advisory.
    assert(
        rj.out_has(
            "\"kind\":\"bitmask-dp\",\"reduction\":\"order\",\"confidence\":\"advisory\",\"function\":\"permute_start\"",
        ),
        "bitmask-dp for permute_start",
    );
    assert(
        rj.out_has(
            "\"kind\":\"bitmask-dp\",\"reduction\":\"order\",\"confidence\":\"advisory\",\"function\":\"tsp_rec\"",
        ),
        "Held-Karp bitmask-dp for tsp_rec",
    );
    assert(rj.out_has("\"before_big_o\":\"O(n!)\",\"after_big_o\":\"O(n^2 * 2^n)\""), "O(n!) -> O(n^2 * 2^n) delta");
    assert(
        rj.out_has(
            "\"kind\":\"memoize-recursion\",\"reduction\":\"order\",\"confidence\":\"advisory\",\"function\":\"tuples_nn\"",
        ),
        "memoize-recursion for O(n^n)",
    );
    assert(rj.out_has("\"before_big_o\":\"O(n^n)\",\"after_big_o\":\"O(n^2)\""), "O(n^n) -> O(n^2) delta");
    assert(
        rj.out_has(
            "\"kind\":\"memoize-recursion\",\"reduction\":\"order\",\"confidence\":\"advisory\",\"function\":\"ternary_rec\"",
        ),
        "memoize-recursion for O(3^n)",
    );
    assert(rj.out_has("\"before_big_o\":\"O(3^n)\",\"after_big_o\":\"O(n)\""), "O(3^n) -> O(n) delta");
    assert(
        rj.out_has(
            "\"kind\":\"submask-iteration\",\"reduction\":\"order\",\"confidence\":\"exact\",\"function\":\"nested_submask\"",
        ),
        "exact submask-iteration for nested 0..(1<<n) filter",
    );
    assert(rj.out_has("\"before_big_o\":\"O(4^n)\",\"after_big_o\":\"O(3^n)\""), "O(4^n) -> O(3^n) delta");
    assert(
        rj.out_has(
            "\"kind\":\"sos-dp\",\"reduction\":\"order\",\"confidence\":\"advisory\",\"function\":\"submask_sos\"",
        ),
        "advisory SOS DP for O(3^n) submask loop",
    );
    assert(rj.out_has("\"before_big_o\":\"O(3^n)\",\"after_big_o\":\"O(n * 2^n)\""), "O(3^n) -> O(n * 2^n) delta");
    assert(
        rj.out_has(
            "\"kind\":\"meet-in-the-middle\",\"reduction\":\"order\",\"confidence\":\"advisory\",\"function\":\"subset_loop\"",
        ),
        "meet-in-the-middle for O(2^n)",
    );
    assert(rj.out_has("\"before_big_o\":\"O(2^n)\",\"after_big_o\":\"O(2^(n/2))\""), "O(2^n) -> O(2^(n/2)) delta");
    assert(
        rj.out_has(
            "\"kind\":\"meet-in-the-middle\",\"reduction\":\"order\",\"confidence\":\"advisory\",\"function\":\"subset_sum_loop\"",
        ),
        "meet-in-the-middle for O(n * 2^n)",
    );
    assert(
        rj.out_has("\"before_big_o\":\"O(n * 2^n)\",\"after_big_o\":\"O(n * 2^(n/2))\""),
        "O(n * 2^n) -> O(n * 2^(n/2)) delta",
    );
    assert(
        rj.out_has(
            "\"kind\":\"hoist-invariant-loop\",\"reduction\":\"order\",\"confidence\":\"exact\",\"function\":\"hoist_inner\"",
        ),
        "exact hoist-invariant-loop for hoist_inner",
    );
    assert(
        rj.out_has(
            "\"kind\":\"prefix-sum\",\"reduction\":\"order\",\"confidence\":\"exact\",\"function\":\"range_prefix\"",
        ),
        "exact prefix-sum for range_prefix",
    );

    // 3. Soundness guards on dep_mul.
    assert(
        !rj.out_has(
            "\"kind\":\"hoist-invariant-loop\",\"reduction\":\"order\",\"confidence\":\"exact\",\"function\":\"dep_mul\"",
        ),
        "never hoists outer-dependent inner loop",
    );
    assert(
        !rj.out_has("\"kind\":\"prefix-sum\",\"reduction\":\"order\",\"confidence\":\"exact\",\"function\":\"dep_mul\""),
        "never emits prefix-sum for non-additive outer-dependent loop",
    );
}

@test
fn hotspot_accuracy_regression_guards() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile(
        "acc.spc",
        M"(const MAX_DEPTH: u32 = 8;

// 1. Recursive function with trivial `Vector::len()` inside nested loop: must NEVER emit
// `hoist-invariant-call` or fake order reduction.
fn rec_with_vec_len(segs: &Vector<i64>, depth: u32) i64 {
    if depth >= MAX_DEPTH {
        return 0;
    }
    let mut tot: i64 = 0;
    for i in 0..segs.len() {
        for j in 0..segs.len() {
            tot += segs[i] + segs[j];
        }
    }
    return tot + rec_with_vec_len(segs, depth + 1);
}

// 2. Depth-capped branching recursion with literal upper guard (`depth > 8`) -> bounded O(1).
fn walk_lit_cap(x: i64, depth: u32) i64 {
    if depth > 8 || x <= 0 {
        return x;
    }
    return walk_lit_cap(x - 1, depth + 1) + walk_lit_cap(x - 2, depth + 1);
}

// 3. Depth-capped branching recursion with named `const` (`depth >= MAX_DEPTH`) -> bounded O(1).
fn walk_const_cap(x: i64, depth: u32) i64 {
    if depth >= MAX_DEPTH || x <= 0 {
        return x;
    }
    return walk_const_cap(x - 1, depth + 1) + walk_const_cap(x - 2, depth + 1);
}

// 4. Multi-arg structural walker with downward fuel (`depth == 0` / `depth > 0`) -> bounded O(1).
fn walk_down_fuel(a: i64, b: i64, depth: u32) i64 {
    if depth == 0 {
        return a + b;
    }
    return walk_down_fuel(a, b, depth - 1) + walk_down_fuel(b, a, depth - 1);
}

fn walk_gt0_fuel(a: i64, b: i64, depth: u32) i64 {
    if depth > 0 {
        return walk_gt0_fuel(a, b, depth - 1) + walk_gt0_fuel(b, a, depth - 1);
    }
    return a + b;
}

// 5. Constant-guarded `1 << cl` loop (`cl <= 8`) -> O(1), NOT O(2^n).
fn bounded_shift_loop(cl: u32) i64 {
    if cl > 8 {
        return 0;
    }
    let mut acc: i64 = 0;
    for r in 0..(1u64 << cl) {
        acc += r as i64;
    }
    return acc;
}

// 6. `str::contains` inside a loop -> must NEVER suggest `index-linear-lookup`.
fn str_substr_scan(items: &Vector<String>) i64 {
    let mut hits: i64 = 0;
    for i in 0..items.len() {
        if items.at(i).as_str().contains("needle") {
            hits += 1;
        }
    }
    return hits;
}

// 7. Fixed-width `u128` comparison/shift in loop -> must NEVER suggest `index-linear-lookup`.
fn u128_in_loop(xs: &Vector<u128>) u64 {
    let mut acc: u64 = 0;
    let lim: u128 = 1000;
    for i in 0..xs.len() {
        let v = xs[i];
        if v >= lim {
            acc += (v >> 64) as u64;
        }
    }
    return acc;
}

// 8. Preallocate soundness guards: inner-declared vec, cleared scratch vec, and custom `.push()`.
struct Bucket {
    total: i64,
}
extend Bucket {
    fn push(self: &mut Self, x: i64) {
        self.total += x;
    }
}

fn inner_declared_vec(n: usize) usize {
    let mut tot: usize = 0;
    for i in 0..n {
        let mut tmp = Vector::<usize>::new();
        tmp.push(i);
        tot += tmp.len();
    }
    return tot;
}

fn cleared_scratch_vec(n: usize) usize {
    let mut buf = Vector::<usize>::new();
    let mut tot: usize = 0;
    for i in 0..n {
        buf.clear_copy();
        buf.push(i);
        tot += buf.len();
    }
    return tot;
}

fn custom_push_type(n: i64) i64 {
    let mut b = Bucket { total: 0 };
    for i in 0..n {
        b.push(i);
    }
    return b.total;
}

// 9. Duplicate lookup on immutable `&Map` -> must suggest `m.get(&k)`, NOT `m.get_mut(&k)`.
fn immut_double_lookup(m: &Map<i64, i64>, n: i64) i64 {
    let mut tot: i64 = 0;
    for i in 0..n {
        let k = i;
        if m.contains_key(&k) {
            if let Some(v) = m.get(&k) {
                tot += *v;
            }
        }
    }
    return tot;
}

// 10. Guarded trapping div/rem, guarded O(1) call, and guarded inner loop must NEVER be hoisted
// across their `if` guard (hoisting `j % denom` before `if i == target` traps when `denom == 0`).
const fn guarded_helper(x: i64) i64 {
    return x * 3 + 1;
}

fn guarded_hoist_hazards(n: i64, m: i64, target: i64, j: i64, denom: i64) i64 {
    let mut acc: i64 = 0;
    for i in 0..n {
        if i == target {
            let lane = j % denom;
            acc += lane + guarded_helper(j);
            for k in 0..m {
                acc += k;
            }
        }
    }
    return acc;
}

fn main() i32 {
    let mut segs = Vector::<i64>::new();
    segs.push(1);
    let mut items = Vector::<String>::new();
    items.push(String::from_str("needle"));
    let mut uxs = Vector::<u128>::new();
    uxs.push(2000u128);
    let mut m = Map::<i64, i64>::new();
    m.insert(1, 7);
    let r = rec_with_vec_len(&segs, 0) + walk_lit_cap(4, 0) + walk_const_cap(4, 0) + walk_down_fuel(1, 2, 3) + walk_gt0_fuel(1, 2, 3) + bounded_shift_loop(3) + str_substr_scan(&items) + u128_in_loop(&uxs) as i64 + inner_declared_vec(4) as i64 + cleared_scratch_vec(4) as i64 + custom_push_type(4) + immut_double_lookup(&m, 4) + guarded_hoist_hazards(4, 3, 2, 5, 2);
    return if r > 0 { 0 } else { 1 };
}
)",
    );
    let root = p.dir();

    let rj = cli::superc_in(root, "hotspot acc.spc --static --top=0 --json");
    assert(rj.ok(), "hotspot --static --top=0 --json on accuracy fixture succeeds");

    // 1. Recursive function with `Vector::len`: no `hoist-invariant-call`.
    assert(
        !rj.out_has(
            "\"kind\":\"hoist-invariant-call\",\"reduction\":\"order\",\"confidence\":\"exact\",\"function\":\"rec_with_vec_len\"",
        ),
        "never emits order hoist-invariant-call on Vector::len in recursive fn",
    );
    assert(
        !rj.out_has("\"function\":\"rec_with_vec_len\",\"file\":\"acc.spc\""),
        "never suggests hoisting trivial Vector::len in rec_with_vec_len",
    );

    // 2-4. Constant-depth-capped recursions classify as bounded O(1), NOT exponential.
    assert(rj.out_has("\"name\":\"walk_lit_cap\""), "walk_lit_cap present in JSON");
    assert(!rj.out_has("\"kind\":\"exponential-recursion\""), "no exponential-recursion alert on bounded walkers");
    assert(rj.out_has("\"recursion\":\"bounded\""), "depth-capped walkers report bounded recursion");

    // 5. Constant-guarded `1 << cl` loop is O(1), not O(2^n).
    assert(
        !rj.out_has("\"kind\":\"meet-in-the-middle\""),
        "bounded 1<<cl (cl <= 8) does not trigger O(2^n) meet-in-the-middle",
    );

    // 6. `str::contains` never emits `index-linear-lookup`.
    assert(
        !rj.out_has(
            "\"kind\":\"index-linear-lookup\",\"reduction\":\"order\",\"confidence\":\"advisory\",\"function\":\"str_substr_scan\"",
        ),
        "str::contains never suggests Set/Map indexing",
    );

    // 7. Fixed-width `u128` never emits `index-linear-lookup`.
    assert(
        !rj.out_has(
            "\"kind\":\"index-linear-lookup\",\"reduction\":\"order\",\"confidence\":\"advisory\",\"function\":\"u128_in_loop\"",
        ),
        "u128 comparisons/shifts never suggest Set/Map indexing",
    );

    // 8. Preallocate soundness guards.
    assert(
        !rj.out_has(
            "\"kind\":\"preallocate-loop\",\"reduction\":\"coefficient\",\"confidence\":\"exact\",\"function\":\"inner_declared_vec\"",
        ),
        "never suggests reserve for container declared inside loop",
    );
    assert(
        !rj.out_has(
            "\"kind\":\"preallocate-loop\",\"reduction\":\"coefficient\",\"confidence\":\"exact\",\"function\":\"cleared_scratch_vec\"",
        ),
        "never suggests reserve for scratch container cleared in loop",
    );
    assert(
        !rj.out_has(
            "\"kind\":\"preallocate-loop\",\"reduction\":\"coefficient\",\"confidence\":\"exact\",\"function\":\"custom_push_type\"",
        ),
        "never suggests reserve for non-std custom struct with push()",
    );

    // 9. Duplicate lookup on immutable `&Map` suggests `m.get(&k)`, not `m.get_mut(&k)`.
    assert(
        rj.out_has(
            "\"kind\":\"dedup-map-lookup\",\"reduction\":\"coefficient\",\"confidence\":\"exact\",\"function\":\"immut_double_lookup\"",
        ),
        "detects dedup-map-lookup on immut_double_lookup",
    );
    assert(rj.out_has("if let Some(v) = m.get(&k)"), "immutable map dedup suggests m.get(&k)");
    assert(!rj.out_has("m.get_mut(&k)"), "immutable map dedup does not suggest m.get_mut(&k)");

    // 10. Guarded div/rem, guarded O(1) call, and guarded inner loop must NEVER be hoisted across
    // their `if` guard (tested even in pre-opt `--profile=debug` mode).
    let rdbg = cli::superc_in(root, "hotspot acc.spc --static --profile=debug --top=0 --json");
    assert(rdbg.ok(), "hotspot --static --profile=debug --json on accuracy fixture succeeds");
    assert(
        !rdbg.out_has(
            "\"kind\":\"hoist-invariant-expr\",\"reduction\":\"coefficient\",\"confidence\":\"exact\",\"function\":\"guarded_hoist_hazards\"",
        ),
        "never hoists guarded trapping div/rem across branch guard",
    );
    assert(
        !rdbg.out_has(
            "\"kind\":\"hoist-invariant-call\",\"reduction\":\"coefficient\",\"confidence\":\"exact\",\"function\":\"guarded_hoist_hazards\"",
        ),
        "never hoists guarded O(1) call across branch guard",
    );
    assert(
        !rdbg.out_has(
            "\"kind\":\"hoist-invariant-loop\",\"reduction\":\"order\",\"confidence\":\"exact\",\"function\":\"guarded_hoist_hazards\"",
        ),
        "never hoists guarded inner loop across branch guard",
    );
}

@test
fn hotspot_rust_style_suggestions_rendering() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile(
        "rusty.spc",
        M"(const fn pure_sum(n: i64) i64 {
    let mut s: i64 = 0;
    for i in 0..n {
        s += i;
    }
    return s;
}

fn hoist_demo(n: i64) i64 {
    let mut tot: i64 = 0;
    for i in 0..n {
        tot += pure_sum(n) + i;
    }
    return tot;
}

fn push_demo(xs: &Vector<i64>) usize {
    let mut out = Vector::<i64>::new();
    for i in 0..xs.len() {
        out.push(xs[i]);
    }
    return out.len();
}

fn main() i32 {
    let mut v = Vector::<i64>::new();
    v.push(1);
    return if hoist_demo(10) + push_demo(&v) as i64 > 0 { 0 } else { 1 };
}
)",
    );
    let root = p.dir();

    let rs = cli::superc_in(root, "hotspot rusty.spc --static --profile=debug --suggest");
    assert(rs.ok(), "hotspot --suggest succeeds");
    assert(rs.out_has("Rewrite Suggestions ("), "keeps suggestions header");
    assert(rs.out_has("warning[hoist-invariant-call]:"), "order reduction renders as warning[kind]");
    assert(rs.out_has("help[preallocate-loop]:"), "coeff reduction renders as help[kind]");
    assert(rs.out_has("--> rusty.spc:"), "renders file:line:col arrow");
    assert(rs.out_has("^^^"), "renders exact-span caret underline");
    assert(rs.out_has("---"), "renders enclosing loop secondary underline");
    assert(rs.out_has("= note: in `hoist_demo`"), "renders structured note");
    assert(rs.out_has("= help:"), "renders help section");
    assert(rs.out_has("out.reserve(xs.len());"), "renders concrete reserve diff with real bound");
    assert(rs.out_has("let _hoisted = pure_sum(n);"), "renders concrete hoist diff");
}

@test
fn hotspot_output_file_top_and_scratch_guards() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile(
        "out_test.spc",
        M"(fn scratch_truncate(xs: &Vector<i64>, buf: &mut Vector<i64>) usize {
    buf.truncate(0);
    for i in 0..xs.len() {
        buf.push(xs[i]);
    }
    return buf.len();
}

struct Holder {
    scratch: Vector<i64>,
}

fn scratch_replace(xs: &Vector<i64>, h: &mut Holder) usize {
    let mut tmp = replace(&mut h.scratch, Vector::<i64>::new());
    tmp.truncate(0);
    for i in 0..xs.len() {
        tmp.push(xs[i]);
    }
    let n = tmp.len();
    h.scratch = tmp;
    return n;
}

fn unreserved_a(xs: &Vector<i64>) usize {
    let mut v1 = Vector::<i64>::new();
    for i in 0..xs.len() { v1.push(xs[i]); }
    let mut v2 = Vector::<i64>::new();
    for i in 0..xs.len() { v2.push(xs[i]); }
    let mut v3 = Vector::<i64>::new();
    for i in 0..xs.len() { v3.push(xs[i]); }
    let mut v4 = Vector::<i64>::new();
    for i in 0..xs.len() { v4.push(xs[i]); }
    let mut v5 = Vector::<i64>::new();
    for i in 0..xs.len() { v5.push(xs[i]); }
    let mut v6 = Vector::<i64>::new();
    for i in 0..xs.len() { v6.push(xs[i]); }
    return v1.len() + v2.len() + v3.len() + v4.len() + v5.len() + v6.len();
}

fn unreserved_b(xs: &Vector<i64>) usize {
    let mut v7 = Vector::<i64>::new();
    for i in 0..xs.len() { v7.push(xs[i]); }
    let mut v8 = Vector::<i64>::new();
    for i in 0..xs.len() { v8.push(xs[i]); }
    let mut v9 = Vector::<i64>::new();
    for i in 0..xs.len() { v9.push(xs[i]); }
    let mut v10 = Vector::<i64>::new();
    for i in 0..xs.len() { v10.push(xs[i]); }
    let mut v11 = Vector::<i64>::new();
    for i in 0..xs.len() { v11.push(xs[i]); }
    let mut v12 = Vector::<i64>::new();
    for i in 0..xs.len() { v12.push(xs[i]); }
    return v7.len() + v8.len() + v9.len() + v10.len() + v11.len() + v12.len();
}

fn main() i32 {
    let mut xs = Vector::<i64>::new();
    xs.push(1);
    let mut buf = Vector::<i64>::new();
    let mut h = Holder { scratch: Vector::<i64>::new() };
    let tot = scratch_truncate(&xs, &mut buf) + scratch_replace(&xs, &mut h) + unreserved_a(&xs) + unreserved_b(&xs);
    return if tot > 0 { 0 } else { 1 };
}
)",
    );
    let root = p.dir();

    // `-o` writes text report to file and keeps stdout empty; `--top=0` shows all 12 suggestions.
    let rtxt = cli::superc_in(root, "hotspot out_test.spc --static --profile=debug --suggest --top=0 -o rep.txt");
    assert(rtxt.ok(), "hotspot -o rep.txt succeeds");
    assert(rtxt.text().len() == 0, "hotspot -o writes nothing to stdout");
    let rep_txt = format("{}/rep.txt", root);
    let txt = cli::read_text(&rep_txt);
    assert(txt.contains("Rewrite Suggestions (12):"), "--top=0 prints all 12 suggestions without capping at 10");
    assert(txt.contains("v12.reserve(xs.len());"), "12th suggestion is rendered");
    assert(!txt.contains("scratch_truncate"), "truncate(0) reused scratch buffer is suppressed");
    assert(!txt.contains("scratch_replace"), "replace()-reused scratch buffer is suppressed");

    // Default (without --top) caps suggestions at 10; explicit --top=3 caps at 3.
    let rdef = cli::superc_in(root, "hotspot out_test.spc --static --profile=debug --suggest");
    assert(rdef.ok(), "default --suggest succeeds");
    assert(rdef.out_has("Rewrite Suggestions (showing 10 of 12):"), "default caps suggestions at 10");
    let r3 = cli::superc_in(root, "hotspot out_test.spc --static --profile=debug --suggest --top=3");
    assert(r3.ok(), "--top=3 --suggest succeeds");
    assert(r3.out_has("Rewrite Suggestions (showing 3 of 12):"), "--top=3 caps suggestions at 3");

    // `-o` with `--json` writes JSON to file.
    let rjs = cli::superc_in(root, "hotspot out_test.spc --static --profile=debug --json --top=0 -o rep.json");
    assert(rjs.ok(), "hotspot --json -o rep.json succeeds");
    assert(rjs.text().len() == 0, "hotspot --json -o writes nothing to stdout");
    let rep_json = format("{}/rep.json", root);
    let js = cli::read_text(&rep_json);
    assert(js.starts_with("{\"schema_version\":1,"), "rep.json starts with JSON schema");
    assert(!js.contains("\"function\":\"scratch_truncate\""), "JSON omits scratch_truncate preallocate");
    assert(!js.contains("\"function\":\"scratch_replace\""), "JSON omits scratch_replace preallocate");

    // `--cold` gates 0-sample suggestions in live/profiled mode.
    p.mkfile(
        "cold_gate.spc",
        M"(fn hot_push(xs: &Vector<i64>) usize {
    let mut out = Vector::<i64>::new();
    for i in 0..xs.len() {
        out.push(xs[i]);
    }
    return out.len();
}

fn cold_push(xs: &Vector<i64>) usize {
    let mut out = Vector::<i64>::new();
    for i in 0..xs.len() {
        out.push(xs[i]);
    }
    return out.len();
}

fn main() i32 {
    let mut xs = Vector::<i64>::new();
    xs.push(1);
    return if hot_push(&xs) + cold_push(&xs) > 0 { 0 } else { 1 };
}
)",
    );
    p.mkfile(
        "cold.prof",
        "SC_SAMPLE_PROFILE 1\nHZ 500\nSLIDE 0\nTOTAL 10\nSYM 100010 100000 cold_gate__hot_push\nSTACK 10 100010\n",
    );
    let rhot = cli::superc_in(root, "hotspot cold_gate.spc --profile=debug --profile-file=cold.prof --json --top=0");
    assert(rhot.ok(), "hotspot --profile-file default hides cold suggestions");
    assert(rhot.out_has("\"hidden_cold_suggestions\":1"), "reports 1 hidden cold suggestion");
    assert(rhot.out_has("\"function\":\"hot_push\""), "keeps hot_push suggestion");
    assert(!rhot.out_has("\"function\":\"cold_push\""), "hides cold_push suggestion without --cold");

    let rcold = cli::superc_in(
        root,
        "hotspot cold_gate.spc --profile=debug --profile-file=cold.prof --cold --json --top=0",
    );
    assert(rcold.ok(), "hotspot --cold succeeds");
    assert(rcold.out_has("\"hidden_cold_suggestions\":0"), "--cold hides 0 suggestions");
    assert(rcold.out_has("\"function\":\"cold_push\""), "--cold includes cold_push suggestion");

    let rtxt_hot = cli::superc_in(root, "hotspot cold_gate.spc --profile=debug --profile-file=cold.prof --suggest");
    assert(rtxt_hot.ok(), "text --suggest with profile succeeds");
    assert(rtxt_hot.out_has("pass --cold to include"), "text report prints --cold hint");
}

@test
fn hotspot_static_jobs_flag_matches_serial() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile(
        "src/a.spc",
        M"(pub fn sum_a(n: i64) i64 {
    let mut s: i64 = 0;
    for i in 0..n {
        s += i;
    }
    return s;
}

pub fn quad_a(n: i64) i64 {
    let mut t: i64 = 0;
    for i in 0..n {
        t += sum_a(n) + i;
    }
    return t;
}
)",
    );
    p.mkfile(
        "src/b.spc",
        M"(pub fn sum_b(n: i64) i64 {
    let mut s: i64 = 0;
    for i in 0..n {
        s += i * 2;
    }
    return s;
}

pub fn fib_b(n: i64) i64 {
    if n <= 1 {
        return n;
    }
    return fib_b(n - 1) + fib_b(n - 2);
}
)",
    );
    p.mkfile(
        "src/c.spc",
        M"(pub fn collect_c(xs: &Vector<i64>) usize {
    let mut out = Vector::<i64>::new();
    for i in 0..xs.len() {
        out.push(xs[i] + 1);
    }
    return out.len();
}
)",
    );
    p.mkfile(
        "src/main.spc",
        M"(import a;
import b;
import c;

fn main() i32 {
    let mut v = Vector::<i64>::new();
    v.push(1);
    let r = a::quad_a(5) + b::sum_b(5) + b::fib_b(5) + c::collect_c(&v) as i64;
    return if r > 0 { 0 } else { 1 };
}
)",
    );
    let root = p.dir();
    let r1 = cli::superc_in(root, "hotspot --static -O1 --json --jobs=1");
    let r4 = cli::superc_env_in(root, "SC_JOBSERVER", "none", "hotspot --static -O1 --json --jobs=4");
    assert(r1.ok(), "hotspot --static --jobs=1 succeeds");
    assert(r4.ok(), "hotspot --static --jobs=4 succeeds");
    assert(r1.text() == r4.text(), "hotspot --static --jobs=4 matches --jobs=1 output");
    assert_eq(cli::superc_in(root, "hotspot --static --jobs=0").exit, 1);
}
