// CLI tests for build system, caching, flags, diagnostics, and tools.
import tests::cli::cli_test::helpers as *;
import std::time as ptime;
import tests::cli_harness as cli;
import tests::harness as h;
import stdlib;
import module::loader as loader;
import build_system::build as bsys;
import driver::util as du;
import driver_shim as shim;
import std::platform::fs;
import std::platform::process;

// Test timeouts: a test that runs past the run's `--test-timeout` fails as timed out, `@test(timeout = N)`
// overrides it either way (and combines with should_panic), and on POSIX the timed-out test's replayed
// output holds the reactor's state and the stack of every thread.
@test
fn test_timeouts() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import std::parallel::io as io;
import std::net as net;
import std::time as time;
@test
fn r1_stuck() { time::sleep(time::Duration::from_secs(60)); }
@test(timeout = 30)
fn r1_slow_but_allowed() { time::sleep(time::Duration::from_millis(1200)); }
@test(should_panic, timeout = 30)
fn r1_panics() { panic("on purpose"); }
@test(timeout = 1)
fn waits_on_a_socket() {
  let l = net::TcpListener::bind("127.0.0.1", 0).unwrap();
  let a = net::TcpStream::connect("127.0.0.1", l.port()).unwrap();
  let b = l.accept().unwrap();
  let fd = b.fd;
  launch || { let _ = io::wait_until(fd, false, 0); };
  let mut buf: [u8; 1] = [0u8];
  let _ = a.read(buf);
}
fn main() i32 { return 0; }
)",
    );
    // Run the three run-1 cases in parallel (outside the suite's jobserver) so `r1_slow_but_allowed`
    // overlaps with `r1_stuck`, and run `waits_on_a_socket` only once under `--test-timeout=0`.
    let r = p.test_file("--quiet --test-timeout=1 --test-jobs=3 --filter=r1_", "main.spc", cli::NO_JOBSERVER);
    assert_eq(r.exit, 1);
    assert(r.out_has("test main::r1_stuck ... FAILED (timed out)"), "the global timeout fails a stuck test");
    assert(r.out_shows("timed out after 1 s"), "the failure says how long it ran");
    assert(r.out_has("2 passed, 1 failed"), "the longer own timeout and should_panic pass");
    assert(r.out_has("slowest tests:") && r.out_has(" s  main::r1_slow_but_allowed"), "the run lists its slowest tests");
    // --test-timeout=0 turns the global timeout off; a test's own still applies and prints the dump.
    let off = p.test_file("--quiet --test-timeout=0 --filter=waits", "main.spc", "");
    assert_eq(off.exit, 1);
    assert(off.out_has("test main::waits_on_a_socket ... FAILED (timed out)"), "its own timeout without a global one");
    if !cli::on_windows() {
        assert(off.out_shows("--- the test ran past its timeout (1 s): the state of each of its processes"), "the dump");
        assert(off.out_shows(": the stack of every thread"), "the test's process names itself");
        assert(off.out_shows("--- thread"), "each thread prints its stack");
        assert(off.out_shows("--- reactor: state 2"), "the reactor's state follows the stacks");
        assert(off.out_shows(": read waiters 1"), "the waiting descriptor is listed");
    }
    let bad = p.test_file("--test-timeout=soon", "main.spc", "");
    assert(
        bad.exit == 1 && bad.out_has("USAGE:") && bad.out_has("--test-timeout=S"),
        "a malformed timeout is rejected with usage",
    );
}

// A timed-out test's dump reaches the processes it started: a compiled child program hung in a sleep, run
// through a shell, prints its own threads' stacks into the test's report (the shell, not a Super-C program,
// ignores the request), and the whole tree is killed. POSIX only: Windows has no dump.
@test
fn test_timeout_dumps_child_processes() {
    if cli::on_windows() || cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    let root = p.dir();
    p.mkfile(
        "sleeper.spc",
        "import stdlib;\nextern \"C\" {\n  @unsafe(safe) fn sleep(s: u32) u32;\n}\nfn main() i32 {\n  if stdlib::get_env(\"SLEEPER_NOW\").is_some() {\n    return 0;\n  }\n  let _ = sleep(60);\n  return 0;\n}\n",
    );
    assert(cli::superc_in(root, "build -fno-prove sleeper.spc -o sleeper").ok(), "the child program builds");
    // The first exec of a fresh binary pays the OS launch assessment (macOS: 50-200 ms idle, seconds under
    // a loaded suite). Pay it here, so the hung test's 1 s window holds the hang alone: a child still
    // starting at the deadline has no handler yet and prints nothing.
    let mut warm = format("{}/sleeper", root);
    assert(cli::run_with(warm.cstr(), null, null, null, "SLEEPER_NOW=1") == 0, "the child program runs");
    let mut main = String::from_str(
        "import stdlib;\n@test(timeout = 1)\nfn runs_a_hung_child() {\n  let _ = stdlib::system(\"",
    );
    main.push_str(root);
    main.push_str("/sleeper\");\n}\nfn main() i32 { return 0; }\n");
    p.mkfile("main.spc", &main);
    let r = p.test_file("--quiet", "main.spc", "");
    assert(r.out_has("test main::runs_a_hung_child ... FAILED (timed out)"), "the test times out");
    assert(r.out_shows(" sleeper: the stack of every thread"), "the child program prints its stacks");
    if PLATFORM == Platform::Linux {
        assert(r.out_shows("--- kernel: process"), "the kernel's view of each process follows");
    }
}

// Poll `ps` up to 10 s for `pid` to exit (or become a zombie when `allow_zombie` holds).
fn wait_pid_gone(root: str, pid: str, allow_zombie: bool) bool {
    let mut ps = format("ps -p {} -o stat=", pid);
    let mut out = format("{}/ps", root);
    for _ in 0..200 {
        let _ = cli::run_io(ps.cstr(), null, out.cstr(), null);
        let st = loader::read_file(&out).unwrap();
        let s = st.as_str().trim();
        if s.is_empty() || allow_zombie && s.starts_with("Z") {
            return true;
        }
        ptime::sleep(ptime::Duration::from_millis(50));
    }
    return false;
}

// A process a test leaves running ends with the test: the test leads a process group, which the runner kills
// when the test ends. On Linux the runner also adopts the orphan (a subreaper) and reaps it, so no init that
// never reaps keeps it as a zombie; macOS's launchd reaps orphans. POSIX only.
@test
fn the_runner_ends_the_processes_its_tests_leave() {
    if cli::on_windows() || cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    let root = p.dir();
    p.mkfile(
        "main.spc",
        format(
            "import stdlib;\n@test\nfn leaves_a_sleeper() {{\n  let _ = stdlib::system(\"sleep 60 >/dev/null 2>&1 & echo $! > {}/pid\");\n}}\nfn main() i32 {{ return 0; }}\n",
            root,
        ).as_str(),
    );
    assert(p.test_file("--quiet", "main.spc", "").ok(), "the test passes");
    let pidf = loader::read_file(format("{}/pid", root).as_str()).unwrap();
    let pid = pidf.as_str().trim();
    assert(wait_pid_gone(root, pid, PLATFORM != Platform::Linux), "the left process is killed");
    if PLATFORM == Platform::Linux {
        assert(loader::read_file(format("/proc/{}/stat", pid).as_str()).is_none(), "and reaped");
    }
}

// A stop signal to the runner (the terminal's Ctrl-C reaches its group alone) kills the running tests'
// groups: here the test's own, which holds the test and a process it started. POSIX only.
@test
fn a_stopped_runner_ends_the_running_tests() {
    if cli::on_windows() || cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    let root = p.dir();
    // The shell's parent is the test, whose parent is the runner.
    p.mkfile(
        "main.spc",
        format(
            "import stdlib;\n@test\nfn stops_its_runner() {{\n  let _ = stdlib::system(\"sleep 60 >/dev/null 2>&1 & echo $! > {}/pid; kill -TERM $(ps -o ppid= -p $PPID)\");\n  let _ = stdlib::system(\"sleep 60\");\n}}\nfn main() i32 {{ return 0; }}\n",
            root,
        ).as_str(),
    );
    let stopped = p.test_file("--quiet", "main.spc", "");
    assert(stopped.exit != 0 && !stopped.out_has("error:"), "the stopped run fails by signal, not a build failure");
    let pidf = loader::read_file(format("{}/pid", root).as_str()).unwrap();
    assert(wait_pid_gone(root, pidf.as_str().trim(), true), "the test's process is killed");
}

// The --test pipeline end to end: @test collection across modules, per-module and global fixtures, method
// suites (fixture-as-self), should_panic, fork isolation, filtering, sharding, and --test-no-fork.
@test
fn test_pipeline() {
    let claimed = unsafe shim::sc_jobserver_claim(1000000);
    assert(claimed >= 1, "a test process keeps its implicit worker slot");
    assert(claimed < 1000000, "the inherited process-tree budget bounds a nested claim");
    assert_eq(unsafe shim::sc_jobserver_claim(1000000), claimed);
    unsafe shim::sc_jobserver_release_claim();

    let p = cli::proj_new();
    p.mkfile(
        "env.spc",
        M"(pub struct Env { pub tag: String }
extend Env as Free {
  pub fn free(self: &mut Env) { self.tag.free(); }
}
@test_init(global)
fn suite() Env { return Env { tag: String::from_str("suite") }; }
@test_free(global)
fn suite_down(env: &mut Env) { eprintln("teardown {}", env.tag.as_str()); }
)",
    );
    p.mkfile(
        "main.spc",
        M"(import env;
struct Fx { pub v: Vector<i32> }
extend Fx as Free {
  pub fn free(self: &mut Fx) { self.v.free(); }
}
@test_init
fn setup() Fx { let mut v = Vector::<i32>::new(); v.push(1); v.push(2); return Fx { v: v }; }
@test
fn drains(fx: &mut Fx, e: &env::Env) {
  println("drain trace");
  let mut s = 0;
  while let Some(x) = fx.v.pop() { s += x; }
  assert_eq(s, 3);
  assert_eq(e.tag.len(), 5);
}
@test
fn fails() { println("fail trace"); assert_eq(2 * 3, 7); }
@test(should_panic)
fn boom() { panic("boom"); }
struct Counter { pub n: i32 }
extend Counter {
  @test_init
  fn setup() Counter { return Counter { n: 0 }; }
  @test_free
  fn teardown(self: &mut Counter) { assert(self.n >= 0, "non-negative"); }
  pub fn bump(self: &mut Counter) { self.n += 1; }
  @test
  fn bumps(self: &mut Counter, e: &env::Env) {
    self.bump();
    assert_eq(self.n * e.tag.len() as i32, 5);
  }
}
fn main() i32 { return 0; }
)",
    );
    let r = p.test_file("", "main.spc", "");
    assert_eq(r.exit, 1);
    assert(r.out_has("running 4 tests"), "collected 4 tests");
    assert(r.out_has("test main::drains ... ok"), "drains passed");
    assert(r.out_has("test main::Counter::bumps ... ok"), "method suite: fixture-as-self + global env");
    assert(r.out_has("test main::boom ... ok (panicked as expected)"), "should_panic recognized");
    assert(r.out_has("test main::fails ... FAILED"), "failing test reported");
    assert(r.out_shows("assertion failed: `2 * 3 == 7`"), "assert message carries the expression");
    assert(r.out_shows("left:  6"), "assert shows left value");
    assert(r.out_shows("right: 7"), "assert shows right value");
    assert(r.out_has("teardown suite"), "global @test_free ran");
    assert(r.out_has("3 passed, 1 failed"), "final tally");
    // A failed test's output is replayed under its own header after the run, then the names are listed
    // again; a passing test's output is captured and never shown.
    assert(r.out_shows("---- main::fails ----"), "failure section has a header per failed test");
    assert(r.out_shows("fail trace"), "failure section replays the failed test's output");
    assert(r.out_shows("    main::fails"), "failures listed again at the end");
    assert(!r.out_has("drain trace"), "a passing test's output is captured");
    let mut runner = String::new();
    runner.format_into("{}/build/debug/raw/__tests{}", p.dir(), unsafe str::from_cstr(cli::binext()));
    // --quiet drops the per-test `ok` lines and keeps the failures and the tally.
    let q = cli::exe_env_in(&runner, p.dir(), "SC_UNUSED", "1", "--quiet");
    assert_eq(q.exit, 1);
    assert(q.out_has("running 4 tests"), "quiet keeps the header");
    assert(!q.out_has("... ok"), "quiet drops the ok lines");
    assert(q.out_has("test main::fails ... FAILED"), "quiet keeps the FAILED line");
    assert(q.out_shows("---- main::fails ----"), "quiet keeps the failure section");
    assert(q.out_has("3 passed, 1 failed"), "quiet keeps the tally");
    // Shards partition the filtered test order without overlap; each adjacent pair is split.
    let s1 = p.test_file("--filter=main:: --test-shard=1/2 --test-jobs=2", "main.spc", "");
    assert(s1.ok());
    assert(s1.out_has("running 2 tests (shard 1/2)"), "first shard selected two tests");
    assert(s1.out_has("test main::drains ... ok"), "first shard contains test zero");
    assert(s1.out_has("test main::boom ... ok"), "first shard contains test two");
    assert(!s1.out_has("main::fails"), "first shard excludes test one");
    let s2 = cli::exe_env_in(&runner, p.dir(), "SC_UNUSED", "1", "--shard=2/2");
    assert_eq(s2.exit, 1);
    assert(s2.out_has("running 2 tests (shard 2/2)"), "second shard selected two tests");
    assert(s2.out_has("test main::fails ... FAILED"), "second shard contains test one");
    assert(s2.out_has("test main::Counter::bumps ... ok"), "second shard contains test three");
    assert(!s2.out_has("main::drains"), "second shard excludes test zero");
    // --no-fork runs in-process and skips should_panic tests.
    let nf = cli::exe_env_in(&runner, p.dir(), "SC_UNUSED", "1", "--no-fork --filter=boom");
    assert(nf.ok());
    assert(nf.out_has("skipped (should_panic needs fork)"), "no-fork skips should_panic");
    // The runner rejects an argument it does not know (a driver flag given to it directly) instead of
    // running the whole suite.
    let ua = cli::exe_env_in(&runner, p.dir(), "SC_UNUSED", "1", "--test-jobs=2");
    assert_eq(ua.exit, 2);
    assert(ua.out_has("unknown test runner argument '--test-jobs=2'"), "the runner names the argument");
    assert(!ua.out_has("running"), "the runner runs nothing");
    // A normal (non---test) build still compiles and runs its own main (tests not emitted).
    let cc = p.native_build("", "main.spc");
    assert(cc.ok());
    assert_eq(p.run_bin(), 0);
}

// A runner started without an inherited jobserver makes its own of `--jobs` slots, one implicit, as
// `super-c test` does: its tests and the processes they start share that budget.
@test
fn a_runner_run_directly_makes_its_own_jobserver() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        "import stdlib;\n@test\nfn names_the_jobserver() {\n    let v = stdlib::getenv(\"SC_JOBSERVER\");\n    if v != null {\n        println(\"jobserver {}\", unsafe str::from_cstr(v));\n    }\n}\nfn main() i32 {\n    return 0;\n}\n",
    );
    assert(p.test_file("--quiet", "main.spc", "").ok(), "the runner builds and passes");
    let mut runner = String::new();
    runner.format_into("{}/build/debug/raw/__tests{}", p.dir(), unsafe str::from_cstr(cli::binext()));
    // An empty SC_JOBSERVER names no jobserver, as an unset one does. `--no-fork` shows the test's output.
    let r = cli::exe_env_in(&runner, p.dir(), "SC_JOBSERVER", "", "--jobs=3 --no-fork");
    assert(r.ok(), "the runner passes");
    assert(r.out_shows("jobserver 2,"), "the runner's jobserver has two slots beside the implicit one");
}

// A should_panic test passes only on a panic: a crash, or a nonzero exit such as a leak report's 23, fails it.
@test
fn should_panic_needs_a_panic() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import stdlib;
@test(should_panic)
fn crashes() {
  let p = stdlib::getenv("SC_NO_SUCH_VARIABLE");
  if unsafe *p == 'x' as char { println("x"); }
}
@test(should_panic)
fn exits() { unsafe stdlib::exit(23); }
@test(should_panic)
fn panics() { panic("boom"); }
fn main() i32 { return 0; }
)",
    );
    let r = p.test_file("", "main.spc", "");
    assert_eq(r.exit, 2);
    assert(r.out_shows("test main::crashes ... FAILED (expected a panic)"), "a crash is not a panic");
    assert(r.out_shows("test main::exits ... FAILED (expected a panic)"), "a nonzero exit is not a panic");
    assert(r.out_shows("exited with code 23"), "the report names the exit code");
    assert(r.out_shows("test main::panics ... ok (panicked as expected)"), "a panic passes");
    assert(r.out_shows("1 passed, 2 failed"), "tally");
}

// A child runs with every assignment its caller gives it or not at all: an environment list that does not
// apply whole (more than 8 with the harness's SC_LEAK_CHECK, one without `=`, an unclosed quote) starts
// nothing. A value in double quotes holds spaces.
@test
fn an_env_that_does_not_apply_whole_starts_nothing() {
    let mut cmd = format("\"{}\" --help", cli::superc_path());
    assert_eq(cli::run_with(cmd.cstr(), null, null, null, "SC_P1=1 SC_P2=2 SC_P3=3 SC_P4=4 SC_P5=5 SC_P6=6 SC_P7=7"), 0);
    assert_eq(
        cli::run_with(cmd.cstr(), null, null, null, "SC_P1=1 SC_P2=2 SC_P3=3 SC_P4=4 SC_P5=5 SC_P6=6 SC_P7=7 SC_P8=8"),
        -1,
    );
    assert_eq(cli::run_with(cmd.cstr(), null, null, null, "SC_P1"), -1);
    assert_eq(cli::run_with(cmd.cstr(), null, null, null, "SC_P1=\"a b\" SC_P2=2"), 0);
    assert_eq(cli::run_with(cmd.cstr(), null, null, null, "SC_P1=\"a b"), -1);
}

// A generic defined in one module, instantiated over a user struct held BY VALUE in another: the instance is
// re-homed to the user module and full-monomorphized there. -Werror is the placement proof.
// A zero-sized fixture, suite receiver or global env has no storage: the wrappers pass its address as the
// zero-sized sentinel, and the init and teardown still run.
@test
fn test_zero_sized_fixtures() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(struct S {}
extend S {
  @test_init
  fn init() S { println("suite init"); return S {}; }
  @test_free
  fn fin(self: &mut S) { panic("suite free ran"); }
  @test
  fn method(self: &mut S) { println("method ran"); }
}
struct M {}
@test_init
fn module_fx() M { return M {}; }
struct G {}
@test_init(global)
fn genv() G { return G {}; }
@test
fn uses_both(m: &mut M, g: &G) { panic("uses_both ran"); }
fn main() i32 { return 0; }
)",
    );
    let r = p.test_file("--quiet", "main.spc", "");
    assert_eq(r.exit, 2);
    assert(r.out_shows("suite init"), "the suite init ran");
    assert(r.out_shows("method ran"), "the suite test ran with its receiver");
    assert(r.out_shows("suite free ran"), "the suite teardown ran");
    assert(r.out_shows("uses_both ran"), "the module fixture and global env test ran");
}

// The relative paths of the objects under `dir`, with their bytes, in path order.
fn objects_of(dir: str, rel: str, out: &mut Vector<(String, String)>) {
    let mut d = fs::read_dir(format("{}{}", dir, rel).as_str()).unwrap();
    while let Some(Ok(e)) = d.next() {
        let r = format("{}/{}", rel, e.name);
        if e.kind == Option::<fs::FileKind>::Some(fs::FileKind::Dir) {
            objects_of(dir, &r, out);
        } else if e.name.ends_with(".o") {
            out.push((r.clone(), loader::read_file(format("{}{}", dir, r).as_str()).unwrap()));
        }
    }
}

// A build that replays a module's cached emission restores the module's LIR: the optimizer inlines its
// functions (`free` into `Box<a::S>`'s drop, `freed` into main) as a clean build does, so both write the same
// A replayed unit in a release build keeps every fact a clean build produces: Box<S> drop inlining,
// read-only slice view facts (`const_slots`), held-data lifetime past optimizer-defined local arrays,
// LIR inlining across statics/asserts/vectors/constant aggregates, side-effect summaries (`Sym.fx`),
// parameter byte-range summaries (`Sym.span`), and `@cold` marks (`Sym.cold`). Every object matches a
// cold release build byte for byte.
@test
fn replayed_units_match_a_clean_release_build() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"bin\"\nroot = \"src/main.spc\"\n");
    p.mkfile(
        "src/b.spc",
        M"(static mut FREED: i32 = 0;
static mut COUNT: i32 = 8;
static mut BASE: i32 = 2;
static mut SEED: u32 = 0;
pub static mut N: i32 = 1;
static mut K: i32 = 3;

pub struct S {
    pub n: i32,
}

extend S as Free {
    pub fn free(self: &mut Self) {
        unsafe FREED = unsafe FREED + self.n;
    }
}

pub fn freed() i32 {
    return unsafe FREED;
}

@noinline
pub fn sum_slice(xs: []u32) u32 {
    let mut s: u32 = 0;
    for v in xs {
        s += v;
    }
    return s;
}

pub fn count() i32 {
    return unsafe COUNT;
}

pub fn two() i32 {
    return unsafe BASE;
}

pub fn tag(n: usize) str<'static> {
    assert(n < 8, "tag index");
    return "held";
}

pub fn mix(a: []u32) u32 {
    let mut s: u32 = unsafe SEED;
    for i in 0..a.len() {
        s ^= a[i];
    }
    return s;
}

pub struct P5 {
    a: i64,
    b: i64,
    c: i64,
    d: i64,
    e: i64,
}

@noinline
pub fn sum_p5(p: P5) i64 {
    return p.a + p.b * 3 + p.c * 7 + p.d * 11 + p.e * 13;
}

pub fn pick_p5(k: i64) i64 {
    return sum_p5(P5 { a: 1, b: 2, c: 3, d: 4, e: 5 }) + k;
}

@noinline
pub fn bump_n() {
    unsafe N += 1;
}

pub struct Pair {
    pub a: u32,
    pub b: u32,
}

@noinline
pub fn bump_u32(x: &mut u32) {
    *x += 3;
}

@cold
pub fn slow(x: i32) i32 {
    let k = unsafe K;
    return x * k + x / k - (x ^ k) + x % 7 * k;
}
)",
    );
    let head = M"(import b;

static mut A: [u32; 16] = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16];

@noinline
fn test_box() i32 {
    {
        let _b = Box::<b::S>::new(b::S { n: 3 });
    }
    return b::freed() - 3;
}

@noinline
fn test_views() i32 {
    let t: [u32; 6] = [1, 2, 3, 4, 5, 6];
    return b::sum_slice(t[0..6]) as i32 - 21;
}

@noinline
fn pick_arr(i: u32) u32 {
    let t: [u32; 8] = [3, 1, 4, 1, 5, 9, 2, 6];
    return t[(i & 7) as usize];
}

@noinline
fn test_pick() i32 {
    return pick_arr(5) as i32 + b::count() - 17;
}

@noinline
fn test_inl() i32 {
    return b::two() + b::tag(1).len() as i32 - 6;
}

@noinline
fn test_vec() i32 {
    return (b::mix(unsafe A[0..16]) - 16) as i32;
}

@noinline
fn test_cdata() i32 {
    let f: fn(i64) i64 = b::pick_p5;
    return (b::pick_p5(3) + f(1) - 278) as i32;
}

@noinline
fn test_fx() i32 {
    let x = unsafe b::N;
    b::bump_n();
    return unsafe b::N - x - 1;
}

@noinline
fn field(p: &mut b::Pair) u32 {
    p.a += 1;
    b::bump_u32(&mut p.b);
    p.a += 1;
    return p.a;
}

@noinline
fn test_span() i32 {
    let mut p = b::Pair { a: 1, b: 2 };
    return (field(&mut p) + p.b) as i32 - 8;
}

@noinline
fn test_cold() i32 {
    return b::slow(5) - 25;
}
)";
    let body = "test_box() + test_views() + test_pick() + test_inl() + test_vec() + test_cdata() + test_fx() + test_span() + test_cold()";
    p.mkfile("src/main.spc", format("{}\nfn main() i32 {{\n    return {};\n}}\n", head, body).as_str());
    let root = p.dir();
    let args = "build --profile=release -o bin";
    assert(cli::superc_in(root, args).ok(), "the first build");
    p.mkfile("src/main.spc", format("{}\nfn main() i32 {{\n    return {} + 1 - 1;\n}}\n", head, body).as_str());
    let r = cli::superc_env_in(root, "SC_NATIVE_STATS", "1", args);
    assert(r.ok() && r.out_shows("native: b replayed"), "the build after an edit of main replays b");
    assert_eq(p.run_bin(), 0);
    let raw = format("{}/build/release/raw", root);
    let mut kept = Vector::<(String, String)>::new();
    objects_of(&raw, "", &mut kept);
    let c = cli::superc_env_in(root, "SC_NO_TU_CACHE", "1 SC_NO_EMIT_CACHE=1", args);
    assert(c.ok(), "the clean build");
    let mut clean = Vector::<(String, String)>::new();
    objects_of(&raw, "", &mut clean);
    kept.sort();
    clean.sort();
    assert_eq(kept.len(), clean.len());
    for i in 0..kept.len() {
        assert(kept[i].0.as_str() == clean[i].0.as_str(), clean[i].0.as_str());
        assert(kept[i].1.as_str() == clean[i].1.as_str(), clean[i].0.as_str());
    }
    assert_eq(p.run_bin(), 0);
}

// A function the seed pass does not predict (`late`, which only the instance `G<i32>`'s `free` names) is
// added by the build's demand, not one of its module's own items: a build that replays the module's cached
// emission and no longer demands it links with no reference to the constant it reads.
@test
fn a_replayed_module_holds_no_function_only_an_earlier_build_demanded() {
    let p = cli::proj_new();
    p.mkfile(
        "a.spc",
        "const K: i32 = 7;\n\nstatic mut FREED: i32 = 0;\n\npub struct G<T> {\n    pub v: T,\n}\n\n@noinline\nfn late() i32 {\n    return K;\n}\n\nextend<T> G<T> as Free {\n    pub fn free(self: &mut Self) {\n        unsafe FREED = unsafe FREED + late();\n    }\n}\n\npub fn freed() i32 {\n    return unsafe FREED;\n}\n",
    );
    p.mkfile(
        "main.spc",
        "import a;\n\nfn main() i32 {\n    {\n        let _g = a::G::<i32> { v: 3 };\n    }\n    return a::freed() - 7;\n}\n",
    );
    let args = "build main.spc -o bin";
    assert(cli::superc_in(p.dir(), args).ok(), "the first build");
    assert_eq(p.run_bin(), 0);
    p.mkfile("main.spc", "import a;\n\nfn main() i32 {\n    return a::freed() + 5;\n}\n");
    let r = cli::superc_in(p.dir(), args);
    if !r.ok() {
        r.show();
    }
    assert(r.ok(), "the build that no longer demands `late`");
    assert_eq(p.run_bin(), 5);
}

// The per-TU cache replays a module's emitted C while its own import closure is unchanged, but the
// safepoints in that C follow coroutine reachability, which any module in the package can change: a
// launched body added in main must reach the loop of a module main imports on the next build.
@test
fn tu_cache_follows_coroutine_reachability() {
    let p = cli::proj_new();
    p.mkfile(
        "work.spc",
        M"(pub fn spin(n: i64) i64 {
    let mut t: i64 = 0;
    for i in 0..n {
        t = t + i;
    }
    return t;
}
)",
    );
    p.mkfile(
        "main.spc",
        M"(import std::parallel::runtime as rt;
import std::parallel::sync as sync;
import work;

fn main() i32 {
    rt::set_worker_count(1);
    let wg = sync::WaitGroup::new();
    wg.add(1);
    let wa = wg.clone();
    launch fn() {
        wa.done();
    };
    wg.wait();
    rt::shutdown();
    return (work::spin(10) - 45) as i32;
}
)",
    );
    let r = p.compile("main.spc");
    assert(r.ok());
    assert(!p.gen_has("work.c", "__sc_spc"), "a loop no launched body reaches gets no safepoint");
    // The same module set and the same import closure for work.spc: only main's launched body changes.
    p.mkfile(
        "main.spc",
        M"(import std::parallel::runtime as rt;
import std::parallel::sync as sync;
import work;

fn main() i32 {
    rt::set_worker_count(1);
    let wg = sync::WaitGroup::new();
    wg.add(1);
    let wa = wg.clone();
    launch fn() {
        let _ = work::spin(10);
        wa.done();
    };
    wg.wait();
    rt::shutdown();
    return (work::spin(10) - 45) as i32;
}
)",
    );
    let r2 = p.compile("main.spc");
    assert(r2.ok());
    assert(p.gen_has("work.c", "__sc_spc"), "the rebuilt program reaches the loop from a launched body");
}

// A struct an extern signature reaches keeps its declared order, and the signature may sit in a module
// outside the import closure of the struct's module: adding one in main must rebuild the code of the
// module main imports, which reads the struct's fields.
@test
fn tu_cache_follows_c_reachable_layouts() {
    let p = cli::proj_new();
    p.mkfile(
        "a.spc",
        "pub struct S { pub a: u8, pub b: u64 }\n@noinline\npub fn get_b(s: &S) u64 {\n    return s.b;\n}\n",
    );
    p.mkfile(
        "main.spc",
        "import a;\nfn main() i32 {\n    let s = a::S { a: 1, b: 77 };\n    return a::get_b(&s) as i32 - 77;\n}\n",
    );
    assert(cli::superc_in(p.dir(), "build main.spc -o bin").ok(), "the native build");
    assert_eq(p.run_bin(), 0);
    p.mkfile(
        "main.spc",
        "import a;\nextern \"C\" {\n    fn sc_keeps(s: *const a::S);\n}\nfn main() i32 {\n    let s = a::S { a: 1, b: 77 };\n    return a::get_b(&s) as i32 - 77;\n}\n",
    );
    assert(cli::superc_in(p.dir(), "build main.spc -o bin").ok(), "the native rebuild");
    assert_eq(p.run_bin(), 0);
}

// Module `m`'s own object in the debug build of the project at `root`.
fn debug_obj(root: str, m: str) String {
    return loader::read_file(format("{}/build/debug/raw/{}.o", root, m).as_str()).unwrap_or(String::new());
}

// Whether module `m`'s object of the last debug build at `root` is the one a build without the per-TU
// cache writes; that build leaves its own objects.
fn obj_as_uncached(root: str, m: str) bool {
    let warm = debug_obj(root, m);
    let r = cli::superc_env_in(root, "SC_NO_TU_CACHE", "1 SC_NO_EMIT_CACHE=1", "build -o bin");
    let cold = debug_obj(root, m);
    return warm.len() != 0 && r.ok() && warm.equals(&cold);
}

// The dyn calls a module's shard lowers on another worker reach the table words the build keeps
// (`Package::absorb_from` merges `dyn_used`): both methods stay, and the program runs.
@test
fn a_dyn_table_keeps_the_words_of_calls_lowered_in_parallel() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"bin\"\nroot = \"src/main.spc\"\n");
    p.mkfile(
        "src/shape.spc",
        "pub interface Shape {\n    fn area(self: &Self) u64;\n    fn name_len(self: &Self) u64;\n}\n",
    );
    p.mkfile(
        "src/sq.spc",
        "import shape;\n\npub struct Sq {\n    pub s: u64,\n}\n\nextend Sq as shape::Shape {\n    pub fn area(self: &Self) u64 {\n        return self.s * self.s;\n    }\n\n    pub fn name_len(self: &Self) u64 {\n        return 2;\n    }\n}\n\npub struct Tri {\n    pub b: u64,\n}\n\nextend Tri as shape::Shape {\n    pub fn area(self: &Self) u64 {\n        return self.b / 2;\n    }\n\n    pub fn name_len(self: &Self) u64 {\n        return 3;\n    }\n}\n",
    );
    p.mkfile(
        "src/user.spc",
        "import shape;\n\n@noinline\npub fn total(d: &dyn shape::Shape) u64 {\n    return d.area() + d.name_len();\n}\n",
    );
    p.mkfile(
        "src/main.spc",
        cli::par_sized(
            "import sq;\nimport user;\n\nfn main() i32 {\n    let s = sq::Sq { s: 3 };\n    let t = sq::Tri { b: 8 };\n    return (user::total(&s) + user::total(&t)) as i32;\n}\n",
        ).as_str(),
    );
    let env = format("1 SC_CEMIT_STATS=1 {}", cli::NO_JOBSERVER);
    let r = cli::superc_env_in(p.dir(), "SC_NATIVE_STATS", &env, "build --profile=release --jobs=4 -o bin");
    assert(
        r.ok() && r.out_shows(", 4 workers") && r.out_shows("dyn tables: 0 method words cleared"),
        "both methods stay",
    );
    assert_eq(p.run_bin(), 18);
}

// A dyn table's words follow the dyn calls of every module, also of a replayed one, whose held record lists
// them (`lir::hold::Rec.dyns`): the table of a replayed module gets back the method a recompiled caller now
// calls, and keeps it when that caller is replayed in turn.
@test
fn tu_cache_follows_the_table_words_dyn_calls_read() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"bin\"\nroot = \"src/main.spc\"\n");
    p.mkfile(
        "src/shape.spc",
        "pub interface Shape {\n    fn area(self: &Self) u64;\n    fn name_len(self: &Self) u64;\n}\n",
    );
    p.mkfile(
        "src/sq.spc",
        "import shape;\n\npub struct Sq {\n    pub s: u64,\n}\n\nextend Sq as shape::Shape {\n    pub fn area(self: &Self) u64 {\n        return self.s * self.s;\n    }\n\n    pub fn name_len(self: &Self) u64 {\n        return 2;\n    }\n}\n\npub struct Tri {\n    pub b: u64,\n}\n\nextend Tri as shape::Shape {\n    pub fn area(self: &Self) u64 {\n        return self.b / 2;\n    }\n\n    pub fn name_len(self: &Self) u64 {\n        return 3;\n    }\n}\n",
    );
    let user = "import shape;\n\n@noinline\npub fn total(d: &dyn shape::Shape) u64 {\n    return d.area()";
    let main = "import sq;\nimport user;\n\nfn main() i32 {\n    let t = sq::Tri { b: 8 };\n    let s = sq::Sq { s: ";
    let main_end = " };\n    return (user::total(&s) + user::total(&t)) as i32;\n}\n";
    p.mkfile("src/user.spc", format("{};\n}}\n", user).as_str());
    p.mkfile("src/main.spc", format("{}3{}", main, main_end).as_str());
    let root = p.dir();
    let r0 = cli::superc_env_in(root, "SC_NATIVE_STATS", "1", "build --profile=release -o bin");
    assert(r0.ok() && r0.out_shows("dyn tables: 2 method words cleared"), "the first build clears name_len");
    assert_eq(p.run_bin(), 13);
    p.mkfile("src/user.spc", format("{} + d.name_len();\n}}\n", user).as_str());
    let r = cli::superc_env_in(root, "SC_NATIVE_STATS", "1", "build --profile=release -o bin");
    if !(r.ok() && r.out_shows("native: sq replayed")) {
        r.show();
    }
    assert(
        r.ok() && r.out_shows("native: sq replayed") && r.out_shows("dyn tables: 0 method words cleared"),
        "sq is replayed",
    );
    assert_eq(p.run_bin(), 18);
    p.mkfile("src/main.spc", format("{}4{}", main, main_end).as_str());
    let r2 = cli::superc_env_in(root, "SC_NATIVE_STATS", "1", "build --profile=release -o bin");
    if !(r2.ok() && r2.out_shows("native: user replayed")) {
        r2.show();
    }
    assert(
        r2.ok() && r2.out_shows("native: user replayed") && r2.out_shows("dyn tables: 0 method words cleared"),
        "user is replayed, its record keeps name_len",
    );
    assert_eq(p.run_bin(), 25);
}

// A dyn call of an interface of one conformance checks for that type's table (`CEmit::sole_slot`), and its
// section logs the interface's conformances (`tuc::method_surface`): a conformance added in a module the
// caller's module does not import compiles the caller again, and its objects are the uncached build's.
// The table of a replayed module's erasure gets its methods back: its instance shard is made again.
@test
fn tu_cache_follows_the_conformances_a_dyn_call_reads() {
    let p = cli::proj_new();
    let ci = "import shape;\n\npub struct Ci {\n    pub r: u64,\n}\n";
    let conf = "\nextend Ci as shape::Shape {\n    pub fn area(self: &Self) u64 {\n        return self.r + 1;\n    }\n}\n";
    let head = "import ci;\nimport sq;\nimport user;\n\nfn main() i32 {\n    let s = sq::Sq { s: 3 };\n    let c = ci::Ci { r: 20 };\n";
    p.mkfile("build.toml", "bin = \"bin\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/shape.spc", "pub interface Shape {\n    fn area(self: &Self) u64;\n}\n");
    p.mkfile(
        "src/user.spc",
        "import shape;\n\n@noinline\npub fn total(d: &dyn shape::Shape) u64 {\n    return d.area();\n}\n",
    );
    p.mkfile(
        "src/sq.spc",
        "import shape;\n\npub struct Sq {\n    pub s: u64,\n}\n\nextend Sq as shape::Shape {\n    pub fn area(self: &Self) u64 {\n        return self.s * self.s;\n    }\n}\n\npub fn erased(s: &Sq) &dyn shape::Shape {\n    return s;\n}\n",
    );
    p.mkfile("src/ci.spc", ci);
    p.mkfile("src/main.spc", format("{}    return (user::total(sq::erased(&s)) + c.r) as i32;\n}}\n", head).as_str());
    let root = p.dir();
    assert(cli::superc_in(root, "build -o bin").ok(), "the first build");
    assert_eq(p.run_bin(), 29);
    p.mkfile("src/ci.spc", format("{}{}", ci, conf).as_str());
    p.mkfile(
        "src/main.spc",
        format("{}    return (user::total(sq::erased(&s)) + user::total(&c)) as i32;\n}}\n", head).as_str(),
    );
    let r = cli::superc_env_in(root, "SC_NATIVE_STATS", "1", "build -o bin");
    if !(r.ok() && r.out_shows("native: user native") && r.out_shows("native: sq replayed")) {
        r.show();
    }
    assert(r.ok() && r.out_shows("native: user native") && r.out_shows("native: sq replayed"), "user compiles again");
    assert_eq(p.run_bin(), 30);
    assert(obj_as_uncached(root, "user"), "user's object is the uncached build's");
}

// The per-TU cache keys a module on the shapes of the modules it imports (their text outside the bodies
// only calls read), and its section lists the functions its bodies call with what it read of each
// (`tuc::dep_hash`): a body the Core IR inliner copied, the parameters a callee keeps. An edit of such a
// body rebuilds the module that read it, replays one that only imports the callee's module, and gives the
// objects a build without the cache gives.
@test
fn tu_cache_follows_the_callee_bodies_a_module_reads() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"bin\"\nroot = \"src/main.spc\"\n");
    let b0 = String::from_str(
        "pub static mut KEEP: *mut usize = null;\n\npub fn small(x: i32) i32 {\n    return x + 1;\n}\n\n@noinline\npub fn look(p: &mut usize) {\n    *p = *p + 0;\n}\n\n@noinline\npub fn other() {\n    unsafe {\n        if KEEP != null {\n            *KEEP = 100;\n        }\n    }\n}\n",
    );
    p.mkfile("src/b.spc", &b0);
    p.mkfile(
        "src/a.spc",
        "import b;\n\n@noinline\npub fn f() i32 {\n    return b::small(4);\n}\n\n@noinline\npub fn at(v: &[u64; 8], seed: usize) u64 {\n    let mut i: usize = seed % 8;\n    b::look(&mut i);\n    if i >= 8 {\n        return 0;\n    }\n    b::other();\n    return v[i];\n}\n",
    );
    p.mkfile("src/c.spc", "import b;\n\n@noinline\npub fn g() i32 {\n    return 10;\n}\n");
    p.mkfile(
        "src/main.spc",
        "import a;\nimport c;\n\nfn main() i32 {\n    let v: [u64; 8] = [1, 2, 3, 4, 5, 6, 7, 8];\n    return a::f() + c::g() + a::at(&v, 3) as i32 - 19;\n}\n",
    );
    let root = p.dir();
    assert(cli::superc_in(root, "build -o bin").ok(), "the first build");
    assert_eq(p.run_bin(), 0);
    // `a` inlines `small`; `c` imports `b` and calls none of it.
    p.mkfile("src/b.spc", b0.replace("x + 1", "x + 2").as_str());
    let r = cli::superc_env_in(root, "SC_NATIVE_STATS", "1", "build -o bin");
    assert(r.ok(), "the build after the edit of `small`");
    assert(r.out_shows("native: c replayed"), "a module that reads no edited body replays");
    assert(r.out_shows("native: a native"), "the module that inlined `small` compiles again");
    assert_eq(p.run_bin(), 1);
    assert(obj_as_uncached(root, "a"), "`a` after the edit of `small`");
    // `look` keeps the pointer `other` writes through: `a` checks the index again after `other`.
    p.mkfile(
        "src/b.spc",
        b0.replace("    *p = *p + 0;\n", "    *p = *p + 0;\n    unsafe KEEP = p as *mut usize;\n").as_str(),
    );
    assert(cli::superc_in(root, "build -o bin").ok(), "the build after the edit of `look`");
    let run = p.run_bin_env("");
    assert(run.exit != 0 && run.out_shows("index out of bounds"), "the index `other` wrote is checked");
    assert(obj_as_uncached(root, "a"), "`a` after the edit of `look`");
}

// A loop the Core IR inliner copies keeps the safepoint its callee's coroutine reachability gives: a
// launched body that stops calling `spin` rebuilds the module that inlined it, whose own reachability
// does not change.
@test
fn tu_cache_follows_the_reachability_of_an_inlined_callee() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"bin\"\nroot = \"src/main.spc\"\n");
    p.mkfile(
        "src/work.spc",
        "pub fn spin(n: i64) i64 {\n    let mut t: i64 = 0;\n    for i in 0..n {\n        t = t + i;\n    }\n    return t;\n}\n",
    );
    p.mkfile("src/mid.spc", "import work;\n\n@noinline\npub fn twice(n: i64) i64 {\n    return work::spin(n) * 2;\n}\n");
    let main = String::from_str(
        M"(import std::parallel::runtime as rt;
import std::parallel::sync as sync;
import mid;
import work;

fn main() i32 {
    rt::set_worker_count(1);
    let wg = sync::WaitGroup::new();
    wg.add(1);
    let wa = wg.clone();
    launch fn() {
        let _ = work::spin(10);
        wa.done();
    };
    wg.wait();
    rt::shutdown();
    return (mid::twice(10) - 90) as i32;
}
)",
    );
    p.mkfile("src/main.spc", &main);
    let root = p.dir();
    assert(cli::superc_in(root, "build -o bin").ok(), "the first build");
    assert_eq(p.run_bin(), 0);
    p.mkfile("src/main.spc", main.replace("        let _ = work::spin(10);\n", "").as_str());
    assert(cli::superc_in(root, "build -o bin").ok(), "the build after the edit of main");
    assert_eq(p.run_bin(), 0);
    assert(obj_as_uncached(root, "mid"), "`mid` after `spin` left the launched body");
}

// A wasm C tree carries its C library (`std::rt::libc`, `std::rt::libm`), whose functions define the C
// functions a C compiler may make of a loop or of another call: `__units_nobuiltin` lists its units, which
// compile with `-fno-builtin`, and `__units` the others. A host's tree has no such list.
@test
fn wasm_c_library_units_are_a_list_of_their_own() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", "fn main() i32 {\n    println(\"{}\", 3);\n    return 0;\n}\n");
    let root = p.dir();
    assert(cli::superc_in(root, "build --target=wasm --emit-c").ok());
    let raw = format("{}/build/debug/raw", root);
    let lib = cli::read_text(format("{}/__units_nobuiltin", raw).as_str());
    let units = cli::read_text(format("{}/__units", raw).as_str());
    for f in ["std/rt/libc.c\n", "std/rt/libm.c\n"] {
        assert(lib.as_str().contains(f) && !units.as_str().contains(f), f);
    }
    for u in lib.as_str().lines() {
        assert(u.starts_with("std/rt/libc") || u.starts_with("std/rt/libm"), u);
        assert(cli::read_text(format("{}/{}", raw, u).as_str()).len() != 0, u);
    }
    assert(units.len() != 0 && !units.as_str().contains("std/rt/lib"), units.as_str());
    assert(cli::superc_in(root, "build --emit-c --out-dir=host").ok());
    assert(cli::read_text(format("{}/host/debug/raw/__units", root).as_str()).len() != 0, "the host's units");
    assert(cli::read_text(format("{}/host/debug/raw/__units_nobuiltin", root).as_str()).len() == 0, "the host's list");
}

// A small program's C tree compiles its module, instance and registry units as one unit: `__sc_unity.c`
// includes them, and `__units` names it alone (no member of it).
@test
fn small_program_compiles_as_one_unit() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/util.spc", "@noinline\npub fn three() i32 {\n    return 3;\n}\n");
    p.mkfile(
        "src/main.spc",
        "import util;\n\nfn main() i32 {\n    let mut v = Vector::<i32>::new();\n    v.push(util::three());\n    return v[0];\n}\n",
    );
    let root = p.dir();
    assert(cli::superc_in(root, "build --emit-c").ok());
    let unity = cli::read_text(format("{}/build/debug/raw/__sc_unity.c", root).as_str());
    assert(
        unity.contains("#include \"main.c\"") && unity.contains("#include \"util.c\""),
        "the unit includes the modules",
    );
    let units = cli::read_text(format("{}/build/debug/raw/__units", root).as_str());
    assert(units.contains("__sc_unity.c\n") && !units.contains("main.c"), "only the unit compiles");
    if cli::has_cc() {
        assert(p.cc_build_plain("").ok(), "the C compiler builds the tree");
        assert_eq(p.run_bin(), 3);
    }
}

// A program over the one-unit limit compiles its small units in packs: `__sc_pack<k>.c` includes them,
// `__units` names the pack (no member of it), and `__sc_shards` records the pack count.
@test
fn small_units_compile_in_packs() {
    let _unit = cli::set_env("SC_UNITY_MAX", "1"); // over the limit: no `__sc_unity.c`
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/util.spc", "@noinline\npub fn three() i32 {\n    return 3;\n}\n");
    p.mkfile("src/main.spc", "import util;\n\nfn main() i32 {\n    return util::three();\n}\n");
    let root = p.dir();
    assert(cli::superc_in(root, "build --emit-c").ok());
    let pack = cli::read_text(format("{}/build/debug/raw/__sc_pack0.c", root).as_str());
    assert(
        pack.contains("#include \"main.c\"") && pack.contains("#include \"util.c\""),
        "the pack includes the modules",
    );
    assert(cli::read_text(format("{}/build/debug/raw/__sc_shards", root).as_str()).contains("\npacks\t1\n"));
    let units = cli::read_text(format("{}/build/debug/raw/__units", root).as_str());
    assert(units.contains("__sc_pack0.c\n") && !units.contains("main.c"), "only the pack compiles");
}

// A constant's value may come from a function of another module that the type check runs: the per-TU
// cache keys each module on the values the evaluations computed for the constants of the modules of its
// closure (`tuc::ce_sites`, `Package.ce_vals`). An edit that changes one rebuilds the module whose types
// hold the value and replays a module outside its importers' closures; so does an edit of another
// function.
@test
fn tu_cache_follows_the_functions_a_constant_runs() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"bin\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/b.spc", "pub fn helper(x: u64) u64 {\n    return x * 3;\n}\n");
    p.mkfile("src/c.spc", "@noinline\npub fn g() i32 {\n    return 1;\n}\n");
    p.mkfile("src/d.spc", "@noinline\npub fn k() i32 {\n    return 1;\n}\n");
    p.mkfile(
        "src/main.spc",
        "import b;\nimport c;\nimport d;\n\nconst K: u64 = b::helper(4);\n\nfn main() i32 {\n    return sizeof([u8; K as usize]) as i32 - 14 + c::g() + d::k();\n}\n",
    );
    let root = p.dir();
    assert(cli::superc_in(root, "build -o bin").ok(), "the first build");
    assert_eq(p.run_bin(), 0);
    p.mkfile("src/b.spc", "pub fn helper(x: u64) u64 {\n    return x * 5;\n}\n");
    let r0 = cli::superc_env_in(root, "SC_NATIVE_STATS", "1", "build -o bin");
    assert(
        r0.ok() && r0.out_shows("native: main native") && r0.out_shows("native: d replayed"),
        "main compiles, d replays",
    );
    assert_eq(p.run_bin(), 8);
    p.mkfile("src/c.spc", "@noinline\npub fn g() i32 {\n    return 2;\n}\n");
    let r = cli::superc_env_in(root, "SC_NATIVE_STATS", "1", "build -o bin");
    assert(r.ok() && r.out_shows("native: d replayed"), "d replays after an edit of c");
    assert_eq(p.run_bin(), 9);
    assert(obj_as_uncached(root, "main"), "main's object is the uncached build's");
}

// A constant counts by its value, not by the functions computing it ran (`Package.ce_vals`): an edit of
// a `const fn` that keeps the value replays the importers of the constant's module; one that changes it
// rebuilds them.
// A module's key reads the items its code reaches, not its imports' whole text, and its section names
// another module's declarations by name and offset (`driver::tuc`, `dref`): a constant's new value
// rebuilds only its readers, and a function or a method added or removed above the rest moves no other
// module.
@test
fn tu_cache_replays_the_importers_that_read_no_changed_item() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"bin\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/a.spc", a_lib(4, "", "").as_str());
    p.mkfile(
        "src/u.spc",
        "import a;\n\npub fn uses_f() u64 {\n    let q = a::P { x: a::f(1) };\n    return q.get();\n}\n",
    );
    p.mkfile("src/v.spc", "import a;\n\npub fn uses_k() u64 {\n    return a::K;\n}\n");
    p.mkfile(
        "src/main.spc",
        "import u;\nimport v;\n\nfn main() i32 {\n    return (u::uses_f() + v::uses_k()) as i32;\n}\n",
    );
    let root = p.dir();
    assert(cli::superc_in(root, "build -o bin").ok(), "the first build");
    assert_eq(p.run_bin(), 6);
    p.mkfile("src/a.spc", a_lib(5, "", "").as_str());
    let r = cli::superc_env_in(root, "SC_NATIVE_STATS", "1", "build -o bin");
    assert(
        r.ok() && !r.out_shows("native: u native") && r.out_shows("native: v native"),
        "the new value rebuilds its reader alone",
    );
    assert_eq(p.run_bin(), 7);
    let twice = "// Twice `v`, through a closure.\npub fn twice(v: u64) u64 {\n    let h = |y: u64| y * 2;\n    return h(v);\n}\n\n";
    let half = "    pub fn half(self: &Self) u64 {\n        return self.x / 2;\n    }\n\n";
    p.mkfile("src/a.spc", a_lib(5, twice, half).as_str());
    let r2 = cli::superc_env_in(root, "SC_NATIVE_STATS", "1", "build -o bin");
    assert(
        r2.ok() && !r2.out_shows("native: u native") && !r2.out_shows("native: v native"),
        "a function and a method added above move no importer",
    );
    assert_eq(p.run_bin(), 7);
    assert(
        obj_as_uncached(root, "v") && obj_as_uncached(root, "main") && obj_as_uncached(root, "a"),
        "the replayed objects are the uncached build's",
    );
    // The uncached build removed the image: one build records it again.
    assert(cli::superc_in(root, "build -o bin").ok(), "the build that records the image");
    p.mkfile("src/a.spc", a_lib(5, "", "").as_str());
    let r3 = cli::superc_env_in(root, "SC_NATIVE_STATS", "1", "build -o bin");
    assert(
        r3.ok() && !r3.out_shows("native: u native") && !r3.out_shows("native: v native"),
        "their removal moves none",
    );
    assert_eq(p.run_bin(), 7);
    assert(
        obj_as_uncached(root, "v") && obj_as_uncached(root, "main") && obj_as_uncached(root, "a"),
        "the replayed objects are still the uncached build's",
    );
}

// A build without the optimizer that replays a unit gives its symbols the facts its lowering gave them
// (`lir::hold::defs`), which the native keys of the other objects read: an edit of `e` builds `main`'s
// object alone, not the instances that call the runtime's functions too.
@test
fn tu_cache_keeps_the_facts_of_a_replayed_units_symbols() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"bin\"\nroot = \"src/main.spc\"\n");
    p.mkfile(
        "src/m1.spc",
        "pub fn run() u64 {\n    let mut v = Vector::<u64>::new();\n    for i in 0..10u64 {\n        v.push(i);\n    }\n    return v[3];\n}\n",
    );
    p.mkfile("src/e.spc", "pub fn e() u64 {\n    return 1;\n}\n");
    p.mkfile("src/main.spc", "import m1;\nimport e;\n\nfn main() i32 {\n    return (m1::run() + e::e()) as i32;\n}\n");
    let root = p.dir();
    assert(cli::superc_in(root, "build -o bin").ok(), "the first build");
    assert_eq(p.run_bin(), 4);
    p.mkfile("src/e.spc", "pub fn e() u64 {\n    return 2;\n}\n");
    let r = cli::superc_env_in(root, "SC_NATIVE_STATS", "1", "build -o bin");
    assert(r.ok() && objects_built(r.text()) == 1, r.text());
    assert_eq(p.run_bin(), 5);
    assert(obj_as_uncached(root, "main"), "main's object is the uncached build's");
}

// The number of objects the native stats line of output `t` shows built, not reused; -1 for none.
const fn objects_built(t: str) i64 {
    let k = t.find(" refused, ");
    if k < 0 {
        return -1;
    }
    let rest = t.slice(k as usize + 10, t.len());
    let a = rest.find(" objects, ");
    let b = rest.find(" of them reused");
    if a <= 0 || b <= a {
        return -1;
    }
    let n = rest.slice(0, a as usize).parse_u64().unwrap_or(0);
    let m = rest.slice(a as usize + 10, b as usize).parse_u64().unwrap_or(0);
    return n as i64 - m as i64;
}

// Module `a` of `tu_cache_replays_the_importers_that_read_no_changed_item`: constant `K` of value `k`,
// after the text `head`, and the text `meth` first in the extend of `P`.
fn a_lib(k: u64, head: str, meth: str) String {
    return format(
        "{}pub const K: u64 = {};\n\npub struct P {{\n    pub x: u64,\n}}\n\nextend P {{\n{}    pub fn get(self: &Self) u64 {{\n        return self.x;\n    }}\n}}\n\npub fn f(v: u64) u64 {{\n    let g = |y: u64| y + 1;\n    return g(v);\n}}\n",
        head,
        k,
        meth,
    );
}

@test
fn tu_cache_keys_a_constant_by_its_value() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"bin\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/b.spc", "pub const fn helper(x: u64) u64 {\n    return x * 3;\n}\n");
    p.mkfile("src/a.spc", "import b;\n\npub const K: u64 = b::helper(4);\n");
    p.mkfile("src/main.spc", "import a;\n\nfn main() i32 {\n    return a::K as i32 - 12;\n}\n");
    let root = p.dir();
    assert(cli::superc_in(root, "build -o bin").ok(), "the first build");
    assert_eq(p.run_bin(), 0);
    p.mkfile("src/b.spc", "pub const fn helper(x: u64) u64 {\n    let y = x * 3;\n    return y;\n}\n");
    let r0 = cli::superc_env_in(root, "SC_NATIVE_STATS", "1", "build -o bin");
    assert(
        r0.ok() && r0.out_shows("native: main replayed") && r0.out_shows("native: a replayed"),
        "the same value replays a and main",
    );
    assert_eq(p.run_bin(), 0);
    p.mkfile("src/b.spc", "pub const fn helper(x: u64) u64 {\n    return x * 5;\n}\n");
    let r = cli::superc_env_in(root, "SC_NATIVE_STATS", "1", "build -o bin");
    assert(r.ok() && r.out_shows("native: main native"), "another value rebuilds main");
    assert_eq(p.run_bin(), 8);
    assert(obj_as_uncached(root, "main"), "main's object is the uncached build's");
}

// The prover's facts may come from a callee's body in another module (`param_writes`: a parameter whose
// address the body takes is no longer the argument): the per-TU cache keys a module on the bounds checks
// proved in it (`Package.prove_fd`), so a callee edit that takes such an address puts the caller's check
// back.
@test
fn tu_cache_follows_the_bounds_checks_the_prover_removed() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"bin\"\nroot = \"src/main.spc\"\n");
    let b0 = String::from_str(
        "@noinline\npub fn idx(n: usize, w: &mut usize) usize\n    requires n > 0\n    ensures |r| r < n\n{\n    *w = 0;\n    return n - 1;\n}\n",
    );
    p.mkfile("src/b.spc", &b0);
    p.mkfile(
        "src/a.spc",
        "import b;\n\n@noinline\npub fn at(v: &[u64; 8]) u64 {\n    let mut w: usize = 0;\n    let n: usize = 8;\n    let i = b::idx(n, &mut w);\n    return v[i];\n}\n",
    );
    p.mkfile(
        "src/main.spc",
        "import a;\n\nfn main() i32 {\n    let v: [u64; 8] = [1, 2, 3, 4, 5, 6, 7, 8];\n    return a::at(&v) as i32 - 8;\n}\n",
    );
    let root = p.dir();
    assert(cli::superc_in(root, "build -o bin").ok(), "the first build");
    assert_eq(p.run_bin(), 0);
    let before = debug_obj(root, "a");
    p.mkfile(
        "src/b.spc",
        b0.replace("    *w = 0;\n", "    let q = &n as *const usize;\n    *w = unsafe *q - n;\n").as_str(),
    );
    assert(cli::superc_in(root, "build -o bin").ok(), "the build after the edit");
    assert_eq(p.run_bin(), 0);
    assert(!debug_obj(root, "a").equals(&before), "the caller's check is back");
    assert(obj_as_uncached(root, "a"), "a's object is the uncached build's");
}

// The proof record keys a module on the shapes of the modules it imports and lists the functions of other
// modules whose bodies its proofs read (`@d` lines: `param_writes`, a parameter whose address the callee
// takes): a callee edit that does so proves the caller again, which now fails.
@test
fn proof_record_follows_the_callee_bodies_a_proof_reads() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"bin\"\nroot = \"src/main.spc\"\n");
    let b0 = String::from_str(
        "@noinline\npub fn idx(n: usize, w: &mut usize) usize\n    requires n > 0\n    ensures |r| r < n\n{\n    *w = 0;\n    return n - 1;\n}\n",
    );
    p.mkfile("src/b.spc", &b0);
    p.mkfile(
        "src/a.spc",
        "import b;\n\n@noinline\npub fn need(k: usize) usize\n    requires k < 8\n{\n    return k;\n}\n\n@noinline\npub fn at() usize {\n    let mut w: usize = 0;\n    let n: usize = 8;\n    let i = b::idx(n, &mut w);\n    return need(i);\n}\n",
    );
    p.mkfile("src/main.spc", "import a;\n\nfn main() i32 {\n    return a::at() as i32 - 7;\n}\n");
    let root = p.dir();
    assert(cli::superc_in(root, "build -o bin").ok(), "the first build");
    assert_eq(p.run_bin(), 0);
    p.mkfile(
        "src/b.spc",
        b0.replace("    *w = 0;\n", "    let q = &n as *const usize;\n    *w = unsafe *q - n;\n").as_str(),
    );
    let r = cli::superc_in(root, "build -o bin");
    assert(!r.ok() && r.out_shows("cannot prove the 'requires' of 'need' at this call"), "the caller is proved again");
}

// Each body's `@d` lines are what its own proofs read, whatever bodies one prover proved before it: one
// worker and two write the same proof record (an answer of `ends` that an earlier body's proof gave read
// bodies the later one then would not list).
@test
fn proof_record_is_the_same_with_one_worker() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"bin\"\nroot = \"src/main.spc\"\n");
    p.mkfile(
        "src/main.spc",
        cli::par_sized(
            "import std::platform::process;\n\nfn main() i32 {\n    let a = process::exe_path();\n    let b = process::current_dir();\n    let argv: [str; 2] = [\"true\", \"x\"];\n    let r = process::spawn(process::Command::new(argv));\n    return (a.is_ok() && b.is_ok() && r.is_ok()) as i32 - 1;\n}\n",
        ).as_str(),
    );
    let root = p.dir();
    let r1 = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", "build --jobs=1 --out-dir=one");
    assert(r1.ok() && r1.out_shows(", 1 workers"), "one worker");
    let r2 = cli::superc_env_in(
        root,
        "SC_CEMIT_STATS",
        format("1 {}", cli::NO_JOBSERVER).as_str(),
        "build --jobs=2 --out-dir=two",
    );
    assert(r2.ok() && r2.out_shows(", 2 workers"), "two workers");
    let one = loader::read_file(format("{}/one/debug/raw/__sc_prove", root).as_str()).unwrap();
    let two = loader::read_file(format("{}/two/debug/raw/__sc_prove", root).as_str()).unwrap();
    assert(one.as_str() == two.as_str(), one.as_str());
}

// A downstream struct invariant that starts reaching a raw-pointer-reading `spec fn` in another module
// (`omi_set_of`) must invalidate that spec function's cached proof in both `__sc_prove` and `.prove/`.
@test
fn proof_record_tracks_omi_invariants() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"bin\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/c.spc", "pub spec fn at(p: *mut u64) u64 {\n    return unsafe *p;\n}\n");
    p.mkfile("src/b.spc", "import c;\npub struct T {\n    p: *mut u64,\n}\n");
    p.mkfile("src/main.spc", "import b;\nfn main() i32 { return 0; }\n");
    let root = p.dir();
    let cache = format("{}/cache", root);
    let _env = cli::set_env("SC_CACHE_DIR", &cache);
    assert(cli::superc_in(root, "build --out-dir=out1 -o bin").ok(), "first build caches c.spc");
    p.mkfile("src/b.spc", "import c;\npub struct T\n    invariant c::at(self.p) == 7\n{\n    p: *mut u64,\n}\n");
    // Verify both the local out-dir cache and a fresh out-dir hitting shared `SC_CACHE_DIR`.
    for cmd in ["build --out-dir=out1 -o bin", "build --out-dir=out2 -o bin"] {
        let r = cli::superc_in(root, cmd);
        assert(
            !r.ok() && r.out_shows("cannot prove that this read of an invariant lies inside a block it holds"),
            "c.spc is re-proved when b.spc's invariant reaches c::at",
        );
    }
}

// Proof keys are independent of module load order (`ModuleId`), share across `debug`/`release` when no
// module reads `PROFILE`, normalize `prove-steps = 4000000` to the default, and ignore unread CTFE body
// folds in imported modules.
@test
fn proof_record_ignores_import_order_profile_and_default_steps() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"bin\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/c.spc", "pub const fn k() u64 { return 1; }\n");
    p.mkfile(
        "src/b.spc",
        "import c;\npub fn unread_fold() u64 { return c::k() + 1; }\npub fn ok(x: u64) u64 requires x < 10 ensures |r| r == x { return x; }\n",
    );
    p.mkfile(
        "src/a.spc",
        "import b;\npub fn use_ok(x: u64) u64 requires x < 10 ensures |r| r == x { return b::ok(x); }\n",
    );
    p.mkfile("src/d.spc", "pub fn twice(x: u64) u64 requires x < 100 ensures |r| r == x + x { return x * 2; }\n");
    p.mkfile(
        "src/main.spc",
        "import a;\nimport d;\nfn main() i32 { return (a::use_ok(3) + d::twice(4)) as i32 - 11; }\n",
    );
    let root = p.dir();
    let cache = format("{}/cache", root);
    let _env = cli::set_env("SC_CACHE_DIR", &cache);
    assert(cli::superc_in(root, "build --out-dir=o1 -o bin").ok(), "cold debug build");
    // Reorder imports in main: only main re-proves (a, b, c, d, std all hit).
    p.mkfile(
        "src/main.spc",
        "import d;\nimport a;\nfn main() i32 { return (a::use_ok(3) + d::twice(4)) as i32 - 11; }\n",
    );
    let r_ord = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", "build --out-dir=o1 -o bin");
    assert(r_ord.ok() && r_ord.out_shows("prove: 1 to prove,"), "reordering imports re-proves only main");
    // Release profile shares `.prove/` with debug (only `__std::build` has no bodies and differs).
    let r_rel = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", "build --profile=release --out-dir=o2 -o bin_r");
    assert(r_rel.ok() && r_rel.out_shows("prove: 1 to prove,"), "release hits debug proof records");
    // Default `prove-steps = 4000000` matches unset (`0`).
    p.mkfile("build.toml", "bin = \"bin\"\nroot = \"src/main.spc\"\nprove-steps = 4000000\n");
    let r_ps = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", "build --out-dir=o3 -o bin_ps");
    assert(r_ps.ok() && r_ps.out_shows("prove: 0 to prove,"), "default prove-steps hits cache");
    // Editing a `const fn` used only in an unread body fold in `b` re-proves only `c` and `b`.
    p.mkfile("src/c.spc", "pub const fn k() u64 { return 2; }\n");
    let r_ce = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", "build --out-dir=o3 -o bin_ps");
    assert(r_ce.ok() && r_ce.out_shows("prove: 2 to prove,"), "unread body CTFE does not invalidate a or main");
}

// A module that reads `PROFILE` gets a profile-specific proof key, so a proof that only holds in `debug`
// is re-proved and rejected under `release`.
@test
fn proof_record_tracks_profile_when_read() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"bin\"\nroot = \"src/main.spc\"\n");
    p.mkfile(
        "src/b.spc",
        "pub fn val() u64 ensures |r| r == 1 { if PROFILE == \"debug\" { return 1; } else { return 2; } }\n",
    );
    p.mkfile("src/main.spc", "import b;\nfn main() i32 { return b::val() as i32 - 1; }\n");
    let root = p.dir();
    let cache = format("{}/cache", root);
    let _env = cli::set_env("SC_CACHE_DIR", &cache);
    assert(cli::superc_in(root, "build --profile=debug --out-dir=o1 -o b1").ok(), "debug build holds");
    let r = cli::superc_in(root, "build --profile=release --out-dir=o2 -o b2");
    assert(!r.ok() && r.out_shows("cannot prove this 'ensures' clause"), "release build re-proves and fails");
}

// Truncated or 0-byte `__sc_prove` and `.prove/<key>` files fail the `!end <hash>` integrity check and
// fall back to a full re-proof without silently losing prover facts.
@test
fn proof_record_rejects_truncated_records() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"bin\"\nroot = \"src/main.spc\"\n");
    p.mkfile(
        "src/main.spc",
        "@noinline\nfn f(a: &[u64; 4], i: usize) u64 requires i < 4 { assert(i < 4); return a[i]; }\nfn main() i32 { let a: [u64; 4] = [1, 2, 3, 4]; return f(&a, 2) as i32 - 3; }\n",
    );
    let root = p.dir();
    let cache = format("{}/cache", root);
    let _env = cli::set_env("SC_CACHE_DIR", &cache);
    assert(cli::superc_in(root, "build --out-dir=o1 -o b1").ok(), "warm cache");
    let pdir = format("{}/.prove", cache.as_str());
    let names = du::list_dir(&pdir, false).unwrap_or(Vector::<String>::new());
    for i in 0..names.len() {
        let nm = names.at(i).as_str();
        if !nm.starts_with(".") {
            p.mkfile(format("cache/.prove/{}", nm).as_str(), "");
        }
    }
    let r_sh = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", "build --out-dir=o2 -o b2");
    assert(r_sh.ok() && r_sh.out_shows(", 0 from the proof record,"), "0-byte shared records are rejected");
    let rec_path = format("{}/o2/debug/raw/__sc_prove", root);
    let orig = loader::read_file(&rec_path).unwrap();
    p.mkfile("o2/debug/raw/__sc_prove", orig.as_str().slice(0, orig.len() / 2));
    let _ = fs::unlink(format("{}/o2/debug/.emit_stamp", root).as_str());
    let r_tr = cli::superc_env_in(root, "SC_CEMIT_STATS", "1 SC_NO_CACHE=1", "build --out-dir=o2 -o b2");
    assert(r_tr.ok() && r_tr.out_shows(", 0 from the proof record,"), "truncated __sc_prove is rejected");
}

// Proof keys of unchanged user modules stay identical across `build` and `test --no-run` even when
// modules contain closures (unassigned recursion components), struct/fn-pointer `const` items (whose
// CTFE value hashes must not depend on `ModuleId`), or when another module instantiates a new prelude
// generic (`u256`).
@test
fn proof_record_shares_across_closures_const_items_and_tests() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"bin\"\nroot = \"src/main.spc\"\n");
    p.mkfile(
        "src/m1.spc",
        "pub struct Pair { pub a: u64, pub b: u64 }\npub fn id_u64(x: u64) u64 { return x; }\npub fn inc(x: u64) u64 requires x < 100 ensures |r| r == x + 1 { assert(x < 100); return x + 1; }\npub const P: Pair = Pair { a: 1, b: 2 };\npub const F: fn(u64) u64 = id_u64;\npub fn clo_add(x: u64) u64 { let add = |v: u64| v.wrapping_add(2); return add(x); }\npub fn run(x: u64) u64 requires x < 10 ensures |r| r == x + 1 { return inc(x); }\n",
    );
    p.mkfile(
        "src/m2.spc",
        "import m1;\npub fn use_m1(x: u64) u64 requires x < 10 ensures |r| r == x + 2 { return m1::run(x) + 1; }\n",
    );
    p.mkfile(
        "src/main.spc",
        "import m1;\nimport m2;\nfn main() i32 { return (m2::use_m1(1) + m1::P.b + m1::F(0) + m1::clo_add(0)) as i32 - 7; }\n",
    );
    p.mkfile(
        "tests/m_test.spc",
        "import m2;\nimport m1;\n@test\nfn t_use() {\n    let w = u256::from_u64(3);\n    let clo = |x: u64| x.wrapping_add(1);\n    assert_eq(m2::use_m1(1) + clo(0) + m1::P.a, 5);\n    assert(w == u256::from_u64(3));\n}\n",
    );
    let root = p.dir();
    let cache = format("{}/cache", root);
    let _env = cli::set_env("SC_CACHE_DIR", &cache);
    assert(cli::superc_in(root, "build --out-dir=o1 -o bin").ok(), "cold build");
    // Reorder imports, add a closure, and instantiate `u256` in main: `m1` and `m2` must still hit.
    p.mkfile(
        "src/main.spc",
        "import m2;\nimport m1;\nfn main() i32 { let _w = u256::from_u64(5); let clo = |x: u64| x.wrapping_add(1); return (m2::use_m1(1) + clo(1)) as i32 - 5; }\n",
    );
    let r_chg = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", "build --out-dir=o2 -o bin2");
    assert(
        r_chg.ok() && (r_chg.out_shows("prove: 1 to prove,") || r_chg.out_shows("prove: 2 to prove,")),
        "closures, const items, and u256 in main must not invalidate m1 or m2",
    );
    // `test --no-run` builds `test-bin` and `__tests`: both must hit the cached proof records of m1 and m2.
    let r_tst = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", "test --no-run --out-dir=o3");
    assert(r_tst.ok(), "test --no-run succeeds");
    // Verify the exact proof key recorded for `src/m1.spc` in `o1` is present in `o3/test/raw/__sc_prove`.
    let rec_bin = loader::read_file(format("{}/o1/debug/raw/__sc_prove", root).as_str()).unwrap();
    let rec_tst = loader::read_file(format("{}/o3/test/raw/__sc_prove", root).as_str()).unwrap();
    let mut m1_key = String::new();
    for line in rec_bin.as_str().split("\n") {
        if line.starts_with("p ") && line.ends_with(" src/m1.spc") {
            let rest = line.slice(2, line.len());
            let sp = rest.find(" ");
            if sp > 0 {
                m1_key = String::from_str(rest.slice(0, sp as usize));
                break;
            }
        }
    }
    assert(m1_key.len() > 0, "found m1 proof key in build record");
    let needle = format("{} ", m1_key.as_str());
    assert(rec_tst.as_str().contains(&needle), "test runner __sc_prove reuses the exact m1 proof key from build");
}

// Body-only edits to a function with `requires`/`ensures` (even adding another `return` statement that
// lowers an extra `CT_ENSURES` site) keep `ir::chash::contract_hash` unchanged, so importers that do
// not read that body keep the exact same proof key; editing the contract clause changes the key.
@test
fn proof_record_ir_contract_early_cutoff_and_invalidation() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"bin\"\nroot = \"src/main.spc\"\n");
    p.mkfile(
        "src/lib.spc",
        "pub fn clamp(x: i32) i32 requires x >= 0 ensures |r| r >= 0 && r <= 10 {\n    if x > 10 { return 10; }\n    return x;\n}\npub fn id_pos(x: i32) i32 requires x >= 0 ensures |r| r == x {\n    return x;\n}\n",
    );
    p.mkfile(
        "src/mid.spc",
        "import lib;\npub fn use_id(x: i32) i32 requires x >= 0 ensures |r| r == x {\n    assert(x >= 0);\n    return lib::id_pos(x);\n}\n",
    );
    p.mkfile("src/main.spc", "import lib;\nimport mid;\nfn main() i32 { return lib::clamp(5) + mid::use_id(2) - 7; }\n");
    let root = p.dir();
    let cache = format("{}/cache", root);
    let _env = cli::set_env("SC_CACHE_DIR", &cache);
    assert(cli::superc_in(root, "build --out-dir=o1 -o bin").ok(), "cold build");
    let key_of = |out_dir: str| {
        let rec = loader::read_file(format("{}/{}/debug/raw/__sc_prove", root, out_dir).as_str()).unwrap();
        for line in rec.as_str().split("\n") {
            if line.starts_with("p ") && line.ends_with(" src/mid.spc") {
                let rest = line.slice(2, line.len());
                let sp = rest.find(" ");
                if sp > 0 {
                    return String::from_str(rest.slice(0, sp as usize));
                }
            }
        }
        return String::new();
    };
    let k1 = key_of("o1");
    assert(k1.len() > 0, "found mid proof key in o1");
    // Body-only edit to `clamp` adding a second early return: contract surface is unchanged.
    p.mkfile(
        "src/lib.spc",
        "pub fn clamp(x: i32) i32 requires x >= 0 ensures |r| r >= 0 && r <= 10 {\n    if x == 0 { return 0; }\n    if x > 10 { return 10; }\n    return x;\n}\npub fn id_pos(x: i32) i32 requires x >= 0 ensures |r| r == x {\n    return x;\n}\n",
    );
    assert(cli::superc_in(root, "build --out-dir=o2 -o bin").ok(), "body-only edit build");
    let k2 = key_of("o2");
    assert(k1.as_str() == k2.as_str(), "body-only edit with extra return keeps importer proof key identical");
    // Contract-clause edit to `clamp`: contract surface changes, so importer proof key changes.
    p.mkfile(
        "src/lib.spc",
        "pub fn clamp(x: i32) i32 requires x >= 0 ensures |r| r >= 0 && r <= 20 {\n    if x == 0 { return 0; }\n    if x > 10 { return 10; }\n    return x;\n}\npub fn id_pos(x: i32) i32 requires x >= 0 ensures |r| r == x {\n    return x;\n}\n",
    );
    assert(cli::superc_in(root, "build --out-dir=o3 -o bin").ok(), "contract edit build");
    let k3 = key_of("o3");
    assert(k3.len() > 0 && k3.as_str() != k1.as_str(), "contract clause edit invalidates importer proof key");
}

// Subset-independent full-module `std` proof records (`SC_PROVE_FULL_STD`) and the read-only
// bundled `prove/` fallback (`SC_STD_PROVE_DIR`): a cold build of a different program with an
// empty `SC_CACHE_DIR` reuses the pre-generated `std` records across different `bc_lazy` subsets
// and loads their proved facts cleanly.
@test
fn proof_record_full_std_and_bundled_dir_reuses_across_subsets() {
    let p = cli::proj_new();
    p.mkfile("seed.spc", "fn main() i32 { return 0; }\n");
    p.mkfile(
        "app.spc",
        "fn main() i32 {\n    let o: Option<i32> = Some(7);\n    let r: Result<i32, i32> = Ok(o.unwrap_or(0));\n    let b = Box::<i32>::new(r.unwrap_or(0));\n    let mut sum = 0;\n    for i in 0..3 {\n        sum += i;\n    }\n    return *b - 7 + sum - 3;\n}\n",
    );
    let root = p.dir();
    let bcache = format("{}/bcache", root);
    let ecache = format("{}/ecache", root);
    let r_seed = cli::superc_env_in(
        root,
        "SC_PROVE_FULL_STD",
        format("std::option,std::result,std::range,std::box,std::error SC_CACHE_DIR={}", bcache.as_str()).as_str(),
        "build seed.spc -o seed_bin",
    );
    assert(r_seed.ok(), "full-std seed build succeeds");
    let bdir = format("{}/.prove", bcache.as_str());
    assert(du::is_dir(&bdir), "full-std seed populates .prove");
    let r_app = cli::superc_env_in(
        root,
        "SC_STD_PROVE_DIR",
        format("{} SC_CACHE_DIR={} SC_CEMIT_STATS=1", bdir.as_str(), ecache.as_str()).as_str(),
        "build app.spc -o bin",
    );
    assert(r_app.ok(), "cold user build against bundled prove/ succeeds");
    // All 5 seeded prelude modules (plus non-lazy rt modules) hit the bundled read-only prove/ dir
    // despite app.spc reaching a completely different bc_lazy subset than seed.spc.
    let out_s = unsafe str::from_cstr(r_app.out);
    let pk = out_s.find("prove: ");
    assert(pk >= 0, "prove stats printed");
    let rest = out_s.slice(pk as usize + 7, out_s.len());
    let sp1 = rest.find(" to prove, ");
    assert(sp1 > 0, "to-prove count present");
    let to_prove = rest.slice(0, sp1 as usize).parse_i64().unwrap_or(999);
    let rest2 = rest.slice(sp1 as usize + 11, rest.len());
    let sp2 = rest2.find(" from the proof record,");
    assert(sp2 > 0, "from-record count present");
    let from_rec = rest2.slice(0, sp2 as usize).parse_i64().unwrap_or(0);
    assert(
        from_rec >= 5 && to_prove > 0,
        "cold user build skips seeded bundled std modules via subset-independent records",
    );
    assert_eq(p.run_bin(), 0);
}

// Adding `launch` must not invalidate non-launch full-module `std` proof records: codegen-only
// `inst_ticks` is omitted from `ir::chash::body_hash`, so prelude interface shells keep the same
// hash and non-prelude `std` `fkeys` hit across non-launch and `launch` builds.
@test
fn proof_record_launch_reuses_std_full_records() {
    let p = cli::proj_new();
    p.mkfile("a.spc", "import std::parallel::runtime;\nfn main() i32 { return 0; }\n");
    p.mkfile("b.spc", "import std::parallel::runtime;\nfn main() i32 { launch || {}; return 0; }\n");
    let root = p.dir();
    let ra = cli::superc_in(root, "build a.spc -o a_bin");
    assert(ra.ok(), "non-launch build succeeds");
    let rb = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", "build b.spc -o b_bin");
    assert(rb.ok(), "launch build succeeds");
    let out_s = unsafe str::from_cstr(rb.out);
    let pk = out_s.find("prove: ");
    assert(pk >= 0, "prove stats printed");
    let rest = out_s.slice(pk as usize + 7, out_s.len());
    let sp1 = rest.find(" to prove, ");
    assert(sp1 > 0, "to-prove count present");
    let rest2 = rest.slice(sp1 as usize + 11, rest.len());
    let sp2 = rest2.find(" from the proof record,");
    assert(sp2 > 0, "from-record count present");
    let from_rec = rest2.slice(0, sp2 as usize).parse_i64().unwrap_or(0);
    assert(from_rec >= 15, "launch build reuses non-launch std proof records");
}

// Shared `SC_CACHE_DIR/.obj` std native object cache: a cold release build in a separate directory
// reuses std native objects compiled by an earlier build of a different program, producing a
// byte-identical binary to a completely uncached build.
@test
fn shared_std_obj_cache_reuses_std_objects_across_cold_builds() {
    let p = cli::proj_new();
    p.mkfile(
        "dir_a/a.spc",
        "import std::slice;\nimport std::map;\nfn main() i32 {\n    let mut v = Vector::<i32>::new();\n    v.push(4);\n    v.push(2);\n    v.as_mut_slice().sort();\n    let mut m = Map::<i32, i32>::new();\n    m.insert(1, v[0]);\n    return m.get(&1).map(|x: &i32| *x).unwrap_or(0) - 2;\n}\n",
    );
    p.mkfile(
        "dir_b/b.spc",
        "import std::slice;\nimport std::map;\nfn main() i32 {\n    let mut v = Vector::<i32>::new();\n    v.push(9);\n    v.push(5);\n    v.as_mut_slice().sort();\n    let mut m = Map::<i32, i32>::new();\n    m.insert(7, v[0]);\n    return m.get(&7).map(|x: &i32| *x).unwrap_or(0) - 5;\n}\n",
    );
    let root = p.dir();
    let cache = format("{}/cache", root);
    let dir_a = format("{}/dir_a", root);
    let dir_b = format("{}/dir_b", root);
    let r_a = cli::superc_env_in(
        &dir_a,
        "SC_CACHE_DIR",
        format("{} SC_NATIVE_STATS=1", cache.as_str()).as_str(),
        "release a.spc -o a_bin",
    );
    assert(r_a.ok(), "first release build populates SC_CACHE_DIR/.obj");
    let odir = format("{}/.obj", cache.as_str());
    assert(du::is_dir(&odir), "SC_CACHE_DIR/.obj directory created");
    let r_b = cli::superc_env_in(
        &dir_b,
        "SC_CACHE_DIR",
        format("{} SC_NATIVE_STATS=1", cache.as_str()).as_str(),
        "release b.spc -o b_bin",
    );
    assert(r_b.ok(), "cold release build in dir_b succeeds");
    let built_a = objects_built(unsafe str::from_cstr(r_a.out));
    let built_b = objects_built(unsafe str::from_cstr(r_b.out));
    assert(built_a >= 10 && built_b >= 0 && built_b <= 3, "reuses cached std native objects across cold builds");
    let exe = format("{}/b_bin{}", dir_b.as_str(), unsafe str::from_cstr(cli::binext()));
    let warm = loader::read_file(&exe).unwrap_or(String::new());
    let r_cold = cli::superc_env_in(
        &dir_b,
        "SC_NO_CACHE",
        "1 SC_NO_TU_CACHE=1 SC_NO_EMIT_CACHE=1",
        "release b.spc -o b_bin",
    );
    assert(r_cold.ok(), "uncached release build in dir_b succeeds");
    let cold = loader::read_file(&exe).unwrap_or(String::new());
    assert(warm.len() != 0 && warm.equals(&cold), "shared .obj cache produces byte-identical binary");
}

// A fold inside a function's body reaches that function's code alone (`Package.ce_breads`): a copy of
// the function follows the functions the fold ran (`tuc::dep_hash`), and a module that calls another
// function of its module replays.
@test
fn tu_cache_follows_what_a_copied_body_evaluates() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"bin\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/c.spc", "pub const fn h() u64 {\n    return 2;\n}\n");
    p.mkfile(
        "src/b.spc",
        "import c;\n\npub fn f() u64 {\n    return c::h() + 1;\n}\n\n@noinline\npub fn g() u64 {\n    return 4;\n}\n",
    );
    p.mkfile("src/d.spc", "import b;\n\n@noinline\npub fn k() u64 {\n    return b::g();\n}\n");
    p.mkfile("src/main.spc", "import b;\nimport d;\n\nfn main() i32 {\n    return (b::f() + d::k()) as i32 - 7;\n}\n");
    let root = p.dir();
    assert(cli::superc_in(root, "build -o bin").ok(), "the first build");
    assert_eq(p.run_bin(), 0);
    p.mkfile("src/c.spc", "pub const fn h() u64 {\n    return 5;\n}\n");
    let r = cli::superc_env_in(root, "SC_NATIVE_STATS", "1", "build -o bin");
    assert(r.ok() && r.out_shows("native: d replayed"), "d calls no function whose body ran h");
    assert(r.out_shows("native: main native"), "main, which copies f, compiles again");
    assert_eq(p.run_bin(), 3);
    assert(obj_as_uncached(root, "main"), "main's object is the uncached build's");
}

// A splice of a callee spells none of its locations (its statements take the call's): an edit that moves
// the callee down a line replays the caller in a build whose LIR optimizer does not run (`tuc::dep_hash`
// hashes the line of a feature clone only).
@test
fn tu_cache_replays_a_caller_across_a_line_move_of_a_spliced_callee() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"bin\"\nroot = \"src/main.spc\"\n");
    let b0 = String::from_str("pub fn twice(i: usize) usize {\n    let j = i + 1;\n    return j * 2;\n}\n");
    p.mkfile("src/b.spc", &b0);
    p.mkfile(
        "src/main.spc",
        "import b;\n\nfn main(args: Vector<str>) i32 {\n    return b::twice(args.len()) as i32;\n}\n",
    );
    let root = p.dir();
    assert(cli::superc_in(root, "build -o bin").ok(), "the first build");
    assert_eq(p.run_bin(), 4);
    p.mkfile("src/b.spc", format("// moved\n{}", b0).as_str());
    let r = cli::superc_env_in(root, "SC_NATIVE_STATS", "1", "build -o bin");
    assert(r.ok() && r.out_shows("native: main replayed"), "main replays");
    assert_eq(p.run_bin(), 4);
    assert(obj_as_uncached(root, "main"), "main's object is the uncached build's");
}

// An inlined callee spells its locations: an edit that moves `small` down a line, two modules away from
// its caller's code, compiles the caller again in a build whose LIR optimizer runs (`tuc::reach_mix` hashes
// each function's line), so its failed assertion names the line a build without caches names.
@test
fn tu_cache_follows_the_line_of_an_inlined_callee() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"bin\"\nroot = \"src/main.spc\"\n");
    let b0 = String::from_str(
        "@noinline\npub fn first(x: i32) i32 {\n    return x;\n}\n\npub fn small(v: &[i32; 4], i: usize) i32 {\n    assert(i < 4, \"in range\");\n    return v[i];\n}\n",
    );
    p.mkfile("src/b.spc", &b0);
    p.mkfile(
        "src/a.spc",
        "import b;\n\n@noinline\npub fn f(i: usize) i32 {\n    let v: [i32; 4] = [1, 2, 3, 4];\n    return b::small(&v, i);\n}\n",
    );
    p.mkfile(
        "src/main.spc",
        "import a;\nimport b;\n\nfn main(args: Vector<str>) i32 {\n    return a::f(args.len() + 8) + b::first(0);\n}\n",
    );
    let root = p.dir();
    assert(cli::superc_in(root, "build --profile=release -o bin").ok(), "the first build");
    assert(p.run_bin_env("").out_shows("b.spc:7"), "the assertion's line");
    p.mkfile("src/b.spc", b0.replace("    return x;\n", "    let y = x;\n    return y;\n").as_str());
    assert(cli::superc_in(root, "build --profile=release -o bin").ok(), "the build after the edit");
    assert(p.run_bin_env("").out_shows("b.spc:8"), "the moved assertion's line");
}

// A replayed unit's record holds the signature of each function its callers may not inline: a call
// through such a function's address that the optimizer of another unit makes direct reads it
// (`lv::call_fits`).
@test
fn tu_cache_keeps_the_signature_of_a_replayed_function() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"bin\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/b.spc", "@noinline\npub fn g(x: i32) i32 {\n    return x * 3;\n}\n");
    let m0 = String::from_str(
        "import b;\n\nfn apply(f: fn(i32) i32, x: i32) i32 {\n    return f(x);\n}\n\nfn main(args: Vector<str>) i32 {\n    return apply(b::g, args.len() as i32);\n}\n",
    );
    p.mkfile("src/main.spc", &m0);
    let root = p.dir();
    assert(cli::superc_in(root, "build --profile=release -o bin").ok(), "the first build");
    assert_eq(p.run_bin(), 3);
    p.mkfile("src/main.spc", m0.replace("as i32);", "as i32 + 1);").as_str());
    let r = cli::superc_env_in(root, "SC_NATIVE_STATS", "1", "build --profile=release -o bin");
    assert(r.ok() && r.out_shows("native: b replayed"), "b replays");
    assert_eq(p.run_bin(), 6);
}

// An optimizing build keeps each optimizer job's result with what the job read (`lir::ocache`, the tree's
// `.opt_cache`): a job that reads the same takes the result, also in a module that compiles again; a job
// whose inlined callee changed runs the passes. The program is the uncached build's, and a build without
// the per-TU cache removes the entries.
// Whether output `t` reports that every optimizer job took its result (`optimizer: <n> bodies, <n> of them
// reused`).
const fn all_reused(t: str) bool {
    return not_reused(t) == 0;
}

// How many bodies of the build that printed `t` (`SC_NATIVE_STATS`) took no result of an earlier build's
// optimizer; -1 without the line.
const fn not_reused(t: str) i64 {
    let head = "optimizer: ";
    let k = t.find(head);
    if k < 0 {
        return -1;
    }
    let rest = t.slice(k as usize + head.len(), t.len());
    let sp = rest.find(" bodies, ");
    let of = rest.find(" of them reused");
    if sp <= 0 || of <= sp + 9 {
        return -1;
    }
    let n = rest.slice(0, sp as usize).parse_i64().unwrap_or(-1);
    let u = rest.slice(sp as usize + 9, of as usize).parse_i64().unwrap_or(-1);
    if n < 0 || u < 0 {
        return -1;
    }
    return n - u;
}

@test
fn opt_cache_reuses_the_results_of_jobs_that_read_the_same() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"bin\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/b.spc", "pub fn k() i32 {\n    return 4;\n}\n");
    let m0 = String::from_str(
        "import b;\n\n@noinline\nfn f(x: i32) i32 {\n    return x * b::k();\n}\n\nfn main(args: Vector<str>) i32 {\n    return f(args.len() as i32);\n}\n",
    );
    p.mkfile("src/main.spc", &m0);
    let root = p.dir();
    assert(cli::superc_in(root, "build --profile=release -o bin").ok(), "the first build");
    assert_eq(p.run_bin(), 4);
    let oc = format("{}/build/release/raw/.opt_cache", root);
    assert(du::is_dir(&oc), "an optimizing build writes the entries");
    // A function added after the others: `main` compiles again, and its other bodies read what they did;
    // each one's job runs the passes too and finds the entry's result (`SC_OPT_CACHE_VERIFY`).
    p.mkfile("src/main.spc", format("{}\n@noinline\npub fn h() i32 {{\n    return 2;\n}}\n", m0.as_str()).as_str());
    let r = cli::superc_env_in(root, "SC_NATIVE_STATS", "1 SC_OPT_CACHE_VERIFY=1", "build --profile=release -o bin");
    assert(
        r.ok() && r.out_shows("native: main native") && r.out_shows("optimizer: ") && !r.out_shows(", 0 of them reused"),
        "the unchanged bodies take their results",
    );
    assert_eq(p.run_bin(), 4);
    // Lines inserted above every function: without debug information the keys read no line's value, so
    // each body takes its result.
    p.mkfile(
        "src/main.spc",
        format(
            "import b;\n\n\n// moved\n{}\n@noinline\npub fn h() i32 {{\n    return 2;\n}}\n",
            m0.as_str().slice(10, m0.len()),
        ).as_str(),
    );
    let r2 = cli::superc_env_in(root, "SC_NATIVE_STATS", "1", "build --profile=release -o bin");
    assert(
        r2.ok() && r2.out_shows("native: main native") && all_reused(unsafe str::from_cstr(r2.out)),
        "the moved bodies take their results",
    );
    assert_eq(p.run_bin(), 4);
    // `k` gives another value: `f`, which inlines it, runs the passes.
    p.mkfile("src/b.spc", "pub fn k() i32 {\n    return 5;\n}\n");
    assert(cli::superc_in(root, "build --profile=release -o bin").ok(), "the build after the callee's edit");
    assert_eq(p.run_bin(), 5);
    let exe = format("{}/bin{}", root, unsafe str::from_cstr(cli::binext()));
    let warm = loader::read_file(&exe).unwrap_or(String::new());
    assert(
        cli::superc_env_in(root, "SC_NO_TU_CACHE", "1 SC_NO_EMIT_CACHE=1", "build --profile=release -o bin").ok(),
        "the build without caches",
    );
    let cold = loader::read_file(&exe).unwrap_or(String::new());
    assert(warm.len() != 0 && warm.equals(&cold), "the program is the uncached build's");
    assert(!du::is_dir(&oc), "a build without the per-TU cache removes the entries");
}

// The optimizer's entries of a replayed unit's bodies stay (`ocache::Cache::keep_key`): after a build that
// compiles `d` alone, an edit of `h` that keeps its code compiles `a`, `b` and `c` again, and only `h`'s
// body runs the passes; each other body's entry is checked against the passes (`SC_OPT_CACHE_VERIFY`).
@test
fn opt_cache_keeps_the_entries_of_replayed_units() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"bin\"\nroot = \"src/main.spc\"\n");
    p.mkfile(
        "src/c.spc",
        "@noinline\npub fn h(x: u64) u64 {\n    return x * 2 + 1;\n}\n\n@noinline\npub fn other() u64 {\n    return 4;\n}\n",
    );
    p.mkfile("src/b.spc", "import c;\n\n@noinline\npub fn g(x: u64) u64 {\n    return c::h(x) + 1;\n}\n");
    p.mkfile("src/a.spc", "import b;\n\n@noinline\npub fn f(x: u64) u64 {\n    return b::g(x) + 1;\n}\n");
    p.mkfile("src/d.spc", "import c;\n\n@noinline\npub fn k() u64 {\n    return c::other();\n}\n");
    p.mkfile("src/main.spc", "import a;\nimport d;\n\nfn main() i32 {\n    return (a::f(5) + d::k()) as i32;\n}\n");
    let root = p.dir();
    assert(cli::superc_in(root, "build --profile=release -o bin").ok(), "the first build");
    p.mkfile("src/d.spc", "import c;\n\n@noinline\npub fn k() u64 {\n    return c::other() + 1;\n}\n");
    let r = cli::superc_env_in(root, "SC_NATIVE_STATS", "1", "build --profile=release -o bin");
    assert(r.ok() && r.out_shows("native: d native") && r.out_shows("native: a replayed"), "d compiles, a replays");
    p.mkfile(
        "src/c.spc",
        "@noinline\npub fn h(x: u64) u64 {\n    let y = x * 2;\n    return y + 1;\n}\n\n@noinline\npub fn other() u64 {\n    return 4;\n}\n",
    );
    let r2 = cli::superc_env_in(root, "SC_NATIVE_STATS", "1 SC_OPT_CACHE_VERIFY=1", "build --profile=release -o bin");
    assert(
        r2.ok() && r2.out_shows("native: a native") && not_reused(unsafe str::from_cstr(r2.out)) == 1,
        "only the edited body runs the passes",
    );
    assert_eq(p.run_bin(), 18);
}

// A generic body parses after its module's declarations (`Parser::parse_deferred`) and is no part of the
// module's shape: an edit that adds nodes to it compiles the module that calls it and replays the one that
// calls only a declaration after it, whose id the edit keeps (and which no inliner copies: its line moves);
// the program is the uncached build's.
@test
fn tu_cache_replays_an_importer_across_a_generic_body_edit() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"bin\"\nroot = \"src/main.spc\"\n");
    p.mkfile(
        "src/c.spc",
        "pub fn pick<T>(a: T, b: T) T {\n    return b;\n}\n\n@noinline\npub fn other() u64 {\n    return 4;\n}\n",
    );
    p.mkfile("src/b.spc", "import c;\n\n@noinline\npub fn g(x: u64) u64 {\n    return c::pick(x, 7);\n}\n");
    p.mkfile("src/d.spc", "import c;\n\n@noinline\npub fn k() u64 {\n    return c::other();\n}\n");
    p.mkfile("src/main.spc", "import b;\nimport d;\n\nfn main() i32 {\n    return (b::g(5) + d::k()) as i32;\n}\n");
    let root = p.dir();
    assert(cli::superc_in(root, "build -o bin").ok(), "the first build");
    assert_eq(p.run_bin(), 11);
    p.mkfile(
        "src/c.spc",
        "pub fn pick<T>(a: T, b: T) T {\n    let _ = b;\n    return a;\n}\n\n@noinline\npub fn other() u64 {\n    return 4;\n}\n",
    );
    let r = cli::superc_env_in(root, "SC_NATIVE_STATS", "1", "build -o bin");
    assert(r.ok() && r.out_shows("native: b native") && r.out_shows("native: d replayed"), "b compiles, d replays");
    assert_eq(p.run_bin(), 9);
    let exe = format("{}/bin{}", root, unsafe str::from_cstr(cli::binext()));
    let warm = loader::read_file(&exe).unwrap_or(String::new());
    assert(
        cli::superc_env_in(root, "SC_NO_TU_CACHE", "1 SC_NO_EMIT_CACHE=1", "build -o bin").ok(),
        "the build without caches",
    );
    let cold = loader::read_file(&exe).unwrap_or(String::new());
    assert(warm.len() != 0 && warm.equals(&cold), "the program is the uncached build's");
}

// A build whose LIR optimizer runs keys a module on the shapes of its imports and on what its functions
// reach (`tuc::reach_mix`): an edit of a body the optimizer inlines two modules away compiles the module
// that inlines it, which does not import the edited one, and replays a module that imports it without
// calling the edited function; the program is the one a build without caches gives.
@test
fn tu_cache_follows_what_an_optimized_module_reaches() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"bin\"\nroot = \"src/main.spc\"\n");
    p.mkfile(
        "src/c.spc",
        "pub fn h(x: u64) u64 {\n    return x * 2 + 1;\n}\n\npub fn other() u64 {\n    return 4;\n}\n",
    );
    p.mkfile("src/b.spc", "import c;\n\npub fn g(x: u64) u64 {\n    return c::h(x) + 1;\n}\n");
    p.mkfile("src/a.spc", "import b;\n\npub fn f(x: u64) u64 {\n    return b::g(x) + 1;\n}\n");
    p.mkfile("src/d.spc", "import c;\n\npub fn k() u64 {\n    return c::other();\n}\n");
    p.mkfile("src/main.spc", "import a;\nimport d;\n\nfn main() i32 {\n    return (a::f(5) + d::k()) as i32;\n}\n");
    let root = p.dir();
    assert(cli::superc_in(root, "build --profile=release -o bin").ok(), "the first build");
    assert_eq(p.run_bin(), 17);
    p.mkfile(
        "src/c.spc",
        "pub fn h(x: u64) u64 {\n    return x * 3 + 1;\n}\n\npub fn other() u64 {\n    return 4;\n}\n",
    );
    let r = cli::superc_env_in(root, "SC_NATIVE_STATS", "1", "build --profile=release -o bin");
    assert(r.ok() && r.out_shows("native: a native") && r.out_shows("native: d replayed"), "a compiles, d replays");
    assert_eq(p.run_bin(), 22);
    let exe = format("{}/bin{}", root, unsafe str::from_cstr(cli::binext()));
    let warm = loader::read_file(&exe).unwrap_or(String::new());
    assert(
        cli::superc_env_in(root, "SC_NO_TU_CACHE", "1 SC_NO_EMIT_CACHE=1", "build --profile=release -o bin").ok(),
        "the build without caches",
    );
    let cold = loader::read_file(&exe).unwrap_or(String::new());
    assert(warm.len() != 0 && warm.equals(&cold), "the program is the uncached build's");
}

// A call of an `@export` function states the function's attributes (`Lower::ref_attrs`): on Windows a
// function C reaches by name takes C's convention, which passes a `str` in memory, and a build that
// replays the callee's module from the per-TU cache, with no definition of it, calls it so too.
@test
fn tu_cache_keeps_the_convention_of_an_exported_callee() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"bin\"\nroot = \"src/main.spc\"\n");
    p.mkfile(
        "src/b.spc",
        "@export(\"sc_count\")\n@noinline\npub fn count(s: str, k: usize) usize {\n    return s.len() + k;\n}\n",
    );
    p.mkfile("src/a.spc", "import b;\n\n@noinline\npub fn f() usize {\n    return b::count(\"abcd\", 1);\n}\n");
    p.mkfile("src/main.spc", "import a;\n\nfn main() i32 {\n    return a::f() as i32;\n}\n");
    let root = p.dir();
    assert(cli::superc_in(root, "build -o bin").ok(), "the first build");
    assert_eq(p.run_bin(), 5);
    p.mkfile("src/a.spc", "import b;\n\n@noinline\npub fn f() usize {\n    return b::count(\"abcdef\", 1);\n}\n");
    let r = cli::superc_env_in(root, "SC_NATIVE_STATS", "1", "build -o bin");
    assert(r.ok() && r.out_shows("native: b replayed") && r.out_shows("native: a native"), "b replays, a compiles");
    assert_eq(p.run_bin(), 7);
}

// A caller's optimization reads each lower-level callee's post-optimization summary (`Opt::call_esc`,
// `Opt::call_wargs`) rather than the pre-optimization `Sym` fields, so a module compiled against a
// `.tu_cache`-replayed callee whose escape summary changes during optimization produces the exact same
// object as an uncached build.
@test
fn tu_cache_matches_uncached_when_callee_escape_summary_changes() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"bin\"\nroot = \"src/main.spc\"\n");
    p.mkfile(
        "src/b.spc",
        "pub struct Big {\n    pub a: u64,\n    pub b: u64,\n    pub c: u64,\n    pub d: u64,\n    pub e: u64,\n    pub f: u64,\n    pub g: u64,\n    pub h: u64,\n}\n\n@noinline\npub fn leak(p: *const Big) usize {\n    return p as usize;\n}\n\n@noinline\npub fn check(x: &Big, y: &Big) bool {\n    if x.a == 0 {\n        if x.a != 0 {\n            return leak(x) == 0;\n        }\n    }\n    return x.a == y.a && x.h == y.h;\n}\n",
    );
    p.mkfile(
        "src/a.spc",
        "import b;\n\n@noinline\npub fn run(src: &b::Big, other: &b::Big, cond: bool) i32 {\n    let s = *src;\n    if cond {\n        if b::check(&s, other) {\n            return 7;\n        }\n    }\n    return 3;\n}\n",
    );
    p.mkfile(
        "src/main.spc",
        "import a;\nimport b;\n\nfn main() i32 {\n    let x = b::Big { a: 1, b: 2, c: 3, d: 4, e: 5, f: 6, g: 7, h: 8 };\n    let y = b::Big { a: 1, b: 0, c: 0, d: 0, e: 0, f: 0, g: 0, h: 8 };\n    return a::run(&x, &y, true);\n}\n",
    );
    let root = p.dir();
    assert(cli::superc_in(root, "build --profile=release -o bin").ok(), "the first build");
    assert_eq(p.run_bin(), 7);
    p.mkfile(
        "src/a.spc",
        "import b;\n\n@noinline\npub fn run(src: &b::Big, other: &b::Big, cond: bool) i32 {\n    let s = *src;\n    if cond {\n        if b::check(&s, other) {\n            return 9;\n        }\n    }\n    return 3;\n}\n",
    );
    let r = cli::superc_env_in(root, "SC_NATIVE_STATS", "1", "build --profile=release -o bin");
    assert(r.ok() && r.out_shows("native: b replayed") && r.out_shows("native: a native"), "b replays, a compiles");
    assert_eq(p.run_bin(), 9);
    let obj = format("{}/build/release/raw/a.o", root);
    let warm = loader::read_file(&obj).unwrap_or(String::new());
    assert(
        cli::superc_env_in(root, "SC_NO_TU_CACHE", "1 SC_NO_EMIT_CACHE=1", "build --profile=release -o bin").ok(),
        "the uncached build",
    );
    let cold = loader::read_file(&obj).unwrap_or(String::new());
    assert(warm.len() != 0 && warm.equals(&cold), "a's object matches the uncached build");
}

// A native object whose input is the same as the one at its path (`nat_piece_key`: the bodies, data and the
// facts of what they name) is that object again: an edit of one module compiles its own object and reuses
// the instances' (`SC_NATIVE_STATS`), and the program is the one a build without caches gives. An object
// another writer replaced is another file: the next build compiles it again.
@test
fn native_objects_are_reused_by_their_input() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"bin\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/a.spc", "pub fn f(v: &mut Vector<u32>) u32 {\n    v.push(3);\n    return v.len() as u32;\n}\n");
    p.mkfile("src/b.spc", "pub fn g(v: &mut Vector<u64>) u64 {\n    v.push(4);\n    return v[0];\n}\n");
    p.mkfile(
        "src/main.spc",
        "import a;\nimport b;\n\nfn main() i32 {\n    let mut x = Vector::<u32>::new();\n    let mut y = Vector::<u64>::new();\n    return (a::f(&mut x) + b::g(&mut y) as u32) as i32 - 5;\n}\n",
    );
    let root = p.dir();
    assert(cli::superc_in(root, "build -o bin").ok(), "the first build");
    p.mkfile("src/a.spc", "pub fn f(v: &mut Vector<u32>) u32 {\n    v.push(3);\n    return v.len() as u32 + 2;\n}\n");
    let r = cli::superc_env_in(root, "SC_NATIVE_STATS", "1", "build -o bin");
    assert(r.ok() && r.out_shows("native: a native") && r.out_shows(" of them reused"), "a compiles again");
    assert(!r.out_has(", 0 of them reused"), "the instances' objects are reused");
    assert_eq(p.run_bin(), 2);
    let exe = format("{}/bin{}", root, unsafe str::from_cstr(cli::binext()));
    let warm = loader::read_file(&exe).unwrap_or(String::new());
    assert(
        cli::superc_env_in(root, "SC_NO_TU_CACHE", "1 SC_NO_EMIT_CACHE=1", "build -o bin").ok(),
        "the build without caches",
    );
    let cold = loader::read_file(&exe).unwrap_or(String::new());
    assert(warm.len() != 0 && warm.equals(&cold), "the program is the uncached build's");
    // Another writer's object at an instance object's path: a build of another edit compiles it again.
    assert(cli::superc_in(root, "build -o bin").ok(), "the build that records the keys");
    let keys = loader::read_file(format("{}/build/debug/raw/__sc_native_keys", root).as_str()).unwrap_or(String::new());
    let mut inst = String::new();
    for line in keys.as_str().split("\n") {
        if line.ends_with("__inst.o") && inst.len() == 0 {
            inst = format("{}/build/debug/raw/{}", root, line.slice(50, line.len()));
        }
    }
    assert(inst.len() != 0, "an instance object has a key");
    let other = loader::read_file(format("{}/build/debug/raw/b.o", root).as_str()).unwrap_or(String::new());
    p.mkfile(inst.as_str().slice(root.len() + 1, inst.len()), &other);
    p.mkfile("src/a.spc", "pub fn f(v: &mut Vector<u32>) u32 {\n    v.push(3);\n    return v.len() as u32 + 1;\n}\n");
    assert(cli::superc_in(root, "build -o bin").ok(), "the build after the other writer");
    let now = loader::read_file(&inst).unwrap_or(String::new());
    assert(now.len() != 0 && !now.equals(&other), "the replaced object is compiled again");
    assert_eq(p.run_bin(), 1);
}

// The record of the native objects' keys (`__sc_native_keys`) depends on the tree alone: an optimizing build
// that replays every unit but one leaves the record a full build of the same code leaves. A replayed unit's
// functions keep the facts their callers' keys read from its held record (`lir::ir::Package::defines`,
// `HELD_USED`), and the objects the build does not touch their entries.
@test
fn an_incremental_build_leaves_the_full_builds_key_record() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"bin\"\nroot = \"src/main.spc\"\n");
    p.mkfile(
        "src/a.spc",
        "pub fn f(v: &mut Vector<u32>) u32 {\n    let mut s: u32 = 0;\n    for i in 0..v.len() {\n        s += v[i];\n    }\n    return s;\n}\n",
    );
    p.mkfile(
        "src/main.spc",
        "import a;\n\nfn main() i32 {\n    let mut x = Vector::<u32>::new();\n    x.push(3);\n    return a::f(&mut x) as i32 - 3;\n}\n",
    );
    let root = p.dir();
    assert(cli::superc_in(root, "build --profile=release -o bin").ok(), "the full build");
    let rec = format("{}/build/release/raw/__sc_native_keys", root);
    let full = loader::read_file(&rec).unwrap_or(String::new());
    p.mkfile(
        "src/main.spc",
        "import a;\n\nfn main() i32 {\n    let mut x = Vector::<u32>::new();\n    x.push(0x3);\n    return a::f(&mut x) as i32 - 3;\n}\n",
    );
    let r = cli::superc_env_in(root, "SC_NATIVE_STATS", "1", "build --profile=release -o bin");
    assert(
        r.ok() && r.out_shows("native: main native") && r.out_shows("native: a replayed"),
        "main compiles, a replays",
    );
    assert_eq(p.run_bin(), 0);
    let inc = loader::read_file(&rec).unwrap_or(String::new());
    assert(full.len() != 0 && inc.equals(&full), "the record is the full build's");
}

// An extensionless input still produces build/<stem>.c.
@test
fn extensionless_appends() {
    let p = cli::proj_new();
    p.mkfile("noext", "fn main() i32 { return 0; }\n");
    let r = p.compile("noext");
    assert(r.ok(), "extensionless input compiles");
    assert(p.gen_exists("noext.c"), "an extensionless input still produces build/<stem>.c");
}

// A missing input file is a nonzero exit and the path is named.
@test
fn missing_file() {
    let p = cli::proj_new();
    let r = p.compile("does_not_exist.spc");
    assert(r.exit != 0, "a missing input file is a nonzero exit");
    assert(r.out_has("does_not_exist.spc"), "the error names the path");
}

// Argc > 2 exits 1 with usage.
@test
fn usage() {
    let p = cli::proj_new();
    let r = p.run_raw("a b");
    assert_eq(r.exit, 1);
    assert(r.out_has("USAGE:"), "usage is printed");
}

// `--help` and `-h`, in any position, print the usage on stdout and succeed. The usage states what
// `--jobs` sets and what `--emit-c` writes.
@test
fn help_flag() {
    let p = cli::proj_new();
    let out = format("{}/help.out", p.dir());
    let err = format("{}/help.err", p.dir());
    for a in ["--help", "-h", "build --help"] {
        let mut cmd = format("\"{}\" {}", cli::superc_path(), a);
        let mut op = out.clone();
        let mut ep = err.clone();
        assert_eq(cli::run_with(cmd.cstr(), null, op.cstr(), ep.cstr(), ""), 0);
        let text = cli::read_text(&out);
        assert(text.as_str().contains("USAGE:"), "the usage is on stdout");
        assert(text.as_str().contains("the compiler's own threads"), "--jobs names every worker it sets");
        assert(
            text.as_str().contains("their compile and link in `__cflags` and `__ldflags`"),
            "--emit-c names its files",
        );
    }
    // A flag the command does not take is named before the usage.
    p.mkfile("app.spc", "fn main() i32 {\n    return 0;\n}\n");
    for a in ["--jobs=1", "--bogus"] {
        let mut cmd = format("\"{}\" \"{}/app.spc\" {}", cli::superc_path(), p.dir(), a);
        let mut op = out.clone();
        let mut ep = err.clone();
        assert_eq(cli::run_with(cmd.cstr(), null, op.cstr(), ep.cstr(), ""), 1);
        let text = cli::read_text(&err);
        assert(
            text.as_str().starts_with(format("error: unexpected argument '{}'\n", a).as_str()),
            "the argument is named",
        );
    }
}

// A file build has no build.toml targets: `--bin` and `--lib` are errors, never ignored; the removed C
// compile options are unknown.
@test
fn file_build_flags() {
    let p = cli::proj_new();
    p.mkfile("app.spc", "fn main() i32 {\n    return 0;\n}\n");
    let root = p.dir();
    for f in ["--bin=x", "--lib"] {
        let r = p.run_raw(format("build \"{}/app.spc\" -o \"{}/app\" {}", root, root, f).as_str());
        assert_eq(r.exit, 1);
        assert(r.out_has("need build.toml"), "a target selector without build.toml is an error");
    }
}

// A script's `--test-record-durations` names its file: the script has no suite directory for the
// default `durations.tsv`.
@test
fn script_record_durations_needs_a_file() {
    let p = cli::proj_new();
    p.mkfile("a.spc", "@test\nfn t() {}\n\nfn main() i32 {\n    return 0;\n}\n");
    let r = p.test_file("--test-record-durations", "a.spc", "");
    assert_eq(r.exit, 1);
    assert(r.out_has("--test-record-durations needs a file"), "the run says what is missing");
}

// A type error: no output file is written, the diagnostic is reported, and the exit is nonzero.
@test
fn error_exit_code() {
    let p = cli::proj_new();
    p.mkfile("bad.spc", "fn main() i32 { let x: bool = 1; }\n");
    let r = p.compile("bad.spc");
    assert(!p.gen_exists("bad.c"), "no output file is written when compilation fails");
    assert(r.out_has("expected 'bool', found 'i32'"), "the diagnostic names the mismatched types");
    assert(r.exit != 0, "CLI exits nonzero on a compile error");
}

// Under --bootstrap-tags an unknown attribute has no kind, so its repeat is caught by name: the
// one-occurrence rule holds for tags this compiler does not know yet.
@test
fn duplicate_unknown_attribute_under_bootstrap_tags() {
    let p = cli::proj_new();
    p.mkfile("dup.spc", "@zz.newtag\n@zz.newtag(1)\nfn f() i32 { return 1; }\nfn main() i32 { return f() - 1; }\n");
    let r = p.compile_flags("--bootstrap-tags", "dup.spc");
    assert(r.exit != 0, "repeated unknown attribute rejected");
    assert(r.out_has("duplicate attribute '@zz.newtag'"), "duplicate diagnostic");
    let p2 = cli::proj_new();
    p2.mkfile("two.spc", "@zz.a\n@zz.b\nfn f() i32 { return 1; }\nfn main() i32 { return f() - 1; }\n");
    assert(p2.compile_flags("--bootstrap-tags", "two.spc").exit == 0, "distinct unknown attributes accepted");
}

// Date `path` and everything below it back to 2020 (`find` + `touch -t`, one process).
fn age_tree(path: str) {
    let mut cmd = String::from_str("find \"");
    cmd.push_str(path);
    cmd.push_str("\" -exec touch -t 202001010000 {} +");
    assert_eq(cli::run_quiet(cmd.cstr()), 0);
}

// Version `v` of a small project.
fn cache_version(p: &cli::Proj, v: i32) {
    let mut src = String::new();
    src.format_into(
        "struct Ver{} {{\n    pub n: i32,\n}}\n\nfn main() i32 {{\n    let v = Ver{} {{ n: {} }};\n    println(\"{{}}\", v.n);\n    return 0;\n}}\n",
        v,
        v,
        v,
    );
    p.mkfile("src/main.spc", &src);
}

// The sweep of the proof records every build tree shares (`<cache base>/.prove`, every 30 minutes): a
// record written 30 days before goes, the ones the build just wrote stay.
@test
fn proof_record_sweep_removes_idle_records() {
    if cli::on_windows() || cli::on_wasm() {
        return; // `find` and `touch -t` need a POSIX host
    }
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    cache_version(&p, 0);
    let root = p.dir();
    let cache = format("{}/cache", root);
    let _env = cli::set_env("SC_CACHE_DIR", &cache);
    assert(cli::superc_in(root, "build").ok(), "the first build");
    p.mkfile("cache/.prove/0-0", "");
    let dead = format("{}/.prove/0-0", cache.as_str());
    age_tree(&dead);
    age_tree(format("{}/.prove/.sweep", cache.as_str()).as_str());
    cache_version(&p, 1);
    assert(cli::superc_in(root, "build").ok(), "a build under an old stamp");
    assert(du::file_mtime(&dead) == 0, "the idle record goes");
    let left = du::list_dir(format("{}/.prove", cache.as_str()).as_str(), false).unwrap_or(Vector::<String>::new());
    assert(left.len() != 0, "the records the builds wrote stay");
}

// The project sweep (every 30 minutes, after a successful build): an out-dir entry with nothing written
// for 30 days goes (a build tree, a link record), unless a build holds the lock of a tree in it; the
// build's own tree stays. A fresh stamp skips the sweep.
@test
fn project_sweep_removes_idle_outputs() {
    if cli::on_windows() || cli::on_wasm() {
        return; // `find` and `touch -t` need a POSIX host
    }
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    cache_version(&p, 0);
    let root = p.dir();
    assert(cli::superc_in(root, "build").ok(), "the first build");
    p.mkfile("build/old/raw/x.o", "x");
    p.mkfile("build/old/.lock", "");
    p.mkfile("build/__link-gone.cmd", "x");
    p.mkfile("build/locked/bench/.lock", "");
    let old = format("{}/build/old", root);
    let rec = format("{}/build/__link-gone.cmd", root);
    let locked = format("{}/build/locked", root);
    age_tree(&old);
    age_tree(&rec);
    age_tree(&locked);
    let lk = format("{}/bench/.lock", locked.as_str());
    let h = bsys::lock_file(&lk, 0);
    assert(h.held(), "the test holds the nested tree's lock");
    assert(cli::superc_in(root, "build").ok(), "a build under a fresh stamp");
    let oldf = format("{}/raw/x.o", old.as_str());
    assert(du::file_mtime(&oldf) != 0, "a fresh stamp skips the sweep");
    age_tree(format("{}/build/.sweep", root).as_str());
    assert(cli::superc_in(root, "build").ok(), "a build under an old stamp");
    drop_lock(h);
    let own = format("{}/build/debug/raw/main.o", root);
    assert(du::file_mtime(&old) == 0, "the idle tree goes");
    assert(du::file_mtime(&rec) == 0, "the idle link record goes");
    assert(du::file_mtime(&locked) != 0, "a tree whose lock a build holds stays");
    assert(du::file_mtime(&own) != 0, "the build's own tree stays");
}

// A root beside the manifest (`root = "main.spc"`) puts the default out-dir where that root's bare build
// trees would be (`build/<profile>`): the project sweep keeps the engine's own tree there, whose emitted
// files a build under a fresh emit stamp leaves as old as they are.
@test
fn project_sweep_keeps_the_tree_of_a_root_beside_the_manifest() {
    if cli::on_windows() || cli::on_wasm() {
        return; // `find` and `touch -t` need a POSIX host
    }
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"main.spc\"\n");
    p.mkfile("main.spc", "fn main() i32 {\n    return 0;\n}\n");
    let root = p.dir();
    assert(cli::superc_in(root, "build").ok(), "the first build");
    age_tree(format("{}/build/debug/raw", root).as_str());
    age_tree(format("{}/build/.sweep", root).as_str());
    let r = cli::superc_env_in(root, "SC_BUILD_STATS", "-", "build");
    assert(r.ok() && r.out_has("\"skip_emit\":true"), "a build under a fresh emit stamp and an old sweep stamp");
    let rt = format("{}/build/debug/raw/__sc_manifest", root);
    let obj = format("{}/build/debug/raw/main.o", root);
    assert(du::file_mtime(&rt) != 0, "the sweep keeps the engine's tree");
    assert(du::file_mtime(&obj) != 0, "and its objects");
}

// `super-c clean` runs the project sweep now, whatever its stamp: the idle out-dir entries go, the fresh
// tree stays. `--full` removes the out-dir instead; `--cache` is no longer a flag.
@test
fn clean_sweeps_and_full_removes() {
    if cli::on_windows() || cli::on_wasm() {
        return; // `find` and `touch -t` need a POSIX host
    }
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    cache_version(&p, 0);
    let root = p.dir();
    assert(cli::superc_in(root, "build").ok(), "the build");
    p.mkfile("build/old/raw/x.o", "x");
    let old = format("{}/build/old", root);
    age_tree(&old);
    assert(cli::superc_in(root, "clean").ok(), "clean sweeps");
    let own = format("{}/build/debug/raw/main.o", root);
    assert(du::file_mtime(&old) == 0, "clean removes the idle tree");
    assert(du::file_mtime(&own) != 0, "the fresh tree stays");
    assert(cli::superc_in(root, "clean --full").ok(), "clean --full");
    assert(du::file_mtime(format("{}/build", root).as_str()) == 0, "--full removes the out-dir");
}

// An object an emission replays from its cache relinks the binary like a new one: its mtime need not be
// newer than the binary's (the same second, or a binary dated ahead), so the link cannot rest on mtimes.
@test
fn cache_restored_object_relinks() {
    if cli::on_windows() || cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", "fn main() i32 {\n    return 3;\n}\n");
    let root = p.dir();
    assert(cli::superc_in(root, "build").ok(), "the first version builds");
    p.mkfile("src/main.spc", "fn main() i32 {\n    return 5;\n}\n");
    assert(cli::superc_in(root, "build").ok(), "the second version builds");
    let mut touch = String::new();
    touch.format_into("touch -t 203001010000 \"{}/build/debug/app\"", root);
    assert_eq(cli::run_quiet(touch.cstr()), 0);
    // Back to the first version: its object comes from the cache.
    p.mkfile("src/main.spc", "fn main() i32 {\n    return 3;\n}\n");
    assert_eq(cli::superc_in(root, "run").exit, 3);
}

// `super-c bench` end to end in one shared project: `--filter=S` selects by substring (miss is error,
// `@arch(wasm32)` excluded), and the allocation line counts the benchmark's own calls alone.
@test
fn bench_runner_filter_and_alloc() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", "fn main() i32 {\n    return 0;\n}\n");
    p.mkfile(
        "bench/micro.spc",
        M"(import std::testing::bench as bench;
@bench
pub fn add_loop(b: &mut bench::Bencher) {
    b.set_rounds(2);
    while b.running() { let mut s = 0; for i in 0..100 { s = s + i; } assert(s > 0); }
}
@bench
pub fn mul_loop(b: &mut bench::Bencher) {
    b.set_rounds(2);
    while b.running() { let mut s = 1; for i in 1..50 { s = s * i % 1000003; } assert(s > 0); }
}
@arch(wasm32)
@bench
pub fn wasm_loop(b: &mut bench::Bencher) {
    while b.running() {}
}
)",
    );
    let has_alloc_bench = PLATFORM == Platform::MacOS || PLATFORM == Platform::Linux || PLATFORM == Platform::Windows;
    if has_alloc_bench {
        p.mkfile(
            "bench/once.spc",
            M"(import std::testing::bench as bench;
extern "C" {
    fn malloc(n: usize) *mut void;
    fn free(p: *mut void);
}
@bench
pub fn one_call(b: &mut bench::Bencher) {
    b.set_rounds(2);
    let mut k = 0;
    while b.running() {
        k += 1;
        if k == 4 {
            let p = unsafe malloc(64);
            assert(p != null);
            unsafe free(p);
        }
    }
}
)",
        );
    }
    let root = p.dir();
    let all = cli::superc_in(root, "bench --profile=debug");
    assert(all.ok());
    assert(all.out_shows("micro::add_loop"), "unfiltered run reports the first benchmark");
    assert(all.out_shows("micro::mul_loop"), "unfiltered run reports the second benchmark");
    if has_alloc_bench {
        assert(all.out_has("3 benchmark(s)"), "unfiltered tally");
        assert(all.out_shows("0.33 calls, 21 B per round"), "the mean of one call over three rounds");
    } else {
        assert(all.out_has("2 benchmark(s)"), "unfiltered tally");
    }
    p.mkfile(
        "base.jsonl",
        "{\"v\":1,\"name\":\"micro::mul_loop\",\"ms\":{\"min\":0.01,\"median\":0.02,\"p95\":0.03,\"sd\":0.001},\"mcyc_per_round\":0.10}\n",
    );
    let ag = cli::superc_in(root, "bench --profile=debug --filter=mul --against=base.jsonl");
    assert(ag.ok(), "bench --against compares against a valid baseline");
    assert(!ag.out_has("micro::add_loop"), "filter excludes a non-matching benchmark");
    assert(ag.out_shows("micro::mul_loop"), "filter keeps the matching benchmark");
    assert(ag.out_has("1 benchmark(s)"), "tally counts only what ran");
    assert(ag.out_shows("comparison against base.jsonl:"), "comparison header printed");
    assert(ag.out_shows("%"), "percentage delta printed");
    let none = cli::superc_in(root, "bench --profile=debug --filter=zzz");
    assert_eq(none.exit, 1);
    assert(none.out_shows("bench: no benchmark name contains 'zzz'"), "a filter that selects nothing is an error");
    let bad_ag = cli::superc_in(root, "bench --profile=debug --filter=mul --against=missing.json");
    assert_eq(bad_ag.exit, 1);
    assert(bad_ag.out_shows("cannot read baseline"), "missing baseline fails cleanly");
}

// The generated bench runner calls each benchmark directly (no fn-value cancellation probes), and
// adding `launch` still reuses non-launch `std` full-module proof records (`chash::body_hash` omits
// codegen-only `inst_ticks`).
@test
fn bench_runner_direct_calls_skip_cancel_probe() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", "fn main() i32 {\n    return 0;\n}\n");
    p.mkfile(
        "bench/lane.spc",
        M"(import std::testing::bench as bench;
fn twice(x: i32) i32 {
    return x * 2;
}
fn apply(f: fn(i32) i32, x: i32) i32 {
    return f(x);
}
@bench
pub fn lane(b: &mut bench::Bencher) {
    while b.running() {
        launch || {
            assert(apply(twice, 3) == 6);
        };
    }
}
)",
    );
    let root = p.dir();
    let r = cli::superc_in(root, "bench --profile=debug --filter=lane --no-run");
    assert(r.ok(), "the runner builds");
    // The module's object names every function it defines or calls.
    let o = loader::read_file(format("{}/build/bench/debug/raw/bench/lane.o", root).as_str()).unwrap();
    assert(o.as_str().contains("lane__apply"), "the task calls apply");
    assert(!o.as_str().contains("cancel_probe"), "no fn-value call of the benchmark carries a cancellation probe");
}

// Standalone `super-c test -o <bin> --no-run <file>` and `super-c bench -o <bin> --no-run <file>`
// compile single `.spc` files to explicit output paths without requiring `build.toml`.
@test
fn standalone_test_and_bench_support_output_path() {
    let p = cli::proj_new();
    p.mkfile("one_test.spc", "@test\nfn check_math() {\n    assert_eq(2 + 2, 4);\n}\n");
    p.mkfile(
        "one_bench.spc",
        M"(import std::testing::bench as bench;
@bench
pub fn tiny_mix(b: &mut bench::Bencher) {
    while b.running() {
        bench::black_box(42u64);
    }
}
)",
    );
    let root = p.dir();
    let suf = if PLATFORM == Platform::Windows {
        ".exe"
    } else {
        ""
    };
    let rt = cli::superc_in(root, "test --no-run -o custom_test one_test.spc");
    assert(rt.ok(), "standalone test --no-run -o builds");
    assert(loader::read_file(format("{}/custom_test{}", root, suf).as_str()).is_some(), "test -o output exists");

    let rb = cli::superc_in(root, "bench --profile=debug --no-run -o custom_bench one_bench.spc");
    assert(rb.ok(), "standalone bench --no-run -o builds");
    assert(loader::read_file(format("{}/custom_bench{}", root, suf).as_str()).is_some(), "bench -o output exists");
}

// `super-c test --filter=S` builds only the test files with a test whose name contains S: a file without
// one is not compiled, a test taking a suite fixture matches by `<module>::<Type>::<fn>`, and a miss is an
// error.
@test
fn test_filter_builds_only_matching_files() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", "fn main() i32 {\n    return 0;\n}\n");
    p.mkfile("tests/a.spc", "@test\nfn alpha() {}\n@test\nfn alpha_two() {}\n");
    p.mkfile(
        "tests/b.spc",
        "struct S {}\nextend S {\n    @test_init\n    fn init() S {\n        return S {};\n    }\n    @test\n    fn beta(self: &mut S) {}\n    @test\n    fn delta() {}\n}\n",
    );
    p.mkfile("tests/c.spc", "@test\nfn gamma() { let x: i32 = \"no\"; }\n");
    let root = p.dir();
    let all = cli::superc_in(root, "test --quiet");
    assert(
        all.exit != 0 && all.out_has("c.spc") && all.out_has("expected 'i32', found 'str'"),
        "the unfiltered suite builds the file that does not compile",
    );
    let a = cli::superc_in(root, "test --quiet --filter=a::alpha_");
    assert(a.ok());
    assert(a.out_shows("1 passed, 0 failed"), "the runner selects among the built file's tests");
    let b = cli::superc_in(root, "test --quiet --filter=b::S::be");
    assert(b.ok());
    assert(b.out_shows("1 passed, 0 failed"), "a fixture test matches by its suite type's name");
    let d = cli::superc_in(root, "test --quiet --filter=b::delta");
    assert(d.ok());
    assert(d.out_shows("1 passed, 0 failed"), "a method without the fixture matches without the type's name");
    let none = cli::superc_in(root, "test --quiet --filter=zzz");
    assert_eq(none.exit, 1);
    assert(none.out_shows("test: no test name contains 'zzz'"), "a filter that selects nothing is an error");
}

// Filtered `super-c test` persists its per-suite cache across runs (unless `SC_TEST_FRESH_CACHE` is
// set), refreshes `build/test/.test_index` when test files are added or edited, and reuses an
// up-to-date superset `build/test_root.spc` without being broken by later edits to unrelated files.
@test
fn test_filter_cache_and_index() {
    if cli::on_wasm() {
        return;
    }
    let _tcache = cli::set_env("SC_TEST_CACHE_DIR", "");
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", "fn main() i32 {\n    return 0;\n}\n");
    p.mkfile("tests/a.spc", "@test\nfn alpha() {}\n");
    p.mkfile("tests/b.spc", "@test\nfn beta() {}\n");
    let root = p.dir();

    let r1 = cli::superc_in(root, "test --quiet --filter=a::alpha");
    assert(r1.ok() && r1.out_shows("1 passed, 0 failed"), "initial filtered run passes");

    let mut idx_path = String::from_str(root);
    idx_path.push_str("/build/test/.test_index");
    assert(fs::stat(&idx_path).is_ok(), "filtered test writes .test_index");

    let mut marker = String::from_str(root);
    marker.push_str("/build/test/cache/.persist_marker");
    p.mkfile("build/test/cache/.persist_marker", "keep");
    let r2 = cli::superc_in(root, "test --quiet --filter=a::alpha");
    assert(r2.ok() && r2.out_shows("1 passed, 0 failed"), "repeated filtered run passes");
    assert(fs::stat(&marker).is_ok(), "test cache persists across runs by default");

    let r_fresh = cli::superc_env_in(root, "SC_TEST_FRESH_CACHE", "1", "test --quiet --filter=a::alpha");
    assert(r_fresh.ok() && r_fresh.out_shows("1 passed, 0 failed"), "SC_TEST_FRESH_CACHE=1 passes");
    assert(fs::stat(&marker).is_err(), "SC_TEST_FRESH_CACHE=1 wipes the persistent test cache");

    // Adding a new test file or editing an existing one refreshes .test_index.
    p.mkfile("tests/c.spc", "@test\nfn gamma_new() {}\n");
    let r3 = cli::superc_in(root, "test --quiet --filter=c::gamma_new");
    assert(r3.ok() && r3.out_shows("1 passed, 0 failed"), ".test_index discovers newly added test files");

    p.mkfile("tests/a.spc", "@test\nfn alpha() {}\n@test\nfn alpha_added() {}\n");
    let r4 = cli::superc_in(root, "test --quiet --filter=a::alpha_added");
    assert(r4.ok() && r4.out_shows("1 passed, 0 failed"), ".test_index rescans edited test files");

    // Unfiltered --no-run produces a superset test_root.spc; a narrower filter reuses it untouched,
    // and breaking an unrelated test file invalidates reuse instead of breaking the filtered run.
    let nr = cli::superc_in(root, "test --no-run");
    assert(nr.ok(), "unfiltered --no-run builds superset runner");
    let mut tr_path = String::from_str(root);
    tr_path.push_str("/build/test_root.spc");
    let tr_before = fs::stat(&tr_path).unwrap().modified_ns;
    let r_sub = cli::superc_in(root, "test --quiet --filter=b::beta");
    assert(r_sub.ok() && r_sub.out_shows("1 passed, 0 failed"), "narrower filter passes via superset");
    let tr_after = fs::stat(&tr_path).unwrap().modified_ns;
    assert(tr_after == tr_before, "superset test_root.spc is reused without rewriting");

    p.mkfile("tests/c.spc", "@test\nfn broken() { let x: i32 = \"no\"; }\n");
    let r_iso = cli::superc_in(root, "test --quiet --filter=b::beta");
    assert(r_iso.ok() && r_iso.out_shows("1 passed, 0 failed"), "editing an unrelated test file drops superset reuse");
}

// `super-c test --no-run` builds the project's test binary and runner without running tests;
// `super-c test --no-build` runs the previously built runner without rebuilding (even after source changes),
// and `SC_TEST_SUPERC` skips building the project's own binary.
@test
fn test_no_run_and_no_build() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", "fn main() i32 {\n    return 0;\n}\n");
    p.mkfile(
        "tests/a.spc",
        "@test\nfn alpha() {\n    assert(1 + 1 == 2);\n}\n@test\nfn beta() {\n    assert(2 + 2 == 4);\n}\n",
    );
    let root = p.dir();
    let miss = cli::superc_in(root, "test --no-build --quiet");
    assert(miss.exit != 0 && miss.out_shows("--no-build"), "no-build fails before any test build");
    let both = cli::superc_in(root, "test --no-run --no-build");
    assert(both.exit != 0 && both.out_shows("USAGE:"), "--no-run and --no-build together are rejected");
    let nr = cli::superc_in(root, "test --no-run");
    assert(nr.ok(), "test --no-run builds both binaries without running");
    assert(!nr.out_has("passed"), "test --no-run does not execute the runner");
    // Break the source so any rebuild would fail; --no-build runs the cached runner directly.
    p.mkfile("src/main.spc", "fn main() i32 { let x: i32 = \"broken\"; return x; }\n");
    p.mkfile("tests/a.spc", "@test\nfn broken() { let x: i32 = \"broken\"; }\n");
    let nb = cli::superc_in(root, "test --no-build --quiet --filter=alpha");
    assert(nb.ok(), "test --no-build runs the prebuilt runner without rebuilding");
    assert(nb.out_shows("1 passed, 0 failed"), "test --no-build forwards --filter to the runner");
    // With SC_TEST_SUPERC set, `test --no-run` skips building the broken project binary.
    let p2 = cli::proj_new();
    p2.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p2.mkfile("src/main.spc", "fn main() i32 { let x: i32 = \"broken\"; return x; }\n");
    p2.mkfile("tests/ok.spc", "@test\nfn pass() {\n    assert(true);\n}\n");
    let r2 = cli::superc_env_in(p2.dir(), "SC_TEST_SUPERC", cli::superc_path(), "test --no-run");
    assert(r2.ok(), "SC_TEST_SUPERC skips building the project binary");
    let r3 = cli::superc_env_in(p2.dir(), "SC_TEST_SUPERC", cli::superc_path(), "test --no-build --quiet");
    assert(r3.ok() && r3.out_shows("1 passed, 0 failed"), "SC_TEST_SUPERC with --no-build runs the prebuilt runner");
}

// Build-engine hardening gates: shell-free process spawning (paths pass through verbatim), no-change
// builds rewriting nothing.
// The link reaches the files without a shell, so a project living under a
// directory with spaces (and non-ASCII bytes off Windows, where the engine's *A APIs are
// codepage-bound) builds, links a binary whose own name carries a space, and runs.
@test
fn build_paths_with_spaces() {
    let p = cli::proj_new();
    let sub = if cli::on_windows() {
        "sp ace"
    } else {
        "sp ace-ä"
    };
    let mut toml = String::new();
    toml.format_into("{}/build.toml", sub);
    let mut mainf = String::new();
    mainf.format_into("{}/src/main.spc", sub);
    p.mkfile(&toml, "bin = \"my app\"\nroot = \"src/main.spc\"\n");
    p.mkfile(&mainf, "fn main() i32 {\n    println(\"weird ok\");\n    return 0;\n}\n");
    let root = p.dir();
    let mut dir = String::new();
    dir.format_into("{}/{}", root, sub);
    let r = cli::superc_in(&dir, "build");
    assert(r.ok(), "a project under a directory with spaces builds without shell escaping errors");
    let mut bin = String::new();
    bin.format_into("{}/my app{}", dir.as_str(), unsafe str::from_cstr(cli::binext()));
    assert(bsys::file_mtime_ns(&bin) != 0, "the space-named binary linked");
    let mut run = String::new();
    run.format_into("\"{}\"", bin.as_str());
    let mut rc = String::from_str(&run);
    assert(cli::run_quiet(rc.cstr()) == 0, "the space-named binary runs");
}

// Staleness gates, end to end: a no-change build rewrites no object and does not relink; a struct
// rename and a new public function in util reach no object of a module that does not use them, so
// main.o keeps its bytes and its mtime.
@test
fn build_staleness_gates() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile(
        "src/main.spc",
        "import util;\n\nfn main(argv: Vector<str>) i32 {\n    return util::v(argv.len() as i32 - 1);\n}\n",
    );
    // `v` stays a real call (a runtime argument, not inlined), so main spells nothing of util's types.
    p.mkfile(
        "src/util.spc",
        "pub struct S {\n    pub a: i32,\n}\n\n@noinline\npub fn v(x: i32) i32 {\n    let s = S { a: x };\n    return s.a;\n}\n",
    );
    let root = p.dir();
    assert(cli::superc_in(root, "build").ok(), "initial build");
    let mut objo = String::new();
    objo.format_into("{}/build/debug/raw/main.o", root);
    let mut bin = String::new();
    bin.format_into("{}/app{}", root, unsafe str::from_cstr(cli::binext()));
    let o1 = bsys::file_mtime_ns(&objo);
    let b1 = bsys::file_mtime_ns(&bin);
    assert(o1 != 0 && b1 != 0, "the build produced an object and a binary");
    assert(cli::superc_in(root, "build").ok(), "no-change build");
    assert(bsys::file_mtime_ns(&objo) == o1, "a no-change build does not rewrite objects");
    assert(bsys::file_mtime_ns(&bin) == b1, "a no-change build does not relink");
    // Rename the struct field: main spells no util type, so main.o stays.
    p.mkfile(
        "src/util.spc",
        "pub struct S {\n    pub b: i32,\n}\n\n@noinline\npub fn v(x: i32) i32 {\n    let s = S { b: x };\n    return s.b;\n}\n",
    );
    assert(cli::superc_in(root, "build").ok(), "layout-change build");
    assert(bsys::file_mtime_ns(&objo) == o1, "a layout edit main never embeds rebuilds no dependent object");
    // Add a public function: main, which calls only `v`, does not change.
    p.mkfile(
        "src/util.spc",
        "pub struct S {\n    pub b: i32,\n}\n\n@noinline\npub fn v(x: i32) i32 {\n    let s = S { b: x };\n    return s.b;\n}\n\npub fn w() i32 {\n    return 1;\n}\n",
    );
    assert(cli::superc_in(root, "build").ok(), "header-change build");
    assert(bsys::file_mtime_ns(&objo) == o1, "a function main does not call rebuilds nothing of it");
}

// Forward declarations follow use: adding a struct, an enum or renaming a type in one module
// rewrites that module's own C files only (`--emit-c`). A unit that spells none of its types keeps its C
// text, and the shared forward header carries no type declaration.
@test
fn build_type_edit_stays_local() {
    let _unit = cli::set_env("SC_UNITY_MAX", "0"); // per-unit files
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile(
        "src/main.spc",
        "import util;\nimport other;\n\nfn main(argv: Vector<str>) i32 {\n    let n = argv.len() as i32 - 1;\n    return util::v(n) + other::f(n);\n}\n",
    );
    let util0 = "pub struct S {\n    pub a: i32,\n}\n\n@noinline\npub fn v(x: i32) i32 {\n    let s = S { a: x };\n    return s.a;\n}\n";
    p.mkfile("src/util.spc", util0);
    p.mkfile(
        "src/other.spc",
        "pub struct T {\n    pub b: i64,\n}\n\n@noinline\npub fn f(x: i32) i32 {\n    let t = T { b: x as i64 };\n    return t.b as i32;\n}\n",
    );
    let root = p.dir();
    assert(cli::superc_in(root, "build --emit-c").ok(), "initial build");
    let mut fwd = String::new();
    fwd.format_into("{}/build/debug/raw/__sc_fwd.h", root);
    let fwd_text = loader::read_file(&fwd).unwrap();
    assert(fwd_text.as_str().find("util__S") < 0, "the forward header declares no type");
    let mut paths = Vector::<String>::new();
    for rel in "raw/__sc_fwd.h raw/other.c raw/main.c".split(" ") {
        let mut s = String::new();
        s.format_into("{}/build/debug/{}", root, rel);
        paths.push(s);
    }
    let mut t0 = Vector::<i64>::new();
    for i in 0..paths.len() {
        t0.push(bsys::file_mtime_ns(&paths[i]));
        assert(t0[i] != 0, "the build wrote every recorded file");
    }
    let mut edits = Vector::<str>::new();
    edits.push("pub struct Added {\n    pub z: i64,\n}\n");
    edits.push("pub struct Added {\n    pub z: i64,\n}\n\npub enum Mode {\n    A,\n    B,\n}\n");
    edits.push("pub struct Renamed {\n    pub z: i64,\n}\n\npub enum Mode {\n    A,\n    B,\n}\n");
    for k in 0..edits.len() {
        let mut src = String::from_str(util0);
        src.push_str("\n");
        src.push_str(edits[k]);
        p.mkfile("src/util.spc", &src);
        assert(cli::superc_in(root, "build --emit-c").ok(), "type-edit build");
        for i in 0..paths.len() {
            assert(
                bsys::file_mtime_ns(&paths[i]) == t0[i],
                "a type edit in util leaves units without util types untouched",
            );
        }
    }
}

// One definition header per type: a new type in a module whose other type every unit spells rewrites
// no unit (`--emit-c`; the new type gets its own header, which no unit includes), and removing it again
// prunes that header and drops it from the manifest.
@test
fn build_new_type_rewrites_no_user() {
    let _unit = cli::set_env("SC_UNITY_MAX", "0"); // per-unit files
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile(
        "src/main.spc",
        "import util;\nimport other;\n\nfn main(argv: Vector<str>) i32 {\n    let s = util::S { a: argv.len() as i32 - 1 };\n    return util::v(s) + other::f(s);\n}\n",
    );
    let util0 = "pub struct S {\n    pub a: i32,\n}\n\n@noinline\npub fn v(s: S) i32 {\n    return s.a;\n}\n";
    p.mkfile("src/util.spc", util0);
    p.mkfile("src/other.spc", "import util;\n\n@noinline\npub fn f(s: util::S) i32 {\n    return s.a * 2;\n}\n");
    let root = p.dir();
    assert(cli::superc_in(root, "build --emit-c").ok(), "initial build");
    let mut paths = Vector::<String>::new();
    for rel in "raw/main.c raw/other.c raw/util.c raw/util.h".split(" ") {
        let mut s = String::new();
        s.format_into("{}/build/debug/{}", root, rel);
        paths.push(s);
    }
    let mut t0 = Vector::<i64>::new();
    for i in 0..paths.len() {
        t0.push(bsys::file_mtime_ns(&paths[i]));
        assert(t0[i] != 0, "the build wrote every recorded file");
    }
    let mut hdr = String::new();
    hdr.format_into("{}/build/debug/raw/__sc_t/util__Added.h", root);
    let mut man = String::new();
    man.format_into("{}/build/debug/raw/__sc_manifest", root);
    let mut src = String::from_str(util0);
    src.push_str("\npub struct Added {\n    pub z: i64,\n}\n");
    p.mkfile("src/util.spc", &src);
    assert(cli::superc_in(root, "build --emit-c").ok(), "added-type build");
    for i in 0..paths.len() {
        assert(bsys::file_mtime_ns(&paths[i]) == t0[i], "a new type leaves every unit untouched");
    }
    assert(bsys::file_mtime_ns(&hdr) != 0, "the new type has its own definition header");
    assert(
        loader::read_file(&man).unwrap().as_str().find("__sc_t/util__Added.h") >= 0,
        "the manifest lists the new definition header",
    );
    p.mkfile("src/util.spc", util0);
    assert(cli::superc_in(root, "build --emit-c").ok(), "removed-type build");
    assert(bsys::file_mtime_ns(&hdr) == 0, "the definition header of a removed type is pruned");
    assert(loader::read_file(&man).unwrap().as_str().find("util__Added") < 0, "the manifest no longer lists it");
}

// C needs the element of every array declarator complete, also below a pointer and in a
// function-pointer parameter: a prototype header, a definition header and a unit that spells a
// type only there include its definition header. The same modules name struct-payload variants
// of another module's enums, qualified and through a glob import.
@test
fn build_array_elements_include_definitions() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile(
        "src/tk.spc",
        "pub struct Tk { pub x: i32, pub y: i32 }\npub enum Sh { Pt { pub x: i32, pub y: i32 }, No }\npub enum G<T> { Pt { pub x: T, pub y: T }, No }\n",
    );
    p.mkfile(
        "src/user.spc",
        "import tk as *;\npub struct Holder<'a> { pub p: &'a [Tk; 2], pub n: i32 }\npub struct Cb { pub f: fn(&[Tk; 2]) i32, pub n: i32 }\npub fn by_val(p: [[Tk; 2]; 1]) i32 { let _ = p; return 3; }\npub fn by_ref(q: &&[Tk; 2]) i32 { let _ = q; return 1; }\n",
    );
    p.mkfile(
        "src/get.spc",
        "import user as *;\npub fn get(h: &Holder) i32 { return h.n; }\npub fn cbn(c: &Cb) i32 { return c.n; }\n",
    );
    p.mkfile(
        "src/main.spc",
        "import tk;\nimport tk as *;\nimport user;\nimport get;\nfn one(p: &[tk::Tk; 2]) i32 { return p[1].y; }\nfn main() i32 {\n    let a = [Tk { x: 1, y: 2 }, Tk { x: 3, y: 4 }];\n    let h = user::Holder { p: &a, n: 6 };\n    let c = user::Cb { f: one, n: 1 };\n    let s = Sh::Pt { x: 1, y: 2 };\n    let g = tk::G::<u8>::Pt { x: 3, y: 4 };\n    let q: G<u16> = tk::G::Pt { x: 5, y: 6 };\n    let mut t = get::get(&h) + get::cbn(&c) + user::by_val([a]) + user::by_ref(&&a);\n    t += switch s { Pt { x, y } => x + y, No => 0 };\n    t += switch g { Pt { x, y } => x + y, No => 0 };\n    t += switch q { Pt { x, y } => x + y, No => 0 };\n    return t - 32;\n}\n",
    );
    let root = p.dir();
    assert(cli::superc_in(root, "run").ok(), "every header compiles and the program runs");
}

// A type spelled only inside a symbol name (the `util__K` segment of a generic instance's symbol)
// is no C use of the type: the unit includes the instance's prototype header, not the type's
// header, so a type edit in util leaves the unit untouched (`--emit-c`).
@test
fn build_symbol_segment_includes_no_type() {
    let _unit = cli::set_env("SC_UNITY_MAX", "0"); // per-unit files
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile(
        "src/main.spc",
        "import util;\nimport gen;\n\nfn main() i32 {\n    return gen::size::<util::K>() - 8;\n}\n",
    );
    let util0 = "pub struct K {\n    pub a: i64,\n}\n";
    p.mkfile("src/util.spc", util0);
    p.mkfile("src/gen.spc", "@noinline\npub fn size<T>() i32 {\n    return sizeof(T) as i32;\n}\n");
    let root = p.dir();
    assert(cli::superc_in(root, "build --emit-c").ok(), "initial build");
    let mut genc = String::new();
    genc.format_into("{}/build/debug/raw/main.c", root);
    let text = loader::read_file(&genc).unwrap();
    assert(text.as_str().find("gen__size__util__K") >= 0, "main.c spells the type in the instance symbol");
    assert(text.as_str().find("__sc_t/util__K.h") < 0, "main.c does not include the type's header");
    let g0 = bsys::file_mtime_ns(&genc);
    assert(g0 != 0, "the build wrote main.c");
    let mut src = String::from_str(util0);
    src.push_str("\npub struct Added {}\n");
    p.mkfile("src/util.spc", &src);
    assert(cli::superc_in(root, "build --emit-c").ok(), "type-edit build");
    assert(bsys::file_mtime_ns(&genc) == g0, "main.c is byte-identical");
}

// The build record carries the instance re-lowering counts by reason: a zero-size element type re-lowers
// the templates it instantiates, and nothing here re-lowers for reflection.
@test
fn build_stats_report_relowering_census() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile(
        "src/main.spc",
        "struct Z {}\n\nfn main() i32 {\n    let mut a = Vector::<u8>::new();\n    a.push(1u8);\n    let mut b = Vector::<Z>::new();\n    b.push(Z {});\n    return a.len() as i32 + b.len() as i32 - 2;\n}\n",
    );
    let root = p.dir();
    let r = cli::superc_env_in(root, "SC_BUILD_STATS", "-", "build");
    assert(r.ok(), "the build succeeds");
    let out = unsafe str::from_cstr(r.out);
    let head = "\"relower\":{\"reflect\":0,\"zst\":";
    let k = out.find(head);
    assert(k >= 0, "the record carries the counts and no reflection re-lowering");
    let zst = out.slice(k as usize + head.len(), out.len());
    assert(zst.byte_at(0) >= b'1' && zst.byte_at(0) <= b'9', "the zero-size element type re-lowers its templates");
}

// A failed link publishes nothing: the previous binary and its link record stay, and the next
// successful build relinks.
@test
fn build_link_failure_keeps_artifact() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", "fn main() i32 {\n    return 0;\n}\n");
    let root = p.dir();
    let r0 = cli::superc_in(root, "build");
    assert(r0.ok(), "initial build");
    let mut bin = String::new();
    bin.format_into("{}/build/debug/app{}", root, unsafe str::from_cstr(cli::binext()));
    let mut cmdp = bsys::link_record(
        format("{}/build", root).as_str(),
        format("build/debug/app{}", unsafe str::from_cstr(cli::binext())).as_str(),
    );
    cmdp.push_str(".cmd");
    let b1 = bsys::file_mtime_ns(&bin);
    let l1 = switch loader::read_file(&cmdp) {
        Some(v) => v,
        None => {
            r0.show();
            panic("the initial build left no link record")
        },
    };
    // A source edit recompiles its object, then the link fails: nothing is published.
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\nldflags = [\"-lsc_no_such_library_p15\"]\n");
    p.mkfile("src/main.spc", "fn main() i32 {\n    let x = 1;\n    return x - 1;\n}\n");
    let r = cli::superc_in(root, "build");
    assert(!r.ok() && r.out_has("link failed"), "the link fails");
    assert(bsys::file_mtime_ns(&bin) == b1, "the previous binary stays in place");
    let l2 = switch loader::read_file(&cmdp) {
        Some(v) => v,
        None => {
            r.show();
            panic("the failed link removed the link record")
        },
    };
    assert(l2.as_str() == l1.as_str(), "the previous link record stays");
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    assert(cli::superc_in(root, "build").ok(), "the next build succeeds");
    assert(bsys::file_mtime_ns(&bin) > b1, "and links the newer object over the stale binary");
}

// The own linker is the compiler: the link record names the compiler that linked, and a build finds the
// record of another compiler's link stale, so it links again though no object changed.
@test
fn build_links_again_after_another_compilers_link() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", "fn main() i32 {\n    return 0;\n}\n");
    let root = p.dir();
    let r0 = cli::superc_in(root, "build");
    assert(r0.ok(), "initial build");
    let mut cmdp = bsys::link_record(
        format("{}/build", root).as_str(),
        format("build/debug/app{}", unsafe str::from_cstr(cli::binext())).as_str(),
    );
    cmdp.push_str(".cmd");
    let l1 = loader::read_file(&cmdp).unwrap();
    let at = l1.as_str().find(" +linker ");
    assert(at > 0, "the link record names the compiler");
    assert(
        du::write_file(&cmdp, format("{} +linker 1", l1.as_str().slice(0, at as usize)).as_str()),
        "the other record",
    );
    assert(cli::superc_in(root, "build").ok(), "the next build succeeds");
    assert(loader::read_file(&cmdp).unwrap().as_str() == l1.as_str(), "and links again");
}

// A failed link is redone by the next build even when the binary, the objects and the generated tree
// all carry one mtime second: the pending link record, not the mtime order, forces the link.
@test
fn build_relinks_after_failed_link_in_same_second() {
    if cli::on_windows() || cli::on_wasm() {
        return; // find, touch
    }
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", "fn main() i32 {\n    return 0;\n}\n");
    let root = p.dir();
    assert(cli::superc_in(root, "build").ok(), "initial build");
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\nldflags = [\"-lsc_no_such_library_p15\"]\n");
    p.mkfile("src/main.spc", "fn main() i32 {\n    let x = 1;\n    return x - 1;\n}\n");
    let r = cli::superc_in(root, "build");
    assert(r.exit != 0 && r.out_has("link failed"), "the link fails");
    let mut same = String::new();
    same.format_into("find \"{}/build\" -type f -exec touch -t 209901010000 {{}} +", root);
    assert_eq(cli::run_quiet(same.cstr()), 0);
    let mut bin = String::new();
    bin.format_into("{}/build/debug/app", root);
    let b1 = bsys::file_mtime_ns(&bin);
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    assert(cli::superc_in(root, "build").ok(), "the next build succeeds");
    assert(bsys::file_mtime_ns(&bin) != b1, "and relinks over the binary the failed link left");
}

// A generated file that cannot be published fails the build at the publication boundary: the previous
// binary stays, no emit stamp records the failed emission, and the next build over the same edit
// publishes and links it once the file is writable again.
@test
fn build_publication_failure_keeps_artifact() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", "fn main() i32 {\n    return 3;\n}\n");
    let root = p.dir();
    assert_eq(cli::superc_in(root, "run").exit, 3);
    let mut bin = String::new();
    bin.format_into("{}/build/debug/app{}", root, unsafe str::from_cstr(cli::binext()));
    let b1 = bsys::file_mtime_ns(&bin);
    // A directory where the generated file goes refuses the write for every user (root ignores a
    // read-only mode).
    let mut gen = String::new();
    gen.format_into("{}/build/debug/raw/main.o", root);
    assert(fs::remove_all(&gen).is_ok() && fs::mkdir_all(&gen).is_ok(), "the lock is in place");
    p.mkfile("src/main.spc", "fn main() i32 {\n    return 4;\n}\n");
    let r = cli::superc_in(root, "build");
    assert(!r.ok() && r.out_has("raw/main.o: "), "the publication failure fails the build and names the file");
    assert(bsys::file_mtime_ns(&bin) == b1, "the previous binary stays in place");
    assert(fs::remove_all(&gen).is_ok(), "the lock is gone");
    assert_eq(cli::superc_in(root, "run").exit, 4);
}

const TT_SHAPES: str = M"(pub struct Pair<T> {
    pub a: T,
    pub b: T,
}
pub enum Shape {
    Dot,
    Line(i32, i32),
}
pub interface Area {
    fn area(self: &Self) i64;
}
pub struct Sq {
    pub s: i64,
}
extend Sq as Area {
    pub fn area(self: &Self) i64 {
        return self.s * self.s;
    }
}
pub fn swap(p: &mut Pair<i32>) {
    let t = p.a;
    p.a = p.b;
    p.b = t;
}
pub fn total(v: &Vector<Sq>, d: &dyn Area) i64 {
    let mut n: i64 = d.area();
    for i in 0..v.len() {
        n = n + v[i].area();
    }
    return n;
}
pub fn last(xs: [u16; 4]) u16 {
    return xs[3];
}
)";

const TT_MAIN: str = M"(import shapes;
extern "C" { fn exit(code: i32) void; }
fn count(s: shapes::Shape) i32 {
    return switch s {
        Dot => 1,
        Line(a, b) => a + b,
    };
}
fn main() i32 {
    let mut p = shapes::Pair::<i32> { a: 1, b: 2 };
    shapes::swap(&mut p);
    let mut v = Vector::<shapes::Sq>::new();
    v.push(shapes::Sq { s: 2 });
    let q = shapes::Sq { s: 3 };
    let w: [u16; 4] = [1, 2, 3, 4];
    let f = fn(x: i32) i32 { return x + p.a; };
    unsafe exit(count(shapes::Shape::Line(p.a, p.b)) + shapes::total(&v, &q) as i32 + shapes::last(w) as i32 + f(0));
    return 0;
}
)";

// One `super-c build` with the type table written to `<root>/tt<tag>.txt`; asserts `want_workers` ran.
fn tt_build(root: str, tag: str, env: str, flags: str, want_workers: str) String {
    let mut path = String::new();
    path.format_into("{}/tt{}.txt", root, tag);
    let mut val = String::new();
    val.format_into("{} SC_NO_EMIT_CACHE=1 SC_CEMIT_STATS=1 {}", path.as_str(), env);
    let mut args = String::new();
    args.format_into("build {} --out-dir={}/o{} -o {}/o{}/app", flags, root, tag, root, tag);
    let r = cli::superc_env_in(root, "SC_TYPE_TABLE", &val, &args);
    assert(r.ok(), "the build succeeds");
    assert(r.out_shows(format(", {} workers", want_workers).as_str()), "the requested worker count ran");
    let t = cli::read_text(&path);
    assert(t.len() > 0, "the type table was written");
    return t;
}

// The lines of `t` whose class column reads `cls` (`id class kind ...`).
fn tt_class(t: &String, cls: str) String {
    let mut out = String::new();
    for line in t.as_str().lines() {
        let sp = line.find_byte(b' ');
        assert(sp > 0, "a table line starts with the id");
        let rest = line.slice((sp + 1) as usize, line.len());
        let sp2 = rest.find_byte(b' ');
        assert(sp2 > 0, "then the class");
        if rest.slice(0, sp2 as usize) == cls {
            out.push_str(line);
            out.push_str("\n");
        }
    }
    return out;
}

// The package type table is one deterministic identity per structural type: a fully colliding hash on
// four workers publishes the table of one worker; no two records read the same; and a body-only edit
// at the end of a module keeps every signature-class id and record (only body-class and instance-graph
// ids move). One worker against every worker under skewed schedules is the gate's worker-identity step
// (ci/gate.sh).
@test
fn type_table_is_deterministic() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/shapes.spc", TT_SHAPES);
    p.mkfile("src/main.spc", cli::par_sized(TT_MAIN).as_str());
    let root = p.dir();
    let t1 = tt_build(root, "1", "SC_TYPE_VALIDATE=1", "--jobs=1", "1");
    let t3 = tt_build(
        root,
        "3",
        format("SC_TYPE_VALIDATE=1 SC_TYPE_COLLIDE=1 {}", cli::NO_JOBSERVER).as_str(),
        "--jobs=4",
        "4",
    );
    assert(t1.equals(&t3), "a colliding hash on four workers publishes the same table");
    let mut seen = Set::<String>::new();
    let mut n: usize = 0;
    for line in t1.as_str().lines() {
        let sp = line.find_byte(b' ');
        let rec = String::from_str(line.slice((sp + 1) as usize, line.len()));
        assert(!seen.contains(&rec), "no two records read the same");
        seen.insert(rec);
        n = n + 1;
    }
    assert(n > 100, "the table holds the prelude and the program");
    let sig1 = tt_class(&t1, "0");
    assert(sig1.len() > 0, "signature-class records exist");
    assert(tt_class(&t1, "1").len() > 0, "body-class records exist");
    let mut edited = String::from_str(TT_SHAPES);
    edited.push_str(
        "pub fn tail(xs: [u16; 4]) u16 {\n    let deeper: *const *const *const *const u8 = null;\n    let _ = deeper;\n    return xs[3];\n}\n",
    );
    p.mkfile("src/shapes.spc", &edited);
    let t4 = tt_build(root, "4", "SC_TYPE_VALIDATE=1", "--jobs=1", "1");
    assert(!t1.equals(&t4), "the edit adds body records");
    let sig4 = tt_class(&t4, "0");
    assert(sig1.equals(&sig4), "every signature-class id and record survives a body edit");
}

// The item scheduler publishes diagnostics by declaration position, not by the order its jobs
// finished: one worker and four delayed workers print the same text, with a module-level
// `static_assert` reported between the items around it.
@test
fn item_jobs_publish_diagnostics_in_declaration_order() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile(
        "src/main.spc",
        cli::par_sized("import lib;\n\nfn main() i32 {\n    return lib::one() + lib::two() + lib::three();\n}\n").as_str(),
    );
    p.mkfile(
        "src/lib.spc",
        "pub fn one() i32 {\n    let s: str = 1;\n    return 1;\n}\n\nstatic_assert(1 + 1 == 3, \"arithmetic\");\n\npub fn two() i32 {\n    let b: bool = \"no\";\n    return 2;\n}\n\npub fn three() i32 {\n    return \"three\";\n}\n",
    );
    let root = p.dir();
    let r1 = cli::superc_in(root, "build --jobs=1");
    assert(r1.exit != 0, "the build fails");
    let t1 = String::from_str(unsafe str::from_cstr(r1.out));
    let stats4 = format("{}/stats4.json", root);
    let r4 = cli::superc_env_in(
        root,
        "SC_TASK_DELAY",
        format("1 SC_BUILD_STATS={} {}", stats4.as_str(), cli::NO_JOBSERVER).as_str(),
        "build --jobs=4",
    );
    assert(r4.exit != 0, "the build fails");
    assert(cli::read_text(&stats4).as_str().contains("\"jobs\":4"), "four workers ran");
    let t4 = String::from_str(unsafe str::from_cstr(r4.out));
    assert(t1.equals(&t4), "one worker and four delayed workers print the same diagnostics");
    let a = t1.as_str().find("expected 'str', found 'i32'");
    let b = t1.as_str().find("static assertion failed");
    let c = t1.as_str().find("expected 'bool', found 'str'");
    let d = t1.as_str().find("expected 'i32', found 'str'");
    assert(a >= 0 && b > a && c > b && d > c, "diagnostics follow the declaration order");
}

// A constant fold reaches every item its own item depends on, in either direction of an
// import cycle: `a::N` calls `b::size` while `b` reads `a::N` back, and the array length folds.
@test
fn item_jobs_fold_across_an_import_cycle() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile(
        "src/main.spc",
        cli::par_sized(
            "import a;\nimport b;\n\nfn main() i32 {\n    return a::buf_len() as i32 + b::back() as i32 - 16;\n}\n",
        ).as_str(),
    );
    p.mkfile(
        "src/a.spc",
        "import b;\n\npub const N: usize = b::size();\n\npub fn buf_len() usize {\n    let x: [u8; N] = [[0] = 0u8];\n    return sizeof(x);\n}\n",
    );
    p.mkfile(
        "src/b.spc",
        "import a;\n\npub const fn size() usize {\n    return 8;\n}\n\npub fn back() usize {\n    return a::N;\n}\n",
    );
    let root = p.dir();
    let r4 = cli::superc_env_in(
        root,
        "SC_TASK_DELAY",
        format("1 SC_CEMIT_STATS=1 {}", cli::NO_JOBSERVER).as_str(),
        "build --jobs=4 --out-dir=o4 -o o4/app",
    );
    assert(r4.ok() && r4.out_shows(", 4 workers"), "the fold across the cycle succeeds under four delayed workers");
    let r = cli::superc_in(root, "build --jobs=1 -o bin");
    assert(r.ok(), "and under one worker");
    assert_eq(p.run_bin(), 0);
}

// One build of the project at `root` with `jobs` workers into `<root>/o<tag>`, the emit stamp and the
// per-TU cache off.
fn jobs_build(root: str, tag: str, jobs: str) {
    let mut args = String::new();
    args.format_into("build --jobs={} --out-dir=o{} --emit-c", jobs, tag);
    let r = cli::superc_env_in(
        root,
        "SC_NO_EMIT_CACHE",
        format("1 SC_NO_TU_CACHE=1 SC_CEMIT_STATS=1 {}", cli::NO_JOBSERVER).as_str(),
        &args,
    );
    assert(
        r.ok() && r.out_shows(format(", {} workers", jobs).as_str()),
        "the build succeeds with the requested workers",
    );
}

// Emitted file `rel` of build `<root>/o<tag>`.
fn jobs_file(root: str, tag: str, rel: str) String {
    let mut path = String::new();
    path.format_into("{}/o{}/debug/raw/{}", root, tag, rel);
    return cli::read_text(&path);
}

// The emitted tree does not depend on the worker count. A query that only asks whether a type has
// a `free` method (the destructor glue's destructibility test) spelled the method's C name and so
// recorded a use of the type's module: one worker answered it from a memo an earlier module filled,
// every core asked it again in the instance shard, and the shard included headers it never used.
@test
fn worker_count_keeps_instance_shard_includes() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile(
        "src/stats.spc",
        "pub struct Stats {\n    pub name: String,\n    pub t: Array<u64, 4>,\n}\n\npub fn make() Stats {\n    let mut s = Stats { name: String::from_str(\"s\"), t: Array::<u64, 4>::new() };\n    s.t.set(1, 2);\n    return s;\n}\n",
    );
    p.mkfile(
        "src/early.spc",
        "pub fn sum() u64 {\n    let mut a = Array::<u64, 4>::new();\n    a.set(0, 5);\n    return a[0];\n}\n",
    );
    p.mkfile(
        "src/main.spc",
        cli::par_sized(
            "import early;\nimport stats;\n\nfn main() i32 {\n    let s = stats::make();\n    return s.t[1] as i32 + early::sum() as i32 - 7;\n}\n",
        ).as_str(),
    );
    let root = p.dir();
    jobs_build(root, "1", "1");
    jobs_build(root, "4", "4");
    let files = ["stats__inst.c", "stats.c", "early.c", "main.c", "__sc_manifest"];
    for f in files {
        let a = jobs_file(root, "1", f);
        assert(a.len() > 0, "the build emits the file");
        let b = jobs_file(root, "4", f);
        assert(a.equals(&b), "one worker and four workers emit the same file");
    }
    let inst = jobs_file(root, "1", "stats__inst.c");
    assert(inst.as_str().find("String__free") >= 0, "the shard holds the destructor glue");
    assert(inst.as_str().find("array") < 0, "the glue spells nothing of Array, so the shard includes none of it");
}

// SC_NO_TU_CACHE=1 leaves no per-TU cache image in the tree, also after a cached build wrote one.
@test
fn no_tu_cache_removes_the_image() {
    let p = cli::proj_new();
    p.mkfile("main.spc", "fn main() i32 {\n    return 0;\n}\n");
    assert(p.compile("main.spc").ok());
    assert(p.gen_exists(".tu_cache"), "a cached build writes the image");
    assert(p.compile_flags_env("", "main.spc", "SC_NO_TU_CACHE=1 SC_NO_EMIT_CACHE=1").ok());
    assert(!p.gen_exists(".tu_cache"), "a build without the cache removes it");
}

// A replayed unit's copy of a function without a parameter its calls pass one constant to (`lir::opt`'s
// `specialize`) stays what a build that renders the unit makes: `main` inlines `five`, which calls the copy
// of `mode`, and an instance of `other` the second build adds calls `mode` itself with another constant,
// which the replayed object keeps. The objects match those built without the per-TU cache.
@test
fn replayed_unit_keeps_its_specialized_copies() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile(
        "src/b.spc",
        "static mut S: u32 = 0;\n\n@noinline\nfn mode(x: u32, m: u32) u32 {\n    unsafe S += 1;\n    if m == 3 {\n        return x * 5;\n    }\n    return x / m + x % m;\n}\n\npub fn five(x: u32) u32 {\n    return mode(x, 3) + mode(x + 1, 3);\n}\n\npub fn other<T>(x: u32) u32 {\n    return mode(x, 7);\n}\n",
    );
    p.mkfile("src/main.spc", "import b;\n\nfn main() i32 {\n    return (b::five(1) - 15) as i32;\n}\n");
    let root = p.dir();
    assert(cli::superc_in(root, "build --profile=release -o bin").ok(), "the first build succeeds");
    assert_eq(p.run_bin(), 0);
    p.mkfile(
        "src/main.spc",
        "import b;\n\nfn main() i32 {\n    return (b::five(1) + b::other::<u8>(20) - 23) as i32;\n}\n",
    );
    assert(cli::superc_in(root, "build --profile=release -o bin").ok(), "the build that replays `b` succeeds");
    assert_eq(p.run_bin(), 0);
    let objs = ["main.o", "b.o", "b__inst.o"];
    let mut warm = Vector::<String>::new();
    for o in objs {
        warm.push(loader::read_file(format("{}/build/release/raw/{}", root, o).as_str()).unwrap_or(String::new()));
    }
    assert(warm[0].len() > 0 && warm[1].len() > 0, "the builds write main's and b's objects");
    let r = cli::superc_env_in(root, "SC_NO_TU_CACHE", "1 SC_NO_EMIT_CACHE=1", "build --profile=release -o bin");
    assert(r.ok(), "the build without the cache succeeds");
    assert_eq(p.run_bin(), 0);
    for i in 0..3usize {
        let cold = loader::read_file(format("{}/build/release/raw/{}", root, objs[i]).as_str()).unwrap_or(String::new());
        assert(warm[i].equals(&cold), objs[i]);
    }
}

// A wasm import of a function takes its type from the package: a static of `a`, in the object of the
// build's additions, holds the address of `seven`, which `a`'s own object defines. A build that replays
// that object holds no body and no call of `seven`: the lowering records the signature where it takes the
// address (`Sym.sig`).
@test
fn wasm_replayed_function_address_has_its_type() {
    if stdlib::get_env("WASI_SDK_PATH").is_none() || cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile(
        "src/a.spc",
        "static mut H: fn() i32 = seven;\n\nfn seven() i32 {\n    return 7;\n}\n\npub fn call() i32 {\n    return unsafe H();\n}\n",
    );
    p.mkfile("src/main.spc", "import a;\n\nfn main() i32 {\n    return a::call() - 7;\n}\n");
    let root = p.dir();
    assert(cli::superc_in(root, "build --target=wasm -o app.wasm").ok(), "the first build succeeds");
    p.mkfile("src/main.spc", "import a;\n\nfn main() i32 {\n    return a::call() - 6 - 1;\n}\n");
    let r = cli::superc_in(root, "build --target=wasm -o app.wasm");
    assert(r.ok(), "the build that replays `a`'s own object types the import of `seven`");
}

// Build script `main.spc` of directory `dir` to `prog` with `jobs` workers; verifies `jobs` workers ran.
fn script_build(dir: str, jobs: i32) bool {
    let r = cli::superc_env_in(
        dir,
        "SC_CEMIT_STATS",
        format("1 {}", cli::NO_JOBSERVER).as_str(),
        format("build --jobs={} main.spc -o prog{}", jobs, unsafe str::from_cstr(cli::binext())).as_str(),
    );
    return r.ok() && r.out_shows(format(", {} workers", jobs).as_str());
}

// Run `<dir>/prog`; its exit code.
fn script_run(dir: str) i32 {
    let mut cmd = format("\"{}/prog{}\"", dir, unsafe str::from_cstr(cli::binext()));
    return cli::run_quiet(cmd.cstr());
}

// Modules with one file name in two directories (a user module `lib/string` beside the std `string`)
// compile apart, serially and in parallel.
@test
fn script_build_same_file_names() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    let lib = "pub fn seven() i32 {\n    return 7;\n}\n";
    let main = cli::par_sized(
        "import lib::string as s;\n\nfn main() i32 {\n    let t = String::from_str(\"abc\");\n    println(\"{}\", t.as_str());\n    return s::seven() - 2;\n}\n",
    );
    p.mkfile("a/lib/string.spc", lib);
    p.mkfile("a/main.spc", &main);
    p.mkfile("b/lib/string.spc", lib);
    p.mkfile("b/main.spc", &main);
    let root = p.dir();
    let ta = format("{}/a", root);
    let tb = format("{}/b", root);
    assert(script_build(&ta, 1), "the serial build");
    assert_eq(script_run(&ta), 5);
    assert(script_build(&tb, 4), "the parallel build");
    assert_eq(script_run(&tb), 5);
}

// One process builds a tree at a time: a build whose tree another process holds says it waits,
// waits, and finishes once the holder releases the tree. Two builds of one tree would otherwise
// rewrite the units each other compiles and cache objects under the wrong keys.
// Start `argv` in directory `dir` with its stdout and stderr in file `log`.
@platform(!wasm)
fn spawn_logged(argv: []str, log: str, dir: str) process::Child {
    let mut cmd = process::Command::new(argv);
    cmd.cwd = Some(dir);
    cmd.stdout = process::Redirect::Path(log);
    cmd.stderr = process::Redirect::Stdout;
    return process::spawn(cmd).unwrap();
}

// Release lock `h` here: the scope's end would release it only after the asserts that follow.
const fn drop_lock(_h: bsys::Lock) {}

// A test binary for WASI has no processes, and a WASI compiler takes no file lock.
@platform(!wasm)
@test
fn a_build_waits_for_the_holder_of_its_tree() {
    if cli::on_wasm() {
        return; // the compiler under test runs on WASI: no file locks
    }
    let p = cli::proj_new();
    p.mkfile("main.spc", "fn main() i32 {\n    return 0;\n}\n");
    assert(p.compile("main.spc").ok());
    let root = p.dir();
    let lock = format("{}/build/debug/.lock", root);
    let h = bsys::lock_file(&lock, 0);
    assert(h.held(), "the test takes the tree's lock");
    let log = format("{}/second.log", root);
    let argv: [str; 4] = [cli::superc_path(), "build", "--emit-c", "main.spc"];
    let mut child = spawn_logged(argv, &log, root);
    let mut told = false;
    for _ in 0..600 {
        if cli::read_text(&log).as_str().find("waiting for another build") >= 0 {
            told = true;
            break;
        }
        ptime::sleep(ptime::Duration::from_millis(50));
    }
    let still = child.try_wait().unwrap().is_none();
    drop_lock(h);
    assert(told, "the second build says it waits for the tree");
    assert(still, "the second build waits while the tree is held");
    assert(child.wait().unwrap() == process::ExitStatus::Code(0), "the second build finishes once the tree is free");
}

// A process killed while it holds jobserver slots gives them back: the system drops its slot locks at
// any end, a kill included. A build of a tree this test holds claims every free slot of the test's own
// four-slot jobserver, then waits; killed there, its slots are free for the next claim. (Under
// --test-no-fork the process keeps this jobserver for the later tests: a smaller budget, never a wrong
// result.)
// A test binary for WASI has no processes, and a WASI compiler takes no file lock and no jobserver slot.
@platform(!wasm)
@test
fn a_killed_build_gives_its_jobserver_slots_back() {
    if cli::on_wasm() {
        return; // the compiler under test runs on WASI: no file locks and no jobserver
    }
    let _js = cli::set_env("SC_JOBSERVER", "");
    assert(unsafe shim::sc_jobserver_init(4) == 1, "the test makes a jobserver of its own");
    // A manifest build takes its tree's lock with every slot it claimed (a serial script build hands
    // its slots back first).
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"main.spc\"\n");
    p.mkfile("main.spc", "fn main() i32 {\n    return 0;\n}\n");
    let root = p.dir();
    assert(cli::superc_env_in(root, "SC_LEAK_CHECK", "fatal", "build").ok(), "the tree builds");
    let lock = format("{}/build/debug/.lock", root);
    let h = bsys::lock_file(&lock, 0);
    assert(h.held(), "the test takes the tree's lock");
    let log = format("{}/build.log", root);
    let argv: [str; 3] = [cli::superc_path(), "build", "--jobs=4"];
    let mut child = spawn_logged(argv, &log, root);
    let mut told = false;
    for _ in 0..600 {
        if cli::read_text(&log).as_str().find("waiting for another build") >= 0 {
            told = true;
            break;
        }
        ptime::sleep(ptime::Duration::from_millis(50));
    }
    assert(told, "the build waits for the tree");
    assert_eq(unsafe shim::sc_jobserver_claim(4), 1);
    unsafe shim::sc_jobserver_release_claim();
    assert(child.kill().is_ok(), "the build is killed");
    let _ = child.wait();
    drop_lock(h);
    assert_eq(unsafe shim::sc_jobserver_claim(4), 4);
    unsafe shim::sc_jobserver_release_claim();
}

@test
fn exit_cases_01() {
    let mut b = h::ExitBatch::new();
    per_extend_bound_filtering(&mut b);
    string_non_default_allocator(&mut b);
    data_parallel_borrowed_capture_in_stored_closure(&mut b);
    data_parallel_closure_with_wide_captures(&mut b);
    ffi_bindings(&mut b);
    format_conformances(&mut b);
    ctfe_reinterpret_is_not_folded(&mut b);
    deep_aggregate_constant_chain(&mut b);
    ctfe_differential(&mut b);
    explicit_std_module_import(&mut b);
    method_reflection(&mut b);
    ctfe_zeroed_and_body_asserts(&mut b);
    interior_mutability_via_unsafe_cell(&mut b);
    build_constants_of_no_platform(&mut b);
    b.run();
}
