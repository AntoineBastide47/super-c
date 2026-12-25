// Benchmark harness, distribution statistics, optimization barriers, and runner state (`Bencher`, `Run`).
// Benchmarks run in two phases via `while b.running()`: warm-up plus timed throughput rounds
// (wall time, CPU cycles, process CPU time) with allocation accounting disabled, followed by
// diagnostic rounds with allocation accounting enabled. Reports distributions (min/median/p95/p99/sd),
// resident/stack/pool memory, and optional JSONL records to `$SC_BENCH_LOG`.
import stdio;
import stdlib;
import math;
import std::parallel::platform as platform;
import std::parallel::runtime as runtime;
import std::parallel::blocking as blocking;
import std::testing::bench_sys as sys;

const DEFAULT_ROUNDS: i32 = 100;
const DEFAULT_WARMUP: i32 = 1;
const DEFAULT_DIAG: i32 = 3;
const P99_MIN_SAMPLES: usize = 100;
const NO_P99: f64 = 0.0;
const UNAVAILABLE: f64 = -1.0;

static mut G_BUILD_ID: str<'static> = "";
static mut G_FLAGS: str<'static> = "";
static mut G_FAILED: bool = false;
static mut G_FRESH: bool = false;
static mut G_BURN_NS: f64 = 0.0;

/// Descriptive statistics of a sorted sample set computed by [`summarize`].
///
/// Note: `p99` is `0.0` when `n < 100`.
pub struct Summary {
    pub n: usize, /// number of samples
    pub min: f64, /// smallest sample
    pub median: f64, /// median (50th percentile)
    pub p95: f64, /// 95th percentile
    pub p99: f64, /// 99th percentile (`0.0` when `n < 100`)
    pub mean: f64, /// arithmetic mean
    pub sd: f64, /// population standard deviation
}

/// Sort `samples` in place and compute its [`Summary`] distribution.
///
/// Panics: `samples` is empty.
pub fn summarize(samples: &mut Vector<f64>) Summary {
    let n = samples.len();
    assert(n > 0);
    samples.sort();
    let mut sum: f64 = 0.0;
    for i in 0..n {
        sum = sum + samples[i];
    }
    let mean = sum / n as f64;
    let mut var: f64 = 0.0;
    for i in 0..n {
        let d = samples[i] - mean;
        var = var + d * d;
    }
    return Summary {
        n: n,
        min: samples[0],
        median: median_of(samples),
        p95: samples[(n * 95 + 99) / 100 - 1],
        p99: if n >= P99_MIN_SAMPLES {
            samples[(n * 99 + 99) / 100 - 1]
        } else {
            NO_P99
        },
        mean: mean,
        sd: math::sqrt(var / n as f64),
    };
}

/// Format a sorted-in-place sample distribution as note text (`name`, `unit`, median/p95/p99/max), or `""` if empty.
pub fn dist_text(name: str, unit: str, samples: &mut Vector<f64>) String {
    let mut t = String::new();
    if samples.len() == 0 {
        return t;
    }
    let sm = summarize(samples);
    t.push_str(name);
    t.push_str(": median ");
    t.push_f64_prec(sm.median, 2);
    t.push_str(" ");
    t.push_str(unit);
    t.push_str(", p95 ");
    t.push_f64_prec(sm.p95, 2);
    if sm.p99 != NO_P99 {
        t.push_str(", p99 ");
        t.push_f64_prec(sm.p99, 2);
    }
    t.push_str(", max ");
    t.push_f64_prec(samples[samples.len() - 1], 2);
    t.push_str(" (");
    t.push_u64(sm.n as u64);
    t.push_str(" samples)");
    return t;
}

/// Per-benchmark timing driver, counter collector, and report formatter passed to `@bench` functions.
@no_const
pub struct Bencher {
    name: String,
    units: i64,
    unit_name: String,
    samples: Vector<f64>,
    cycles: Vector<f64>,
    cpu: Vector<f64>,
    diag: Vector<f64>,
    extra: String,
    rounds: i32,
    warmup: i32,
    diag_rounds: i32,
    done: i32,
    diag_done: i32,
    phase: i32,
    cold: f64,
    t0: u64,
    excluded: u64,
    pause_at: u64,
    c0: i64,
    p0: i64,
    a0: i64,
    b0: i64,
    diag_calls: i64,
    diag_bytes: i64,
    work: i64,
    ok: i64,
    tallied: bool,
    rss_before: i64,
    rss_after: i64,
    stack_after: usize,
    pool_after: usize,
}

extend Bencher {
    /// Construct a fresh [`Bencher`] with default round counts (100 throughput, 1 warmup, 3 diagnostic).
    pub fn new(name: str) Bencher {
        return Bencher {
            name: String::from_str(name),
            units: 0,
            unit_name: String::from_str("op"),
            samples: Vector::<f64>::new(),
            cycles: Vector::<f64>::new(),
            cpu: Vector::<f64>::new(),
            diag: Vector::<f64>::new(),
            extra: String::new(),
            rounds: DEFAULT_ROUNDS,
            warmup: DEFAULT_WARMUP,
            diag_rounds: DEFAULT_DIAG,
            done: 0,
            diag_done: 0,
            phase: 0,
            cold: -1.0,
            t0: 0,
            excluded: 0,
            pause_at: 0,
            c0: 0,
            p0: 0,
            a0: 0,
            b0: 0,
            diag_calls: 0,
            diag_bytes: 0,
            work: 0,
            ok: 0,
            tallied: false,
            rss_before: -1,
            rss_after: -1,
            stack_after: 0,
            pool_after: 0,
        };
    }

    /// Set the number of throughput samples collected (default `100`; ignores `n <= 0`). Call before the loop.
    pub fn set_rounds(self: &mut Self, n: i32) {
        if n > 0 {
            self.rounds = n;
        }
    }

    /// Set the number of warm-up rounds excluded from throughput stats (default `1`; first round is recorded as cold).
    pub fn set_warmup(self: &mut Self, n: i32) {
        if n >= 0 {
            self.warmup = n;
        }
    }

    /// Set the number of extra diagnostic rounds run with allocation accounting enabled (default `3`; `0` disables).
    pub fn set_diag_rounds(self: &mut Self, n: i32) {
        if n >= 0 {
            self.diag_rounds = n;
        }
    }

    /// Declare how many work units each round processes so the report includes per-unit nanoseconds.
    pub fn each(self: &mut Self, units: i64) {
        self.units = units;
    }

    /// Set the unit label printed alongside per-unit timings (default `"op"`).
    pub fn unit(self: &mut Self, name: str) {
        self.unit_name.clear();
        self.unit_name.push_str(name);
    }

    /// Replace the custom note printed on the report's final row and logged in JSONL.
    pub fn note(self: &mut Self, s: str) {
        self.extra.clear();
        self.extra.push_str(s);
    }

    /// Append `s` to the custom report note, separated by `"; "` when non-empty.
    pub fn note_more(self: &mut Self, s: str) {
        if self.extra.len() != 0 {
            self.extra.push_str("; ");
        }
        self.extra.push_str(s);
    }

    /// Accumulate `done` work units performed and `ok` validated in the current round.
    ///
    /// Note: [`Bencher::report`] fails the benchmark run if total `ok != done`.
    pub fn tally(self: &mut Self, done: i64, ok: i64) {
        self.work = self.work + done;
        self.ok = self.ok + ok;
        self.tallied = true;
    }

    /// Advance the benchmark state machine: close the previous round, record samples, and start the next.
    ///
    /// Note: returns `false` once all warm-up, throughput, and diagnostic rounds finish.
    pub fn running(self: &mut Self) bool {
        // Stop wall clock first so counter reads stay outside the timed interval.
        let now = platform::now_ns();
        if self.done > 0 {
            if self.pause_at != 0 {
                self.excluded = self.excluded + (now - self.pause_at);
                self.pause_at = 0;
            }
            let dt = (now - self.t0 - self.excluded) as f64 / 1000000000.0;
            if self.phase == 0 {
                if self.done == 1 && self.warmup > 0 {
                    self.cold = dt;
                }
                if self.done > self.warmup {
                    self.samples.push(dt);
                    if unsafe sys::sc_bs_cycles_scope() != 0 {
                        self.cycles.push((unsafe sys::sc_bs_cycles() - self.c0) as f64);
                    }
                    let p1 = unsafe sys::sc_bs_cpu_ns();
                    if p1 >= 0 && self.p0 >= 0 {
                        self.cpu.push((p1 - self.p0) as f64);
                    }
                }
            } else {
                // Read allocation counters before pushing `dt` so runner growth is not charged to the round.
                self.diag_calls = self.diag_calls + (unsafe sys::sc_bs_alloc_calls() - self.a0);
                self.diag_bytes = self.diag_bytes + (unsafe sys::sc_bs_alloc_bytes() - self.b0);
                self.diag.push(dt);
            }
        } else {
            self.rss_before = unsafe sys::sc_bs_rss_now();
        }
        if self.phase == 0 && self.done >= self.warmup + self.rounds {
            self.rss_after = unsafe sys::sc_bs_rss_now();
            self.stack_after = platform::stack_bytes();
            self.pool_after = runtime::pool_retained_bytes();
            if self.diag_rounds == 0 || unsafe sys::sc_bs_alloc_supported() == 0 {
                return false;
            }
            self.phase = 1;
            unsafe sys::sc_bs_alloc_enable(1);
        }
        if self.phase == 1 {
            if self.diag_done >= self.diag_rounds {
                unsafe sys::sc_bs_alloc_enable(0);
                return false;
            }
            self.diag_done = self.diag_done + 1;
            self.a0 = unsafe sys::sc_bs_alloc_calls();
            self.b0 = unsafe sys::sc_bs_alloc_bytes();
        }
        self.done = self.done + 1;
        self.excluded = 0;
        self.pause_at = 0;
        self.c0 = unsafe sys::sc_bs_cycles();
        self.p0 = unsafe sys::sc_bs_cpu_ns();
        self.t0 = platform::now_ns();
        return true;
    }

    /// Pause the round timer to exclude per-round setup; pair with [`Bencher::resume`].
    pub fn pause(self: &mut Self) {
        if self.pause_at == 0 {
            self.pause_at = platform::now_ns();
        }
    }

    /// Resume the round timer after [`Bencher::pause`].
    pub fn resume(self: &mut Self) {
        if self.pause_at != 0 {
            self.excluded = self.excluded + (platform::now_ns() - self.pause_at);
            self.pause_at = 0;
        }
    }

    /// Borrow the collected throughput samples in seconds (oldest first).
    pub fn samples(self: &Self) &Vector<f64> {
        return &self.samples;
    }

    /// Print the formatted benchmark report to stdout and append a JSONL record to `$SC_BENCH_LOG`.
    pub fn report(self: &mut Self) {
        let n = self.samples.len();
        if n == 0 {
            println("");
            println("{}", self.name.as_str());
            println("  no samples");
            return;
        }
        // 1. Validate work accounting and print wall-time distribution (`median`, `min`, `p95`, `p99`, `sd`).
        if self.tallied && self.ok != self.work {
            let mut what = String::from_str(&self.name);
            what.push_str(": validated ");
            what.push_i64(self.ok);
            what.push_str(" of ");
            what.push_i64(self.work);
            what.push_str(" work units");
            fail(&what);
        }
        let sm = summarize(&mut self.samples);
        println("");
        println("{}", self.name.as_str());
        print_label("time (ms)");
        unsafe stdio::printf(
            "median %.3f  min %.3f  p95 %.3f".ptr() as *const char,
            sm.median * 1000.0,
            sm.min * 1000.0,
            sm.p95 * 1000.0,
        );
        if sm.p99 > 0.0 {
            unsafe stdio::printf("  p99 %.3f".ptr() as *const char, sm.p99 * 1000.0);
        }
        unsafe stdio::printf("  sd %.3f  (%zu rounds)\n".ptr() as *const char, sm.sd * 1000.0, n);
        if self.cold >= 0.0 {
            print_label("first round");
            unsafe stdio::printf(
                "%.3f ms (cold caches; not in the times above)\n".ptr() as *const char,
                self.cold * 1000.0,
            );
        }
        if self.units > 0 {
            let mut per = String::from_str("per ");
            per.push_str(&self.unit_name);
            print_label(&per);
            unsafe stdio::printf("%.1f ns\n".ptr() as *const char, sm.median * 1000000000.0 / self.units as f64);
        }

        // 2. Print CPU time, hardware cycles, allocation diagnostics, and RSS/stack/pool memory lines.
        print_label("cpu");
        let mut cpu_ms: f64 = UNAVAILABLE;
        if self.cpu.len() != 0 {
            let sp = summarize(&mut self.cpu);
            cpu_ms = sp.median / 1000000.0;
            unsafe stdio::printf("%.3f ms per round".ptr() as *const char, cpu_ms);
        } else {
            unsafe stdio::printf("time unavailable".ptr() as *const char);
        }
        let mut mcyc: f64 = UNAVAILABLE;
        if self.cycles.len() != 0 {
            let sc = summarize(&mut self.cycles);
            mcyc = sc.median / 1000000.0;
            unsafe stdio::printf(
                ", %.2f M cycles per round (%s)\n".ptr() as *const char,
                mcyc,
                cycles_scope_name().ptr() as *const char,
            );
        } else {
            unsafe stdio::printf(", cycles unavailable\n".ptr() as *const char);
        }
        if self.tallied {
            print_label("work");
            unsafe stdio::printf("%lld units, %lld validated\n".ptr() as *const char, self.work, self.ok);
        }

        print_label("alloc");
        let dn = self.diag.len();
        let mut calls_pr: f64 = UNAVAILABLE;
        let mut bytes_pr: f64 = UNAVAILABLE;
        let mut diag_ms: f64 = UNAVAILABLE;
        if dn != 0 {
            calls_pr = self.diag_calls as f64 / dn as f64;
            bytes_pr = self.diag_bytes as f64 / dn as f64;
            let sd = summarize(&mut self.diag);
            diag_ms = sd.median * 1000.0;
            let cfmt = if (calls_pr as i64) as f64 == calls_pr {
                "%.0f calls, "
            } else {
                "%.2f calls, "
            };
            unsafe stdio::printf(cfmt.ptr() as *const char, calls_pr);
            print_bytes(bytes_pr);
            unsafe stdio::printf(" per round".ptr() as *const char);
            if self.units > 0 {
                unsafe stdio::printf(
                    " (%.2f calls per %s)".ptr() as *const char,
                    calls_pr / self.units as f64,
                    self.unit_name.cstr(),
                );
            }
            unsafe stdio::printf("; counted in %zu extra rounds, median %.3f ms".ptr() as *const char, dn, diag_ms);
            if sm.median > 0.0 {
                unsafe stdio::printf(" (%+.1f%%)".ptr() as *const char, (sd.median / sm.median - 1.0) * 100.0);
            }
            unsafe stdio::printf("\n".ptr() as *const char);
        } else if unsafe sys::sc_bs_alloc_supported() == 0 {
            unsafe stdio::printf("unavailable on this platform\n".ptr() as *const char);
        } else {
            unsafe stdio::printf("not counted\n".ptr() as *const char);
        }
        print_label("memory");
        let peak = unsafe sys::sc_bs_rss_peak();
        if peak >= 0 {
            unsafe stdio::printf("peak rss ".ptr() as *const char);
            print_bytes(peak as f64);
            if !unsafe G_FRESH {
                unsafe stdio::printf(" (whole process, not this benchmark alone)".ptr() as *const char);
            }
        } else {
            unsafe stdio::printf("peak rss unavailable".ptr() as *const char);
        }
        if self.rss_after >= 0 && self.rss_before >= 0 {
            unsafe stdio::printf(", rss after ".ptr() as *const char);
            print_bytes(self.rss_after as f64);
            unsafe stdio::printf(
                " (%+.1f MiB in the rounds)".ptr() as *const char,
                (self.rss_after - self.rss_before) as f64 / 1048576.0,
            );
        }
        unsafe stdio::printf(", task stacks ".ptr() as *const char);
        print_bytes(self.stack_after as f64);
        unsafe stdio::printf(", pool ".ptr() as *const char);
        print_bytes(self.pool_after as f64);
        unsafe stdio::printf("\n".ptr() as *const char);
        if self.extra.len() != 0 {
            print_label("note");
            println("{}", self.extra.as_str());
        }

        // 3. Serialize the structured JSONL v1 benchmark record to `$SC_BENCH_LOG`.
        let mut js = String::with_capacity(1024);
        js.push_str("{\"v\":1,\"name\":");
        json_str(&mut js, &self.name);
        json_identity(&mut js);
        js.push_str(",\"rounds\":");
        js.push_u64(n as u64);
        js.push_str(",\"warmup\":");
        js.push_i64(self.warmup);
        js.push_str(",\"unit\":");
        json_str(&mut js, &self.unit_name);
        js.push_str(",\"units\":");
        js.push_i64(self.units);
        js.push_str(",\"cold_ms\":");
        js.push_f64_prec(
            if self.cold >= 0.0 {
                self.cold * 1000.0
            } else {
                UNAVAILABLE
            },
            3,
        );
        json_dist(&mut js, "ms", &sm, 1000.0);
        js.push_str(",\"ns_per_unit\":");
        js.push_f64_prec(
            if self.units > 0 {
                sm.median * 1000000000.0 / self.units as f64
            } else {
                UNAVAILABLE
            },
            1,
        );
        js.push_str(",\"mcyc_per_round\":");
        js.push_f64_prec(mcyc, 3);
        js.push_str(",\"cycles_scope\":");
        json_str(&mut js, cycles_scope_name());
        js.push_str(",\"cpu_ms_per_round\":");
        js.push_f64_prec(cpu_ms, 3);
        js.push_str(",\"alloc_calls_per_round\":");
        js.push_f64_prec(calls_pr, 1);
        js.push_str(",\"alloc_bytes_per_round\":");
        js.push_f64_prec(bytes_pr, 0);
        js.push_str(",\"diag_rounds\":");
        js.push_u64(dn as u64);
        js.push_str(",\"diag_ms_median\":");
        js.push_f64_prec(diag_ms, 3);
        js.push_str(",\"rss_peak_bytes\":");
        js.push_i64(peak);
        js.push_str(",\"rss_peak_independent\":");
        js.push_str(
            if unsafe G_FRESH {
                "true"
            } else {
                "false"
            },
        );
        js.push_str(",\"rss_now_bytes\":");
        js.push_i64(self.rss_after);
        js.push_str(",\"rss_before_bytes\":");
        js.push_i64(self.rss_before);
        js.push_str(",\"stack_bytes\":");
        js.push_u64(self.stack_after as u64);
        js.push_str(",\"pool_bytes\":");
        js.push_u64(self.pool_after as u64);
        js.push_str(",\"work\":");
        js.push_i64(self.work);
        js.push_str(",\"ok\":");
        js.push_i64(self.ok);
        js.push_str(",\"note\":");
        json_str(&mut js, &self.extra);
        js.push_byte(b'}');
        log_line(&js);
    }
}

fn print_label(label: str) {
    unsafe stdio::printf("  %-14.*s".ptr() as *const char, label.len() as i32, label.ptr() as *const char);
}

fn print_bytes(bytes: f64) {
    if bytes < 1024.0 {
        unsafe stdio::printf("%.0f B".ptr() as *const char, bytes);
    } else if bytes < 1048576.0 {
        unsafe stdio::printf("%.1f KiB".ptr() as *const char, bytes / 1024.0);
    } else {
        unsafe stdio::printf("%.1f MiB".ptr() as *const char, bytes / 1048576.0);
    }
}

const fn median_of(v: &Vector<f64>) f64 {
    let n = v.len();
    if n % 2 == 0 {
        return (v[n / 2 - 1] + v[n / 2]) / 2.0;
    }
    return v[n / 2];
}

fn cycles_scope_name() str<'static> {
    let s = unsafe sys::sc_bs_cycles_scope();
    if s == 0 {
        return "unavailable";
    }
    if (s & sys::CYC_ALL) == 0 {
        return "calling thread only";
    }
    if (s & sys::CYC_EXISTING) == 0 {
        return "threads created after start, kernel excluded";
    }
    if (s & sys::CYC_KERNEL) != 0 {
        return "all threads, kernel included";
    }
    return "all threads, kernel excluded";
}

/// Append `s` as a JSON-escaped quoted string to `js`.
pub fn json_str(js: &mut String, s: str) {
    js.push_byte(b'"');
    for i in 0..s.len() {
        let c = s[i];
        if c == b'"' || c == b'\\' {
            js.push_byte(b'\\');
        }
        if c < 32 {
            js.push_byte(b' ');
        } else {
            js.push_byte(c);
        }
    }
    js.push_byte(b'"');
}

/// Append `,"name":{...}` encoding `sm` scaled by `scale` to `js`.
pub fn json_dist(js: &mut String, name: str, sm: &Summary, scale: f64) {
    js.push_str(",\"");
    js.push_str(name);
    js.push_str("\":{\"n\":");
    js.push_u64(sm.n as u64);
    js.push_str(",\"min\":");
    js.push_f64_prec(sm.min * scale, 3);
    js.push_str(",\"median\":");
    js.push_f64_prec(sm.median * scale, 3);
    js.push_str(",\"p95\":");
    js.push_f64_prec(sm.p95 * scale, 3);
    js.push_str(",\"p99\":");
    js.push_f64_prec(sm.p99 * scale, 3);
    js.push_str(",\"mean\":");
    js.push_f64_prec(sm.mean * scale, 3);
    js.push_str(",\"sd\":");
    js.push_f64_prec(sm.sd * scale, 3);
    js.push_byte(b'}');
}

/// Append shared build, flag, OS, architecture, CPU, and worker-pool identity fields to `js`.
pub fn json_identity(js: &mut String) {
    js.push_str(",\"build\":");
    json_str(js, unsafe G_BUILD_ID);
    js.push_str(",\"flags\":");
    json_str(js, unsafe G_FLAGS);
    js.push_str(",\"os\":");
    json_str(js, unsafe str::from_cstr(sys::sc_bs_os()));
    js.push_str(",\"arch\":");
    json_str(js, unsafe str::from_cstr(sys::sc_bs_arch()));
    let mut cpu = Array::<char, 256>::new();
    if unsafe sys::sc_bs_cpu_model(&mut cpu[0], 256) != 0 {
        cpu[0] = 0 as char;
    }
    js.push_str(",\"cpu\":");
    json_str(js, str::from_cbuf(&cpu));
    js.push_str(",\"ncpu\":");
    js.push_u64(platform::ncpu() as u64);
    js.push_str(",\"workers\":");
    js.push_u64(runtime::worker_count() as u64);
    js.push_str(",\"blocking_threads\":");
    js.push_u64(blocking::MAX_THREADS as u64);
    js.push_str(",\"fresh_process\":");
    js.push_str(
        if unsafe G_FRESH {
            "true"
        } else {
            "false"
        },
    );
}

/// Append one JSONL record line to `$SC_BENCH_LOG` when set; marks the run failed if opening fails.
pub fn log_line(line: str) {
    let outp = stdlib::getenv("SC_BENCH_LOG");
    if outp == null {
        return;
    }
    let path = unsafe str::from_cstr(outp);
    let f = stdio::fopen(path, "ab");
    if f == null {
        let mut what = String::from_str("cannot append to SC_BENCH_LOG=");
        what.push_str(path);
        fail(&what);
        return;
    }
    unsafe stdio::fwrite(line.ptr(), 1, line.len(), f);
    unsafe stdio::fputc(10, f);
    unsafe stdio::fclose(f);
}

/// Prevent dead-code elimination or constant folding of `v` via an external compiler memory barrier.
pub fn black_box(v: u64) {
    unsafe sys::sc_bs_sink(v);
}

/// Execute `rounds` iterations of a data-dependent multiply-add chain seeded from the barrier sink.
///
/// Note: feed the return value to [`black_box`]; both seed and multiplier are runtime-opaque so
/// LLVM cannot close-form or fold multi-step powers.
pub fn burn(rounds: i64) u64 {
    let k: u64 = unsafe sys::sc_bs_sunk() | 1;
    let mut acc = k;
    for i in 0..rounds {
        acc = acc.wrapping_mul(k).wrapping_add(i as u64);
    }
    return acc;
}

/// Return the calibrated nanoseconds per iteration of [`burn`] (`0.0` before [`begin`]).
pub fn burn_ns_per_iter() f64 {
    return unsafe G_BURN_NS;
}

// Fail if the dependent multiply chain runs below 0.25 ns/iter, indicating the barrier was optimized away.
fn calibrate() {
    let n: i64 = 1 << 22;
    let mut best: f64 = 0.0;
    for r in 0..3 {
        let t0 = platform::now_ns();
        black_box(burn(n));
        let dt = (platform::now_ns() - t0) as f64 / n as f64;
        if r == 0 || dt < best {
            best = dt;
        }
    }
    unsafe G_BURN_NS = best;
    if best < 0.25 {
        fail("the optimisation barrier does not hold: burn() runs under 0.25 ns per iteration");
    }
}

const fn filter_of<'a>(argv: &Vector<str<'a>>) str<'a> {
    for i in 0..argv.len() {
        let a = argv[i];
        if a.starts_with("--filter=") {
            return a.slice(9, a.len());
        }
    }
    return "";
}

const fn selected(name: str, filter: str) bool {
    return filter.len() == 0 || name.contains(filter);
}

const fn has_flag(argv: &Vector<str>, flag: str) bool {
    for i in 0..argv.len() {
        if argv[i] == flag {
            return true;
        }
    }
    return false;
}

/// Initialize the benchmark runner with `build_id` and `flags`, open cycle counters, and calibrate [`burn`].
///
/// Note: must be called on the main thread before any worker or blocking pool spawns threads.
pub fn begin(build_id: str<'static>, flags: str<'static>) {
    unsafe G_BUILD_ID = build_id;
    unsafe G_FLAGS = flags;
    let _ = unsafe sys::sc_bs_cycles_scope();
    calibrate();
    let mut cpu = Array::<char, 256>::new();
    if unsafe sys::sc_bs_cpu_model(&mut cpu[0], 256) != 0 {
        unsafe stdio::snprintf(&mut cpu[0], 256, "%s".ptr() as *const char, "unknown CPU".ptr() as *const char);
    }
    println("");
    println("running benchmarks (build {}; {})", build_id, flags);
    unsafe stdio::printf(
        "  %s %s, %s, %zu cpus; %zu workers, %zu blocking threads; cycles: %s; allocations: %s; burn %.2f ns/iter\n".ptr() as *const char,
        sys::sc_bs_os(),
        sys::sc_bs_arch(),
        (&cpu[0]) as *const char,
        platform::ncpu(),
        runtime::worker_count(),
        blocking::MAX_THREADS,
        cycles_scope_name().ptr() as *const char,
        if sys::sc_bs_alloc_supported() != 0 {
            "counted in extra rounds".ptr() as *const char
        } else {
            "unavailable on this platform".ptr() as *const char
        },
        G_BURN_NS,
    );
}

/// Return the `build_id` string supplied to [`begin`].
pub fn build_id() str<'static> {
    return unsafe G_BUILD_ID;
}

/// Mark the benchmark run as failed with reason `what` (printed to stderr; causes non-zero exit).
pub fn fail(what: str) {
    unsafe G_FAILED = true;
    eprintln("bench: FAILED: {}", what);
}

// Join blocking pool before runtime shutdown because blocking threads are managed separately.
fn shutdown_pools() {
    blocking::shutdown();
    runtime::shutdown();
}

/// Runner session state tracking `--filter`, fork isolation, and executed benchmark count.
///
/// Note: generated runners invoke `@bench` functions directly rather than through function values
/// to keep package-wide coroutine/cancellation reachability accurate.
pub struct Run {
    filter: String,
    can_fork: bool,
    ran: i32,
    child: bool,
}

extend Run {
    /// Parse runner arguments (`--filter=SUBSTR`, `--in-process`) into a [`Run`] controller.
    pub fn new(argv: &Vector<str>) Run {
        return Run {
            filter: String::from_str(filter_of(argv)),
            can_fork: !has_flag(argv, "--in-process"),
            ran: 0,
            child: false,
        };
    }

    /// Decide whether `name` runs in this process, forking an isolated child by default when supported.
    ///
    /// Note: in parent mode, waits for the forked child, records non-zero exits via [`fail`], and returns `false`.
    pub fn wants(self: &mut Self, name: str) bool {
        if !selected(name, &self.filter) {
            return false;
        }
        self.ran = self.ran + 1;
        if !self.can_fork {
            return true;
        }
        unsafe sys::sc_bs_flush();
        let pid = unsafe sys::sc_bs_fork();
        if pid == 0 {
            unsafe G_FRESH = true;
            unsafe G_FAILED = false;
            self.child = true;
            return true;
        }
        if pid < 0 {
            self.can_fork = false;
            return true;
        }
        let code = unsafe sys::sc_bs_wait(pid);
        if code != 0 {
            let mut what = String::from_str(name);
            if code > 128 {
                what.push_str(" died with signal ");
                what.push_i64(code - 128);
            } else {
                what.push_str(" exited with code ");
                what.push_i64(code);
            }
            fail(&what);
        }
        return false;
    }

    /// Finish one benchmark: print/log `b` unless `quiet`, shut down pools in a child, and return exit code (`-1` in parent).
    pub fn done(self: &Self, b: &mut Bencher, quiet: bool) i32 {
        if !quiet {
            b.report();
        }
        if !self.child {
            return -1;
        }
        shutdown_pools();
        return if unsafe G_FAILED {
            1
        } else {
            0
        };
    }

    /// Finalize the benchmark session, shut down runtime pools, print summary count, and return process exit code.
    ///
    /// Note: returns `1` if a non-empty filter matched zero benchmarks or any benchmark called [`fail`].
    pub fn end(self: &Self) i32 {
        shutdown_pools();
        println("");
        println("{} benchmark(s)", self.ran);
        if self.ran == 0 && self.filter.len() != 0 {
            eprintln("bench: no benchmark name contains '{}'", self.filter.as_str());
            return 1;
        }
        if unsafe G_FAILED {
            eprintln("bench: a benchmark reported a failure (see above)");
            return 1;
        }
        return 0;
    }
}
