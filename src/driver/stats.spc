// Per-build phase timing and memory statistics (`SC_BUILD_STATS`, `SC_BUILD_MEM`).
// Records monotonic timestamps across `B_*` pipeline boundaries and allocation/RSS samples
// at five memory boundaries, appending one JSON object to stderr (`"-"`) or a file.
// Zero-overhead no-op when neither `SC_BUILD_STATS` nor `arm()` is active.
import stdio;
import stdlib;
import std::platform::process;
import std::parallel::platform as platform;
import lsp::json as ljson;

// Bound to `std/rt/base.spc` leak tracker counters.
extern "C" {
    fn sc_lk_stats_enable() i32;
    fn sc_lk_epoch_set(e: u32) void;
    fn sc_lk_stats(out: *mut u64) void;
}

/// Pipeline phase boundaries in execution order; phase `k` spans `t[k - 1]..t[k]`.
pub(package) const B_START: usize = 0;
pub(package) const B_SETUP: usize = 1;
pub(package) const B_STAMP: usize = 2;
pub(package) const B_LOAD: usize = 3;
pub(package) const B_RESOLVE: usize = 4;
pub(package) const B_TYPECHECK: usize = 5;
pub(package) const B_BORROWCK: usize = 6;
pub(package) const B_CHECKS: usize = 7;
pub(package) const B_PREPARE: usize = 8;
pub(package) const B_PLAN: usize = 9;
pub(package) const B_RENDER: usize = 10;
pub(package) const B_PUBLISH: usize = 11;
pub(package) const B_SYNC: usize = 12;
pub(package) const B_LINK: usize = 13;
pub(package) const B_COUNT: usize = 14;
/// Backend sub-boundaries past `B_COUNT`, delivered only to `PhaseHook` via `mark_sub`.
pub(package) const S_LOWERED: usize = B_COUNT;
pub(package) const S_GENERATED: usize = B_COUNT + 1;

const MEM_N: usize = 5;
const EPOCHS: usize = 8;
const STATS_WORDS: usize = 18;
const LIVE_N: usize = 80;
static_assert(STATS_WORDS == 2 + 2 * EPOCHS, "the sc_lk_stats record is two counters plus a pair per epoch");
static_assert(LIVE_N == MEM_N * EPOCHS * 2, "one (count, bytes) pair per boundary and epoch");

/// Per-build stage timings, RSS/allocator snapshots, C-shard counts, and re-lowering counters.
pub(package) struct BuildStats {
    pub(package) t: Array<u64, B_COUNT>, // nanosecond duration per `B_*` pipeline stage
    pub(package) mem_on: bool,
    pub(package) rss: Array<i64, MEM_N>,
    pub(package) alloc_n: Array<u64, MEM_N>,
    pub(package) alloc_bytes: Array<u64, MEM_N>,
    pub(package) live: Array<u64, LIVE_N>,
    pub(package) skip_emit: bool,
    pub(package) jobs: u32,
    pub(package) total_c: usize,
    pub(package) stale_n: usize,
    pub(package) linked: bool,
    pub(package) rc: i32,
    pub(package) profile: String,
    pub(package) bin: String,
    pub(package) relower_reflect: u64,
    pub(package) relower_zst: u64,
}

/// Phase boundary observer invoked by `mark` and `mark_sub` even when stats collection is off.
/// Ownership: caller must keep the pointee alive while installed via `set_hook`.
pub(package) struct PhaseHook {
    pub(package) ctx: *mut void,
    pub(package) at: fn(*mut void, usize) void,
}

static mut G_STATS: *mut BuildStats = null
    invariant G_STATS == null || Global::owns(G_STATS, sizeof(BuildStats), alignof(BuildStats));
static mut G_ARMED: bool = false;
static mut G_HOOK: *const PhaseHook = null;

/// Install phase observer `h`; pass `null` to clear.
pub(package) fn set_hook(h: *const PhaseHook) {
    unsafe G_HOOK = h;
}

/// Force stats retention for the next build even when `SC_BUILD_STATS` is unset.
pub(package) fn arm() {
    unsafe G_ARMED = true;
}

/// Return the active or last retained stats record, or `null` when collection is off.
pub(package) fn last() *mut BuildStats {
    return unsafe G_STATS;
}

/// Free the retained stats record, if any.
pub(package) fn release() {
    let g = unsafe G_STATS;
    if g == null {
        return;
    }
    unsafe G_STATS = null;
    g.free();
    let mut ga = Global {};
    unsafe ga.dealloc(g, sizeof(BuildStats), alignof(BuildStats));
}

/// Initialize stats collection for a build; call once before any phase work.
pub(package) fn begin() {
    release();
    if stdlib::getenv("SC_BUILD_STATS") == null && !unsafe G_ARMED {
        return;
    }
    // Bootstrap binaries linked against an older runtime return 0; omit memory columns rather than logging zeros.
    let mem = stdlib::getenv("SC_BUILD_MEM") != null && unsafe sc_lk_stats_enable() != 0;
    let mut ga = Global {};
    let g = (unsafe ga.alloc(sizeof(BuildStats), alignof(BuildStats))) as *mut BuildStats;
    unsafe g[0] = BuildStats {
        t: Array::<u64, B_COUNT>::new(),
        mem_on: mem,
        rss: Array::<i64, MEM_N>::new(),
        alloc_n: Array::<u64, MEM_N>::new(),
        alloc_bytes: Array::<u64, MEM_N>::new(),
        live: Array::<u64, LIVE_N>::new(),
        skip_emit: false,
        jobs: 0,
        total_c: 0,
        stale_n: 0,
        linked: false,
        rc: 0,
        profile: String::new(),
        bin: String::new(),
        relower_reflect: 0,
        relower_zst: 0,
    };
    unsafe G_STATS = g;
    if mem {
        unsafe sc_lk_epoch_set(0);
    }
}

const fn mem_index(b: usize) usize {
    if b == B_TYPECHECK {
        return 0;
    }
    if b == B_BORROWCK {
        return 1;
    }
    if b == B_PLAN {
        return 2;
    }
    if b == B_PUBLISH {
        return 3;
    }
    if b == B_LINK {
        return 4;
    }
    return MEM_N;
}

/// Stamp boundary `b` with the current monotonic timestamp, backfilling any unreached
/// earlier boundaries with the same instant so phase durations partition the build.
pub(package) fn mark(b: usize) {
    let h = unsafe G_HOOK;
    if h != null {
        let hr = unsafe &*h;
        hr.at(hr.ctx, b);
    }
    let gp = unsafe G_STATS;
    if gp == null {
        return;
    }
    let g = unsafe &mut *gp;
    assert(b < B_COUNT);
    let now = platform::now_ns();
    for i in 0..b + 1 {
        if g.t[i] == 0 {
            g.t[i] = now;
            let k = mem_index(i);
            if k < MEM_N {
                g.rss[k] = process::peak_rss().unwrap_or(0) as i64;
                if g.mem_on {
                    sample(g, k);
                    unsafe sc_lk_epoch_set(k as u32 + 1);
                }
            }
        }
    }
}

pub(package) fn mark_sub(s: usize) {
    let h = unsafe G_HOOK;
    if h != null {
        let hr = unsafe &*h;
        hr.at(hr.ctx, s);
    }
}

fn sample(g: &mut BuildStats, k: usize) {
    let mut w = Array::<u64, STATS_WORDS>::new();
    unsafe sc_lk_stats(&mut w[0]);
    g.alloc_n[k] = w[0];
    g.alloc_bytes[k] = w[1];
    for e in 0..EPOCHS {
        g.live[(k * EPOCHS + e) * 2] = w[2 + 2 * e];
        g.live[(k * EPOCHS + e) * 2 + 1] = w[3 + 2 * e];
    }
}

pub(package) fn relower(reflect: u64, zst: u64) {
    let gp = unsafe G_STATS;
    if gp == null {
        return;
    }
    let g = unsafe &mut *gp;
    g.relower_reflect = reflect;
    g.relower_zst = zst;
}

/// Finalize the build with exit code `rc`, emit JSON to `SC_BUILD_STATS` if set, and
/// release the record unless `arm()` requested retention.
pub(package) fn finish(rc: i32) {
    let g = unsafe G_STATS;
    if g == null {
        return;
    }
    unsafe (*g).rc = rc;
    mark(B_LINK);
    let sink = stdlib::get_env("SC_BUILD_STATS");
    if sink.is_some() {
        let mut out = String::with_capacity(2048);
        json(unsafe &*g, &mut out);
        out.push_byte(b'\n');
        let sv = sink.unwrap();
        let path = sv.as_str();
        if path == "-" {
            unsafe stdio::fwrite(out.as_str().ptr(), 1, out.len(), stdio::stderr());
        } else {
            let f = stdio::fopen(path, "ab");
            if f == null {
                eprintln("build: cannot append the build statistics to '{}'", path);
            } else {
                unsafe stdio::fwrite(out.as_str().ptr(), 1, out.len(), f);
                unsafe stdio::fclose(f);
            }
        }
    }
    if !unsafe G_ARMED {
        release();
    }
}

pub(package) const PHASE_NAMES: [str<'static>; 13] = [
    "setup",
    "stamp",
    "load",
    "resolve",
    "typecheck",
    "borrowck",
    "checks",
    "prepare",
    "plan",
    "render",
    "publish",
    "sync",
    "link",
];
static_assert(B_COUNT == 14, "one phase name per boundary after the start");
const MEM_NAMES: [str<'static>; 5] = ["frontend", "borrowck", "plan", "publish", "build"];
static_assert(MEM_N == 5, "one name per memory boundary");

fn push_ms(out: &mut String, ns: u64) {
    out.push_f64_prec(ns as f64 / 1000000.0, 3);
}

fn push_mib(out: &mut String, bytes: u64) {
    out.push_f64_prec(bytes as f64 / 1048576.0, 3);
}

fn push_bool(out: &mut String, v: bool) {
    if v {
        out.push_str("true");
    } else {
        out.push_str("false");
    }
}

pub(package) fn json(g: &BuildStats, out: &mut String) {
    out.push_str("{\"v\":2,\"ok\":");
    push_bool(out, g.rc == 0);
    out.push_str(",\"profile\":");
    ljson::dump_escaped(&g.profile, out);
    out.push_str(",\"bin\":");
    ljson::dump_escaped(&g.bin, out);
    out.push_str(",\"jobs\":");
    out.push_u64(g.jobs);
    out.push_str(",\"skip_emit\":");
    push_bool(out, g.skip_emit);
    out.push_str(",\"units\":");
    out.push_u64(g.total_c as u64);
    out.push_str(",\"stale\":");
    out.push_u64(g.stale_n as u64);
    out.push_str(",\"linked\":");
    push_bool(out, g.linked);
    out.push_str(",\"emit_cache\":");
    push_bool(out, stdlib::getenv("SC_NO_EMIT_CACHE") == null);
    out.push_str(",\"tu_cache\":");
    push_bool(out, stdlib::getenv("SC_NO_TU_CACHE") == null);
    out.push_str(",\"ms\":{");
    for k in 1..B_COUNT {
        if k != 1 {
            out.push_byte(b',');
        }
        ljson::dump_escaped(PHASE_NAMES[k - 1], out);
        out.push_byte(b':');
        push_ms(out, g.t[k] - g.t[k - 1]);
    }
    out.push_str(",\"total\":");
    push_ms(out, g.t[B_LINK] - g.t[B_START]);
    out.push_str("},\"relower\":{\"reflect\":");
    out.push_u64(g.relower_reflect);
    out.push_str(",\"zst\":");
    out.push_u64(g.relower_zst);
    out.push_str("},\"mem\":{\"on\":");
    push_bool(out, g.mem_on);
    out.push_str(",\"boundaries\":[");
    for k in 0..MEM_N {
        if k != 0 {
            out.push_byte(b',');
        }
        out.push_byte(b'{');
        out.push_str("\"at\":");
        ljson::dump_escaped(MEM_NAMES[k], out);
        out.push_str(",\"rss_mib\":");
        push_mib(out, g.rss[k] as u64);
        out.push_str(",\"alloc_n\":");
        out.push_u64(g.alloc_n[k]);
        out.push_str(",\"alloc_mib\":");
        push_mib(out, g.alloc_bytes[k]);
        let mut live_n: u64 = 0;
        let mut live_b: u64 = 0;
        for e in 0..EPOCHS {
            live_n += g.live[(k * EPOCHS + e) * 2];
            live_b += g.live[(k * EPOCHS + e) * 2 + 1];
        }
        out.push_str(",\"live_n\":");
        out.push_u64(live_n);
        out.push_str(",\"live_mib\":");
        push_mib(out, live_b);
        out.push_str(",\"survivors\":[");
        for e in 0..k + 1 {
            if e != 0 {
                out.push_byte(b',');
            }
            out.push_str("{\"from\":");
            ljson::dump_escaped(MEM_NAMES[e], out);
            out.push_str(",\"n\":");
            out.push_u64(g.live[(k * EPOCHS + e) * 2]);
            out.push_str(",\"mib\":");
            push_mib(out, g.live[(k * EPOCHS + e) * 2 + 1]);
            out.push_byte(b'}');
        }
        out.push_str("]}");
    }
    out.push_str("]}}");
}
