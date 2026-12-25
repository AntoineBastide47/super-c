// Scoped C-emission profiler: tracks wall time, call counts, allocation totals (when `SC_BUILD_MEM`
// enables the runtime tracker), and re-lowering tallies across compiler contexts. Shard probes
// merge into the master probe for `SC_CEMIT_STATS`; when disabled, timing calls are single branches.
import std::parallel::platform as platform;

// Runtime allocation counters (`std/rt/base.spc`); writes `[alloc_calls, alloc_bytes]` into `out`.
extern "C" {
    fn sc_lk_counts(out: *mut u64) void;
}

/// Region slots; `P_COUNT` leaves headroom beyond `REGION_NAMES` for non-C backend callers.
pub(package) const P_GRAPH: usize = 0;
pub(package) const P_ACQUIRE: usize = 1;
pub(package) const P_RELOWER_REFLECT: usize = 2;
pub(package) const P_RELOWER_ZST: usize = 3;
pub(package) const P_INLINE: usize = 4;
pub(package) const P_DROPS: usize = 5;
pub(package) const P_SYM: usize = 6;
pub(package) const P_DECL: usize = 7;
pub(package) const P_RENDER: usize = 8;
pub(package) const P_ASSEMBLE: usize = 9;
pub(package) const P_PUBLISH: usize = 10;
pub(package) const P_SYNC: usize = 11;
pub(package) const P_COUNT: usize = 17;

pub(package) const C_TAKEN: usize = 0;
pub(package) const C_LOWERED: usize = 1;
pub(package) const C_RELOWER_REFLECT: usize = 2;
pub(package) const C_RELOWER_ZST: usize = 3;
pub(package) const C_BODIES: usize = 4;
pub(package) const C_INSTANCES: usize = 5;
pub(package) const C_OUT_BYTES: usize = 6;
pub(package) const C_TPL_REFLECT: usize = 7;
pub(package) const C_TPL_ZST: usize = 8;
pub(package) const C_INST_REFLECT: usize = 9;
pub(package) const C_INST_ZST: usize = 10;
pub(package) const C_SAME_REFLECT: usize = 11;
pub(package) const C_SAME_ZST: usize = 12;
pub(package) const C_KEEP_REFLECT: usize = 13;
pub(package) const C_KEEP_ZST: usize = 14;
pub(package) const C_COUNT: usize = 15;

const REGION_NAMES: [str<'static>; 12] = [
    "graph",
    "acquire",
    "relower-refl",
    "relower-zst",
    "inline",
    "drops",
    "sym",
    "decl",
    "render",
    "assemble",
    "publish",
    "sync",
];
static_assert(P_COUNT >= 12, "one slot per emission region");

/// Per-emitter instrumentation counters for C emission phases (`ns`, `calls`, allocation counts
/// `an`/`ab`, and event counters `c`), active only when `--stats` or allocation profiling is enabled.
pub(package) struct Probe {
    pub(package) on: bool,
    pub(package) mem: bool, // runtime allocation tracker active
    pub(package) ns: Array<u64, P_COUNT>,
    pub(package) calls: Array<u64, P_COUNT>,
    pub(package) an: Array<u64, P_COUNT>, // allocation call count
    pub(package) ab: Array<u64, P_COUNT>, // requested bytes
    pub(package) c: Array<u64, C_COUNT>,
}

/// Start-of-phase timestamp and allocation snapshot paired with `Probe::stop`.
pub(package) struct Mark {
    pub(package) ns: u64,
    pub(package) an: u64,
    pub(package) ab: u64,
}

pub(package) const fn mark_none() Mark {
    return Mark { ns: 0, an: 0, ab: 0 };
}

extend Probe {
    pub(package) fn new(on: bool, mem: bool) Probe {
        return Probe {
            on: on,
            mem: on && mem,
            ns: Array::<u64, P_COUNT>::new(),
            calls: Array::<u64, P_COUNT>::new(),
            an: Array::<u64, P_COUNT>::new(),
            ab: Array::<u64, P_COUNT>::new(),
            c: Array::<u64, C_COUNT>::new(),
        };
    }

    pub(package) fn start(self: &Self) Mark {
        if !self.on {
            return mark_none();
        }
        let mut m = Mark { ns: platform::now_ns(), an: 0, ab: 0 };
        if self.mem {
            let mut w = Array::<u64, 2>::new();
            // Safety: `w` holds 2 writable `u64` slots matching `sc_lk_counts`'s out-pointer contract.
            unsafe sc_lk_counts(&mut w[0]);
            m.an = w[0];
            m.ab = w[1];
        }
        return m;
    }

    pub(package) fn stop(self: &mut Self, k: usize, m: Mark) {
        if !self.on {
            return;
        }
        assert(k < P_COUNT);
        self.ns[k] += platform::now_ns() - m.ns;
        self.calls[k] += 1;
        if self.mem {
            let mut w = Array::<u64, 2>::new();
            // Safety: `w` holds 2 writable `u64` slots matching `sc_lk_counts`'s out-pointer contract.
            unsafe sc_lk_counts(&mut w[0]);
            self.an[k] += w[0] - m.an;
            self.ab[k] += w[1] - m.ab;
        }
    }

    /// End region `k` started at `m`, subtracting work already attributed to `inner` since `(ns0, an0, ab0)`.
    pub(package) fn stop_less(self: &mut Self, k: usize, m: Mark, inner: usize, ns0: u64, an0: u64, ab0: u64) {
        if !self.on {
            return;
        }
        assert(k < P_COUNT);
        assert(inner < P_COUNT);
        let dt = platform::now_ns() - m.ns;
        let inner_dt = self.ns[inner] - ns0;
        assert(inner_dt <= dt);
        self.ns[k] += dt - inner_dt;
        self.calls[k] += 1;
        if self.mem {
            let mut w = Array::<u64, 2>::new();
            // Safety: `w` holds 2 writable `u64` slots matching `sc_lk_counts`'s out-pointer contract.
            unsafe sc_lk_counts(&mut w[0]);
            self.an[k] += w[0] - m.an - (self.an[inner] - an0);
            self.ab[k] += w[1] - m.ab - (self.ab[inner] - ab0);
        }
    }

    pub(package) fn count(self: &mut Self, k: usize, n: u64) {
        assert(k < C_COUNT);
        self.c[k] += n;
    }

    /// Fold `other` into `self`. Always merges `c` tallies even when timing (`on`) is off.
    pub(package) const fn merge(self: &mut Self, other: &Probe) {
        for k in 0..C_COUNT {
            self.c[k] += other.c[k];
        }
        if !self.on {
            return;
        }
        for k in 0..P_COUNT {
            self.ns[k] += other.ns[k];
            self.calls[k] += other.calls[k];
            self.an[k] += other.an[k];
            self.ab[k] += other.ab[k];
        }
    }

    pub(package) fn report_regions(self: &Self, out: &mut String, title: str, names: []str) {
        out.push_str(title);
        for _i in title.len()..22 {
            out.push_byte(b' ');
        }
        out.push_str("ms      calls");
        if self.mem {
            out.push_str("     allocs      MiB");
        }
        out.push_str("\n");
        let mut total: u64 = 0;
        for k in 0..names.len() {
            total += self.ns[k];
            out.push_str("  ");
            let nm = names[k];
            out.push_str(nm);
            for _i in nm.len()..12 {
                out.push_byte(b' ');
            }
            push_ms(out, self.ns[k]);
            push_right(out, self.calls[k], 11);
            if self.mem {
                push_right(out, self.an[k], 11);
                out.push_str("  ");
                out.push_f64_prec(self.ab[k] as f64 / 1048576.0, 2);
            }
            out.push_str("\n");
        }
        out.push_str("  total       ");
        push_ms(out, total);
        out.push_str("\n");
    }

    pub(package) fn report(self: &Self, out: &mut String) {
        let names: []str = REGION_NAMES;
        self.report_regions(out, "emit-probe", names);
        out.push_str("  instance discovery and specialization (graph, acquire, re-lowering) ");
        push_ms(out, self.ns[P_GRAPH] + self.ns[P_ACQUIRE] + self.ns[P_RELOWER_REFLECT] + self.ns[P_RELOWER_ZST]);
        out.push_str(" ms\n");
        self.report_relower(
            out,
            "reflection",
            C_TPL_REFLECT,
            C_INST_REFLECT,
            C_RELOWER_REFLECT,
            C_SAME_REFLECT,
            C_KEEP_REFLECT,
        );
        self.report_relower(out, "zero-size", C_TPL_ZST, C_INST_ZST, C_RELOWER_ZST, C_SAME_ZST, C_KEEP_ZST);
        out.push_str("  bodies taken ");
        out.push_u64(self.c[C_TAKEN]);
        out.push_str(", lowered ");
        out.push_u64(self.c[C_LOWERED]);
        out.push_str("; rendered ");
        out.push_u64(self.c[C_BODIES]);
        out.push_str(" bodies and ");
        out.push_u64(self.c[C_INSTANCES]);
        out.push_str(" instances, ");
        out.push_f64_prec(self.c[C_OUT_BYTES] as f64 / 1048576.0, 2);
        out.push_str(" MiB");
        if self.ns[P_RENDER] != 0 {
            out.push_str(" at ");
            out.push_f64_prec(self.c[C_OUT_BYTES] as f64 / 1048576.0 / (self.ns[P_RENDER] as f64 / 1e9), 1);
            out.push_str(" MiB/s rendered");
        }
        if !self.mem {
            out.push_str(" (allocation columns need SC_BUILD_MEM=1)");
        }
        out.push_str("\n");
    }

    fn report_relower(
        self: &Self,
        out: &mut String,
        reason: str,
        tpl: usize,
        inst: usize,
        rel: usize,
        same: usize,
        keep: usize,
    ) {
        out.push_str("  re-lowering for ");
        out.push_str(reason);
        out.push_str(": ");
        out.push_u64(self.c[tpl]);
        out.push_str(" templates, ");
        out.push_u64(self.c[inst]);
        out.push_str(" instances, ");
        out.push_u64(self.c[rel]);
        out.push_str(" re-lowerings (");
        out.push_u64(self.c[same]);
        out.push_str(" identical, ");
        out.push_u64(self.c[keep] >> 10);
        out.push_str(" KiB retained)\n");
    }
}

fn push_ms(out: &mut String, ns: u64) {
    let mut s = String::new();
    s.push_f64_prec(ns as f64 / 1000000.0, 2);
    for _i in s.len()..10 {
        out.push_byte(b' ');
    }
    out.push_string(&s);
}

fn push_right(out: &mut String, v: u64, width: usize) {
    let mut s = String::new();
    s.push_u64(v);
    for _i in s.len()..width {
        out.push_byte(b' ');
    }
    out.push_string(&s);
}
