// Machine-readable JSONL optimization reporter (`--opt-report[=PATH]`).
// Collects pass decisions thread-safely and sorts/deduplicates on write so `--jobs=1` and
// `--jobs=N` produce identical output. Read-only with respect to IR, LIR, and emitted bytes.
import std::platform::fs as fs;
import std::parallel::sync as psync;
import utils::errors as diag;

pub(package) const PASS_VECTORIZE: u8 = 0;
pub(package) const PASS_INLINE: u8 = 1;
pub(package) const PASS_BOUNDS_CHECK: u8 = 2;

pub(package) const ST_APPLIED: u8 = 0;
pub(package) const ST_MISSED: u8 = 1;
pub(package) const ST_ELIMINATED: u8 = 2;
pub(package) const ST_COALESCED: u8 = 3;
pub(package) const ST_VERSIONED: u8 = 4;
pub(package) const ST_KEPT: u8 = 5;

/// Single optimization remark (inline, vectorize, unroll, BCE, etc.) emitted into `--opt-report`.
pub(package) struct Entry {
    pub(package) pass: u8,
    pub(package) status: u8,
    pub(package) line: u32,
    pub(package) col: u32,
    pub(package) lanes: u32,
    pub(package) copies: u32,
    pub(package) file: String,
    pub(package) function: String,
    pub(package) callee: String,
    pub(package) kind: String,
    pub(package) reason: String,
}

/// Thread-safe optimization-remark collector guarded by `entries` mutex; no-op when `on` is false.
pub(package) struct Report {
    pub(package) on: bool,
    entries: psync::Mutex<Vector<Entry>>,
}

const fn pass_name(p: u8) str<'static> {
    if p == PASS_VECTORIZE {
        return "vectorize";
    }
    if p == PASS_INLINE {
        return "inline";
    }
    return "bounds_check";
}

const fn status_name(s: u8) str<'static> {
    if s == ST_APPLIED {
        return "applied";
    }
    if s == ST_MISSED {
        return "missed";
    }
    if s == ST_ELIMINATED {
        return "eliminated";
    }
    if s == ST_COALESCED {
        return "coalesced";
    }
    if s == ST_VERSIONED {
        return "versioned";
    }
    return "kept";
}

/// Map a Core IR `bce::BR_*` retained-check reason code to its JSONL string.
pub(package) const fn bce_reason(r: u8) str<'static> {
    if r == 0 {
        return "unknown_index";
    }
    if r == 1 {
        return "unknown_length";
    }
    if r == 2 {
        return "overflow_unknown";
    }
    if r == 3 {
        return "join_lost_fact";
    }
    if r == 4 {
        return "resource_limit";
    }
    if r == 5 {
        return "widened_loop_index";
    }
    return "unknown";
}

/// Return 1-based `(line, col)` for byte offset `off` from sorted line-start offsets (`Package.lines`).
pub(package) const fn span_line_col(lines: &Vector<u32>, off: u32) (u32, u32) {
    let n = lines.len();
    if n == 0 {
        return (0u32, 0u32);
    }
    let mut lo: usize = 0;
    let mut hi: usize = n;
    while lo + 1 < hi {
        let mid = lo + (hi - lo) / 2;
        if lines[mid] <= off {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    let start = lines[lo];
    let col = if off >= start {
        off - start + 1
    } else {
        1u32
    };
    return (lo as u32 + 1, col);
}

const fn cmp_u32(a: u32, b: u32) i32 {
    if a < b {
        return -1;
    }
    if a > b {
        return 1;
    }
    return 0;
}

const fn cmp_str(a: str, b: str) i32 {
    let na = a.len();
    let nb = b.len();
    let n = if na < nb {
        na
    } else {
        nb
    };
    for i in 0..n {
        if a[i] != b[i] {
            return if a[i] < b[i] {
                -1
            } else {
                1
            };
        }
    }
    if na < nb {
        return -1;
    }
    if na > nb {
        return 1;
    }
    return 0;
}

const fn entry_cmp(a: &Entry, b: &Entry) i32 {
    let mut c = cmp_str(&a.file, &b.file);
    if c != 0 {
        return c;
    }
    c = cmp_u32(a.line, b.line);
    if c != 0 {
        return c;
    }
    c = cmp_u32(a.col, b.col);
    if c != 0 {
        return c;
    }
    c = cmp_u32(a.pass, b.pass);
    if c != 0 {
        return c;
    }
    c = cmp_u32(a.status, b.status);
    if c != 0 {
        return c;
    }
    c = cmp_str(&a.function, &b.function);
    if c != 0 {
        return c;
    }
    c = cmp_str(&a.callee, &b.callee);
    if c != 0 {
        return c;
    }
    c = cmp_str(&a.kind, &b.kind);
    if c != 0 {
        return c;
    }
    c = cmp_u32(a.lanes, b.lanes);
    if c != 0 {
        return c;
    }
    c = cmp_u32(a.copies, b.copies);
    if c != 0 {
        return c;
    }
    return cmp_str(&a.reason, &b.reason);
}

/// Write `out` to `path`, or stderr when `path` is `"-"` or empty. Returns false on I/O error.
pub(package) fn write_report_file(path: str, out: &String, label: str) bool {
    if path == "-" || path.len() == 0 {
        eprint("{}", out.as_str());
        return true;
    }
    // Safety: `out` stays live for the duration of `write_all`.
    let bytes = unsafe Slice::<u8> { ptr: out.as_str().ptr(), len: out.len() };
    let ok = switch fs::open(path, fs::OpenOptions { write: true, create: true, truncate: true, mode: 0o644 }) {
        Ok(mut f) => f.write_all(bytes).is_ok() && f.close().is_ok(),
        Err(_) => false,
    };
    if !ok {
        eprintln("error: cannot write {} '{}'", label, path);
        return false;
    }
    return true;
}

fn sort_order(es: &Vector<Entry>, ord: &mut Vector<usize>, tmp: &mut Vector<usize>, lo: usize, hi: usize) {
    let n = hi - lo;
    if n <= 16 {
        for i in lo + 1..hi {
            let v = ord[i];
            let mut j = i;
            while j > lo && entry_cmp(es.at(v), es.at(ord[j - 1])) < 0 {
                ord[j] = ord[j - 1];
                j -= 1;
            }
            ord[j] = v;
        }
        return;
    }
    let mid = lo + n / 2;
    sort_order(es, ord, tmp, lo, mid);
    sort_order(es, ord, tmp, mid, hi);
    let mut a = lo;
    let mut b = mid;
    let mut k = lo;
    while a < mid && b < hi {
        if entry_cmp(es.at(ord[a]), es.at(ord[b])) <= 0 {
            tmp[k] = ord[a];
            a += 1;
        } else {
            tmp[k] = ord[b];
            b += 1;
        }
        k += 1;
    }
    while a < mid {
        tmp[k] = ord[a];
        a += 1;
        k += 1;
    }
    while b < hi {
        tmp[k] = ord[b];
        b += 1;
        k += 1;
    }
    for i in lo..hi {
        ord[i] = tmp[i];
    }
}

extend Report {
    pub(package) fn off() Report {
        return Report { on: false, entries: psync::Mutex::<Vector<Entry>>::new(Vector::<Entry>::new()) };
    }

    pub(package) fn on() Report {
        return Report { on: true, entries: psync::Mutex::<Vector<Entry>>::new(Vector::<Entry>::new()) };
    }

    pub(package) fn push_batch(self: &Self, batch: &mut Vector<Entry>) {
        if !self.on || batch.len() == 0 {
            batch.truncate(0);
            return;
        }
        let mut g = self.entries.lock();
        let v = g.get_mut();
        v.reserve(batch.len());
        while batch.len() != 0 {
            if let Some(e) = batch.pop() {
                v.push(e);
            }
        }
    }

    /// Sort, deduplicate, and write all recorded entries as JSONL to `path` (`"-"` writes to stderr).
    pub(package) fn write(self: &Self, path: str) bool {
        if !self.on {
            return true;
        }
        let g = self.entries.lock();
        let es = g.get();
        let n = es.len();
        let mut ord = Vector::<usize>::with_capacity(n);
        let mut tmp = Vector::<usize>::with_capacity(n);
        for i in 0..n {
            ord.push(i);
            tmp.push(0);
        }
        if n > 1 {
            sort_order(es, &mut ord, &mut tmp, 0, n);
        }
        let mut out = String::with_capacity(n * 128);
        for i in 0..n {
            let e = es.at(ord[i]);
            if i != 0 && entry_cmp(es.at(ord[i - 1]), e) == 0 {
                continue;
            }
            out.push_str("{\"pass\":");
            diag::push_json_str(&mut out, pass_name(e.pass));
            out.push_str(",\"status\":");
            diag::push_json_str(&mut out, status_name(e.status));
            out.push_str(",\"function\":");
            diag::push_json_str(&mut out, &e.function);
            if e.callee.len() != 0 {
                out.push_str(",\"callee\":");
                diag::push_json_str(&mut out, &e.callee);
            }
            out.push_str(",\"file\":");
            diag::push_json_str(&mut out, &e.file);
            out.format_into(",\"line\":{},\"col\":{}", e.line, e.col);
            if e.kind.len() != 0 {
                out.push_str(",\"kind\":");
                diag::push_json_str(&mut out, &e.kind);
            }
            if e.lanes != 0 {
                out.format_into(",\"lanes\":{}", e.lanes);
            }
            if e.copies != 0 {
                out.format_into(",\"copies\":{}", e.copies);
            }
            if e.reason.len() != 0 {
                out.push_str(",\"reason\":");
                diag::push_json_str(&mut out, &e.reason);
            }
            out.push_str("}\n");
        }
        return write_report_file(path, &out, "optimization report");
    }
}
