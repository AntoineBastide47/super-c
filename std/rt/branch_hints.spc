// Runtime branch-hint accuracy verifier for `-fbranch-hint-check` (`build_system::manifest::CG_BRANCH_HINTS`):
// every `likely()` / `unlikely()` call increments its `[hit, miss]` pair in `__sc_bhr.counts` via a relaxed
// atomic add, and `main` registers `__sc_bh_dump` with `atexit`. At exit, executed hint sites are sorted by
// descending miss count and emitted as JSONL to `$SC_BRANCH_HINTS` (or `stderr` when unset or `"-"`;
// `"0"` suppresses output). Loaded only in `-fbranch-hint-check` builds (`Package::rt_branch_hints`).
import stdio;
import stdlib;
@platform(macos | ios | linux | android)
import unistd;

// One registered `likely`/`unlikely` site emitted by `Lower::branch_hint_registry`.
@ordered
struct Entry {
    file: *const u8,
    file_len: usize,
    func: *const u8,
    func_len: usize,
    line: usize,
    expect_true: usize,
}

extern "C" {
    fn __sc_bh_table() *const Entry;
    fn __sc_bh_len() usize;
    fn __sc_bh_counts() *const u64;
}

@platform(windows)
extern "C" "windows.h" {
    fn GetCurrentProcessId() u32;
}

fn push_json_str(out: &mut String, s: str) {
    out.push_byte(b'"');
    for i in 0..s.len() {
        let b = s.byte_at(i);
        if b == b'"' {
            out.push_str("\\\"");
        } else if b == b'\\' {
            out.push_str("\\\\");
        } else if b == b'\n' {
            out.push_str("\\n");
        } else if b == b'\r' {
            out.push_str("\\r");
        } else if b == b'\t' {
            out.push_str("\\t");
        } else if b < 0x20 {
            out.format_into("\\u00{:02x}", b);
        } else {
            out.push_byte(b);
        }
    }
    out.push_byte(b'"');
}

struct Row {
    idx: usize,
    hit: u64,
    miss: u64,
}

fn row_before(a: Row, b: Row, tbl: *const Entry) bool {
    if a.miss != b.miss {
        return a.miss > b.miss;
    }
    if a.hit != b.hit {
        return a.hit > b.hit;
    }
    let ea = unsafe &*(tbl + a.idx);
    let eb = unsafe &*(tbl + b.idx);
    let fa = unsafe str::from_raw(ea.file, ea.file_len);
    let fb = unsafe str::from_raw(eb.file, eb.file_len);
    let cf = fa.cmp(&fb);
    if cf != 0 {
        return cf < 0;
    }
    if ea.line != eb.line {
        return ea.line < eb.line;
    }
    let na = unsafe str::from_raw(ea.func, ea.func_len);
    let nb = unsafe str::from_raw(eb.func, eb.func_len);
    return na.cmp(&nb) < 0;
}

fn sort_rows(rs: &mut Vector<Row>, tmp: &mut Vector<Row>, lo: usize, hi: usize, tbl: *const Entry) {
    if hi - lo <= 1 {
        return;
    }
    let mid = lo + (hi - lo) / 2;
    sort_rows(rs, tmp, lo, mid, tbl);
    sort_rows(rs, tmp, mid, hi, tbl);
    let mut a = lo;
    let mut b = mid;
    let mut k = lo;
    while a < mid && b < hi {
        if row_before(rs[a], rs[b], tbl) {
            tmp[k] = rs[a];
            a += 1;
        } else {
            tmp[k] = rs[b];
            b += 1;
        }
        k += 1;
    }
    while a < mid {
        tmp[k] = rs[a];
        a += 1;
        k += 1;
    }
    while b < hi {
        tmp[k] = rs[b];
        b += 1;
        k += 1;
    }
    for i in lo..hi {
        rs[i] = tmp[i];
    }
}

/// Write JSONL branch-hint accuracy report for all executed `likely()`/`unlikely()` sites.
/// Output goes to `$SC_BRANCH_HINTS` (`%p` expanded to PID), or `stderr` when unset or `"-"`;
/// `"0"` suppresses output.
@export("__sc_bh_dump")
pub fn dump() {
    let env = stdlib::getenv("SC_BRANCH_HINTS");
    let mut to_stderr = true;
    let mut path = String::new();
    if env != null {
        let tmpl = unsafe str::from_cstr(env);
        if tmpl == "0" {
            return;
        }
        if tmpl.len() != 0 && tmpl != "-" {
            to_stderr = false;
            let mut i: usize = 0;
            while i < tmpl.len() {
                if tmpl.byte_at(i) == b'%' && i + 1 < tmpl.len() && tmpl.byte_at(i + 1) == b'p' {
                    path.format_into("{}", process_id());
                    i += 2;
                } else {
                    path.push_byte(tmpl.byte_at(i));
                    i += 1;
                }
            }
        }
    }
    let tbl = unsafe __sc_bh_table();
    let n = unsafe __sc_bh_len();
    let cnts = unsafe __sc_bh_counts();
    let mut rows = Vector::<Row>::new();
    for k in 0..n {
        let hit = unsafe *(cnts + k * 2);
        let miss = unsafe *(cnts + k * 2 + 1);
        if hit != 0 || miss != 0 {
            rows.push(Row { idx: k, hit: hit, miss: miss });
        }
    }
    if rows.len() == 0 {
        return;
    }
    let mut tmp = Vector::<Row>::with_capacity(rows.len());
    for i in 0..rows.len() {
        tmp.push(rows[i]);
    }
    if rows.len() > 1 {
        sort_rows(&mut rows, &mut tmp, 0, rows.len(), tbl);
    }
    let mut out = String::with_capacity(rows.len() * 128);
    for i in 0..rows.len() {
        let r = rows[i];
        let e = unsafe &*(tbl + r.idx);
        let file = unsafe str::from_raw(e.file, e.file_len);
        let func = unsafe str::from_raw(e.func, e.func_len);
        let total = r.hit + r.miss;
        let pct_x10 = if total != 0 {
            r.hit * 1000 / total
        } else {
            0u64
        };
        let whole = pct_x10 / 10;
        let frac = pct_x10 % 10;
        let hint = if e.expect_true != 0 {
            "likely"
        } else {
            "unlikely"
        };
        let inv = r.miss > r.hit;
        out.push_str("{\"file\":");
        push_json_str(&mut out, file);
        out.format_into(",\"line\":{},\"function\":", e.line);
        push_json_str(&mut out, func);
        out.format_into(
            ",\"hint\":\"{}\",\"correct\":{},\"miss\":{},\"total\":{},\"accuracy_pct\":{}.{},\"inverted\":{}}\n",
            hint,
            r.hit,
            r.miss,
            total,
            whole,
            frac,
            inv,
        );
    }
    if to_stderr {
        eprint("{}", out.as_str());
        return;
    }
    let f = stdio::fopen(&path, "wb");
    if f == null {
        return;
    }
    let _ = unsafe stdio::fwrite(out.as_str().ptr(), 1, out.len(), f);
    let _ = unsafe stdio::fclose(f);
}

@platform(macos | ios | linux | android)
fn process_id() u32 {
    return unistd::getpid() as u32;
}
@platform(windows)
fn process_id() u32 {
    return unsafe GetCurrentProcessId();
}
@platform(wasm)
fn process_id() u32 {
    return 0;
}
