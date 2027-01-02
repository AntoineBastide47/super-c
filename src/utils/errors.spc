// Diagnostic accumulator for every compiler pass against one source buffer.
// Records accumulate as structured (span, message, note chain) rows plus machine-applicable
// LintFix edits; `finalize` deduplicates errors and renders terminal or JSONL text into parallel
// `rendered_*` vectors without mutating raw records. The LSP and build system read raw records.
import lexer::token as tok;
import utils::diag_codes as dc;
import std::platform::fs as pfs;

/// Per-severity cap on recorded diagnostics; `emit` and `warn` silently drop entries past it.
pub(package) const ERRORS_MAX: usize = 256;

/// Suppress `log` output during `fmt -s` verification checks.
pub(package) static mut SILENT: bool = false;

/// Treat warnings as errors (`-Werror` / `--deny-warnings`).
pub(package) static mut WARN_AS_ERROR: bool = false;

/// Emit diagnostics as JSONL (`--diagnostics-json[=PATH]`).
pub(package) static mut JSON_MODE: bool = false;
static mut JSON_PATH_BUF: [u8; 4096] = [0; 4096];
static mut JSON_PATH_LEN: usize = 0;

/// Enable treating warnings as errors (`-Werror` / `--deny-warnings`).
pub(package) fn enable_warn_as_error() {
    // Safety: configured once on the main CLI thread before worker threads log diagnostics.
    unsafe WARN_AS_ERROR = true;
}

/// Enable JSONL diagnostic output; empty `path` writes to stderr, non-empty truncates then appends.
pub(package) fn enable_json(path: str) {
    // Safety: configured once on the main CLI thread before worker threads log diagnostics.
    unsafe JSON_MODE = true;
    if path.len() != 0 {
        let mut n = path.len();
        if n > 4096 {
            n = 4096;
        }
        for i in 0..n {
            unsafe JSON_PATH_BUF[i] = path[i];
        }
        unsafe JSON_PATH_LEN = n;
        let opts = pfs::OpenOptions {
            read: false,
            write: true,
            append: false,
            truncate: true,
            create: true,
            create_new: false,
            mode: 0o644,
        };
        let _ = pfs::open(path, opts);
    } else {
        unsafe JSON_PATH_LEN = 0;
    }
}

/// Empty note-chain link sentinel indexing `Errors.note_pool`.
pub(package) const NOTE_NONE: u32 = 0xFFFFFFFF;

/// Machine-applicable repair for `lint --fix` and LSP quick fixes.
/// `kind`: 0 deletes `[start, end)`, 1 inserts `_` before `start`, 2 inserts `const ` before `start`,
/// 4 replaces `[start, end)` with `fix_texts[text]`.
pub(package) struct LintFix {
    pub(package) start: u32,
    pub(package) end: u32,
    pub(package) kind: u8,
    pub(package) warn: u32, // index into `warns`; 0xFFFFFFFF = unattached
    pub(package) text: u32, // index into `fix_texts` (kind 4); 0xFFFFFFFF = none
    pub(package) module: u32, // owning ModuleId stamped on drain; 0 inside `Errors`
}

/// Single structured compiler error or warning with diagnostic code, byte span, message, and note-chain bounds.
pub(package) struct Diagnostic {
    pub(package) code: u16,
    pub(package) start: u32,
    pub(package) len: u32,
    pub(package) msg: String,
    pub(package) note_head: u32, // index into `Errors.note_pool`; `NOTE_NONE` = none
    pub(package) note_tail: u32,
}

/// Intrusively linked note or help addendum stored inside `Errors.note_pool`.
pub(package) struct Note {
    pub(package) text: String,
    pub(package) next: u32, // next note in chain; `NOTE_NONE` at tail
    pub(package) help: bool, // true renders `= help:`, false renders `= note:`
    pub(package) has_span: bool, // true attaches a secondary source location block
    pub(package) start: u32,
    pub(package) len: u32,
}

/// Per-module diagnostic sink collecting structured errors/warnings, pooled notes, pre-rendered lines, and lint fixes.
pub(package) struct Errors {
    pub(package) errors: Vector<Diagnostic>,
    pub(package) warns: Vector<Diagnostic>,
    pub(package) note_pool: Vector<Note>,
    pub(package) rendered_errors: Vector<String>,
    pub(package) rendered_warns: Vector<String>,
    pub(package) fixes: Vector<LintFix>,
    pub(package) fix_texts: Vector<String>,
}

const fn diagnostic(code: u16, at: u32, len: u32, msg: String) Diagnostic {
    return Diagnostic { code: code, start: at, len: len, msg: msg, note_head: NOTE_NONE, note_tail: NOTE_NONE };
}

const fn note_rebase(link: u32, nb: u32) u32 {
    return if link == NOTE_NONE {
        NOTE_NONE
    } else {
        link + nb
    };
}

fn append_diags(dst: &mut Vector<Diagnostic>, src: &mut Vector<Diagnostic>, nb: u32) {
    for k in 0..src.len() {
        if dst.len() >= ERRORS_MAX {
            break;
        }
        let d = src.index_mut(k);
        dst.push(
            Diagnostic {
                code: d.code,
                start: d.start,
                len: d.len,
                msg: replace(&mut d.msg, String::new()),
                note_head: note_rebase(d.note_head, nb),
                note_tail: note_rebase(d.note_tail, nb),
            },
        );
    }
}

pub(package) const fn span_str(src: str, start: u32, end: u32) str {
    return src[start as usize..end as usize];
}

extend Errors {
    pub(package) const fn new() Errors {
        return Errors {};
    }

    pub(package) const fn has_errors(self: &Self) bool {
        return self.errors.len() != 0;
    }

    pub(package) const fn has_warnings(self: &Self) bool {
        return self.warns.len() != 0;
    }

    @cold
    pub(package) fn warn(self: &mut Self, code: u16, at: u32, len: u32, msg: String) {
        if self.warns.len() >= ERRORS_MAX {
            return;
        }
        self.warns.push(diagnostic(code, at, len, msg));
    }

    @cold
    pub(package) fn warn_span(self: &mut Self, code: u16, sp: tok::Span, msg: String) {
        self.warn(code, sp.start, sp.end - sp.start, msg);
    }

    /// Drain all records, notes, and fixes from `o` into `self`, rebasing pool and warning indices.
    @cold
    pub(package) fn append(self: &mut Self, o: &mut Errors) {
        let nb = self.note_pool.len() as u32;
        let wb = self.warns.len() as u32;
        let tb = self.fix_texts.len() as u32;
        for k in 0..o.note_pool.len() {
            let n = o.note_pool.index_mut(k);
            self.note_pool.push(
                Note {
                    text: replace(&mut n.text, String::new()),
                    next: note_rebase(n.next, nb),
                    help: n.help,
                    has_span: n.has_span,
                    start: n.start,
                    len: n.len,
                },
            );
        }
        append_diags(&mut self.errors, &mut o.errors, nb);
        append_diags(&mut self.warns, &mut o.warns, nb);
        for k in 0..o.fix_texts.len() {
            self.fix_texts.push(replace(o.fix_texts.index_mut(k), String::new()));
        }
        for k in 0..o.fixes.len() {
            let mut f = o.fixes[k];
            if f.warn != 0xFFFFFFFF {
                f.warn = f.warn + wb;
            }
            if f.text != 0xFFFFFFFF {
                f.text = f.text + tb;
            }
            self.fixes.push(f);
        }
        o.errors.clear();
        o.warns.clear();
        o.note_pool.clear();
        o.fixes.clear();
        o.fix_texts.clear();
    }

    @cold
    pub(package) fn fix(self: &mut Self, start: u32, end: u32, kind: u8) {
        self.fixes.push(LintFix { start: start, end: end, kind: kind, warn: self.last_warn(), text: 0xFFFFFFFF });
    }

    const fn last_warn(self: &Self) u32 {
        return self.warns.len() as u32 - 1;
    }

    @cold
    pub(package) fn fix_replace(self: &mut Self, start: u32, end: u32, text: String) {
        let t = self.fix_texts.len() as u32;
        self.fix_texts.push(text);
        self.fixes.push(LintFix { start: start, end: end, kind: 4, warn: self.last_warn(), text: t });
    }

    @cold
    pub(package) fn emit(self: &mut Self, code: u16, at: u32, len: u32, msg: String) {
        if self.errors.len() >= ERRORS_MAX {
            return;
        }
        self.errors.push(diagnostic(code, at, len, msg));
    }

    @cold
    pub(package) fn emit_span(self: &mut Self, code: u16, sp: tok::Span, msg: String) {
        self.emit(code, sp.start, sp.end - sp.start, msg);
    }

    /// Emit an error whose `msg` splits on the first `\n` into primary message plus attached note.
    @cold
    pub(package) fn emit_span_note(self: &mut Self, code: u16, sp: tok::Span, msg: String) {
        let cut = msg.as_str().find_byte(b'\n');
        if cut < 0 {
            self.emit_span(code, sp, msg);
            return;
        }
        self.emit_span(code, sp, String::from_str(msg.as_str().slice(0, cut as usize)));
        self.note(String::from_str(msg.as_str().slice(cut as usize + 1, msg.len())));
    }

    /// Insert an error in ascending `start` order from index `from`; returns `ERRORS_MAX` at cap.
    @cold
    pub(package) fn emit_ordered(self: &mut Self, code: u16, from: usize, at: u32, len: u32, msg: String) usize {
        if self.errors.len() >= ERRORS_MAX {
            return ERRORS_MAX;
        }
        let n = self.errors.len();
        let mut k = if from < n {
            from
        } else {
            n
        };
        while k < n && self.errors[k].start <= at {
            k = k + 1;
        }
        self.errors.insert(k, diagnostic(code, at, len, msg));
        return k;
    }

    @cold
    pub(package) fn note_at(self: &mut Self, index: usize, msg: String) {
        if index >= self.errors.len() {
            return;
        }
        let id = self.note_pool.len() as u32;
        self.note_pool.push(Note { text: msg, next: NOTE_NONE, help: false });
        if self.errors[index].note_head == NOTE_NONE {
            self.errors[index].note_head = id;
        } else {
            let t = self.errors[index].note_tail;
            self.note_pool[t as usize].next = id;
        }
        self.errors[index].note_tail = id;
    }

    @cold
    pub(package) fn note_span_at(self: &mut Self, index: usize, sp: tok::Span, msg: String) {
        if index >= self.errors.len() {
            return;
        }
        let id = self.note_pool.len() as u32;
        let len = if sp.end > sp.start {
            sp.end - sp.start
        } else {
            1
        };
        self.note_pool.push(Note { text: msg, next: NOTE_NONE, help: false, has_span: true, start: sp.start, len: len });
        if self.errors[index].note_head == NOTE_NONE {
            self.errors[index].note_head = id;
        } else {
            let t = self.errors[index].note_tail;
            self.note_pool[t as usize].next = id;
        }
        self.errors[index].note_tail = id;
    }

    @cold
    pub(package) fn warn_help(self: &mut Self, msg: String) {
        let n = self.warns.len();
        if n == 0 {
            return;
        }
        let id = self.note_pool.len() as u32;
        self.note_pool.push(Note { text: msg, next: NOTE_NONE, help: true });
        if self.warns[n - 1].note_head == NOTE_NONE {
            self.warns[n - 1].note_head = id;
        } else {
            let t = self.warns[n - 1].note_tail;
            self.note_pool[t as usize].next = id;
        }
        self.warns[n - 1].note_tail = id;
    }

    @cold
    pub(package) fn note(self: &mut Self, msg: String) {
        let n = self.errors.len();
        if n == 0 {
            return;
        }
        self.note_at(n - 1, msg);
    }

    @cold
    const fn same_diag(self: &Self, a: &Diagnostic, b: &Diagnostic) bool {
        if a.start != b.start || a.len != b.len || !a.msg.equals(&b.msg) {
            return false;
        }
        let mut x = a.note_head;
        let mut y = b.note_head;
        while x != NOTE_NONE && y != NOTE_NONE {
            let nx = self.note_pool.at(x as usize);
            let ny = self.note_pool.at(y as usize);
            if nx.has_span != ny.has_span || nx.start != ny.start || nx.len != ny.len || !nx.text.equals(&ny.text) {
                return false;
            }
            x = nx.next;
            y = ny.next;
        }
        return x == NOTE_NONE && y == NOTE_NONE;
    }

    /// Deduplicate errors and populate `rendered_errors` and `rendered_warns` for `log`.
    @cold
    pub(package) fn finalize(self: &mut Self, source: str, file: str) {
        if self.errors.len() == 0 && self.warns.len() == 0 {
            return;
        }
        let mut uniq = Vector::<Diagnostic>::new();
        for k in 0..self.errors.len() {
            let mut seen = false;
            for j in 0..uniq.len() {
                if self.same_diag(uniq.at(j), self.errors.at(k)) {
                    seen = true;
                }
            }
            if !seen {
                let d = self.errors.index_mut(k);
                uniq.push(
                    Diagnostic {
                        code: d.code,
                        start: d.start,
                        len: d.len,
                        msg: replace(&mut d.msg, String::new()),
                        note_head: d.note_head,
                        note_tail: d.note_tail,
                    },
                );
            }
        }
        self.errors = uniq;
        let line_starts = line_starts_of(source);
        let json_on = unsafe JSON_MODE;
        let mut re = Vector::<String>::new();
        for k in 0..self.errors.len() {
            re.push(
                if json_on {
                    render_json(self.errors.at(k), source, &line_starts, file, &self.note_pool, "error")
                } else {
                    render(self.errors.at(k), source, &line_starts, file, &self.note_pool, "error")
                },
            );
        }
        self.rendered_errors = re;
        let mut rw = Vector::<String>::new();
        let warn_kind = if unsafe WARN_AS_ERROR {
            "error"
        } else {
            "warning"
        };
        for k in 0..self.warns.len() {
            rw.push(
                if json_on {
                    render_json(self.warns.at(k), source, &line_starts, file, &self.note_pool, warn_kind)
                } else {
                    render(self.warns.at(k), source, &line_starts, file, &self.note_pool, warn_kind)
                },
            );
        }
        self.rendered_warns = rw;
    }

    @cold
    pub(package) fn log(self: &Self) {
        if unsafe SILENT {
            return;
        }
        if unsafe JSON_MODE && unsafe JSON_PATH_LEN != 0 {
            let mut buf = String::new();
            if self.rendered_warns.len() == self.warns.len() && self.rendered_errors.len() == self.errors.len() {
                for i in 0..self.rendered_warns.len() {
                    buf.push_string(&self.rendered_warns[i]);
                    buf.push_byte(10);
                }
                for i in 0..self.rendered_errors.len() {
                    buf.push_string(&self.rendered_errors[i]);
                    buf.push_byte(10);
                }
            }
            if buf.len() != 0 {
                // Safety: `JSON_PATH_BUF[0..JSON_PATH_LEN]` holds valid UTF-8 copied from `enable_json`.
                let p = unsafe str::from_raw(&JSON_PATH_BUF[0], JSON_PATH_LEN);
                let opts = pfs::OpenOptions {
                    read: false,
                    write: true,
                    append: true,
                    truncate: false,
                    create: true,
                    create_new: false,
                    mode: 0o644,
                };
                if let Ok(mut f) = pfs::open(p, opts) {
                    // Safety: `buf` is live for the duration of `write_all`.
                    let _ = f.write_all(unsafe Slice::<u8> { ptr: buf.as_str().ptr(), len: buf.len() });
                }
            }
            return;
        }
        if self.rendered_warns.len() == self.warns.len() && self.rendered_errors.len() == self.errors.len() {
            for i in 0..self.rendered_warns.len() {
                self.rendered_warns[i].eprintln();
            }
            for i in 0..self.rendered_errors.len() {
                self.rendered_errors[i].eprintln();
            }
        } else {
            for i in 0..self.warns.len() {
                self.warns[i].msg.eprintln();
            }
            for i in 0..self.errors.len() {
                self.errors[i].msg.eprintln();
            }
        }
    }
}

@cold
pub(package) fn line_starts_of(source: str) Vector<u32> {
    let len = source.len();
    let mut line_starts = Vector::<u32>::new();
    line_starts.reserve(len / 16);
    line_starts.push(0);
    let mut i: usize = 0;
    while i < len {
        let b = source[i];
        if b == b'\n' {
            i = i + 1;
            line_starts.push(i as u32);
        } else if b == b'\r' {
            i = i + 1;
            if i < len && source[i] == b'\n' {
                i = i + 1;
            }
            line_starts.push(i as u32);
        } else {
            i = i + 1;
        }
    }
    return line_starts;
}

const fn line_index(line_starts: &Vector<u32>, off: u32) usize {
    let mut lo: usize = 0;
    let mut hi = line_starts.len();
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if line_starts[mid] <= off {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    if lo == 0 {
        return 0;
    }
    return lo - 1;
}

pub(package) const fn line_in(line_starts: &Vector<u32>, off: u32) u32 {
    return line_index(line_starts, off) as u32 + 1;
}

@cold
pub(package) fn line_of(source: str, off: u32) u32 {
    let ls = line_starts_of(source);
    return line_index(&ls, off) as u32 + 1;
}

@cold
fn push_loc_block(out: &mut String, source: str, line_starts: &Vector<u32>, mut off: u32, span: u32, file: str) {
    let src_len = source.len();
    if off as usize > src_len {
        off = src_len as u32;
    }
    let li = line_index(line_starts, off);
    let lstart = line_starts[li];
    let mut lend = lstart as usize;
    while lend < src_len && source[lend] != 10 && source[lend] != 13 {
        lend = lend + 1;
    }
    let line_no = li + 1;
    let real_col = (off - lstart) as usize;
    let max_w: usize = 120;
    let mut disp_start = lstart as usize;
    let mut disp_end = lend;
    if lend - lstart as usize > max_w {
        if off as usize > lstart as usize + max_w / 2 {
            disp_start = off as usize - max_w / 2;
        }
        if disp_start + max_w < lend {
            disp_end = disp_start + max_w;
        } else {
            disp_end = lend;
        }
    }
    let caret_col = off as usize - disp_start;
    let mut carets: usize = 1;
    if span >= 1 {
        carets = span as usize;
    }
    if off as usize + carets > disp_end {
        if disp_end > off as usize {
            carets = disp_end - off as usize;
        } else {
            carets = 1;
        }
    }
    out.push_str("--> ");
    if file.len() != 0 {
        out.push_str(file);
        out.push_byte(58);
    }
    out.push_u64(line_no as u64);
    out.push_byte(58);
    out.push_u64((real_col + 1) as u64);
    let mut nd: usize = 1;
    let mut t = line_no;
    while t >= 10 {
        t = t / 10;
        nd = nd + 1;
    }
    out.push_byte(10);
    for _ in 0..nd {
        out.push_byte(32);
    }
    out.push_str(" |\n");
    out.push_u64(line_no as u64);
    out.push_str(" | ");
    out.push_str(source[disp_start..disp_end]);
    out.push_byte(10);
    for _ in 0..nd {
        out.push_byte(32);
    }
    out.push_str(" | ");
    for _ in 0..caret_col {
        out.push_byte(32);
    }
    for _ in 0..carets {
        out.push_byte(94);
    }
}

@cold
fn render(d: &Diagnostic, source: str, line_starts: &Vector<u32>, file: str, pool: &Vector<Note>, kind: str) String {
    let mut out = String::new();
    out.push_str(kind);
    out.push_str(": ");
    out.push_string(&d.msg);
    out.push_byte(10);
    push_loc_block(&mut out, source, line_starts, d.start, d.len, file);
    let mut n = d.note_head;
    while n != NOTE_NONE {
        let nd = pool.at(n as usize);
        out.push_str(
            if nd.help {
                "\n  = help: "
            } else {
                "\n  = note: "
            },
        );
        out.push_string(&nd.text);
        if nd.has_span {
            out.push_byte(10);
            push_loc_block(&mut out, source, line_starts, nd.start, nd.len, file);
        }
        n = nd.next;
    }
    return out;
}

@cold
pub(package) fn push_json_str(out: &mut String, s: str) {
    out.push_byte(b'"');
    for i in 0..s.len() {
        let b = s[i];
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
            out.push_str("\\u00");
            const HEX: str<'static> = "0123456789abcdef";
            out.push_byte(HEX[(b >> 4) as usize]);
            out.push_byte(HEX[(b & 0xF) as usize]);
        } else {
            out.push_byte(b);
        }
    }
    out.push_byte(b'"');
}

@cold
fn render_json(d: &Diagnostic, source: str, line_starts: &Vector<u32>, file: str, pool: &Vector<Note>, kind: str) String {
    let src_len = source.len() as u32;
    let start_off = if d.start > src_len {
        src_len
    } else {
        d.start
    };
    let end_off = if start_off + d.len > src_len {
        src_len
    } else {
        start_off + d.len
    };
    let sl = line_index(line_starts, start_off);
    let el = line_index(line_starts, end_off);
    let sline = sl + 1;
    let scol = (start_off - line_starts[sl]) as usize + 1;
    let eline = el + 1;
    let ecol = (end_off - line_starts[el]) as usize + 1;
    let mut out = String::new();
    out.push_str("{\"schema_version\":1,\"severity\":");
    push_json_str(&mut out, kind);
    out.push_str(",\"code\":");
    out.push_u64(d.code);
    out.push_str(",\"code_name\":");
    push_json_str(&mut out, dc::name(d.code));
    out.push_str(",\"file\":");
    push_json_str(&mut out, file);
    out.push_str(",\"line\":");
    out.push_u64(sline as u64);
    out.push_str(",\"col\":");
    out.push_u64(scol as u64);
    out.push_str(",\"end_line\":");
    out.push_u64(eline as u64);
    out.push_str(",\"end_col\":");
    out.push_u64(ecol as u64);
    out.push_str(",\"message\":");
    push_json_str(&mut out, &d.msg);
    out.push_str(",\"notes\":[");
    let mut n = d.note_head;
    let mut first = true;
    while n != NOTE_NONE {
        let nd = pool.at(n as usize);
        if !first {
            out.push_byte(b',');
        }
        first = false;
        out.push_str("{\"kind\":");
        push_json_str(
            &mut out,
            if nd.help {
                "help"
            } else {
                "note"
            },
        );
        out.push_str(",\"text\":");
        push_json_str(&mut out, &nd.text);
        if nd.has_span {
            let nstart = if nd.start > src_len {
                src_len
            } else {
                nd.start
            };
            let nend = if nstart + nd.len > src_len {
                src_len
            } else {
                nstart + nd.len
            };
            let nsl = line_index(line_starts, nstart);
            let nel = line_index(line_starts, nend);
            out.push_str(",\"line\":");
            out.push_u64((nsl + 1) as u64);
            out.push_str(",\"col\":");
            out.push_u64((nstart - line_starts[nsl]) as u64 + 1);
            out.push_str(",\"end_line\":");
            out.push_u64((nel + 1) as u64);
            out.push_str(",\"end_col\":");
            out.push_u64((nend - line_starts[nel]) as u64 + 1);
        }
        out.push_byte(b'}');
        n = nd.next;
    }
    out.push_str("]}");
    return out;
}

@cold
pub(package) fn render_site(source: str, file: str, off: u32, span: u32) String {
    let line_starts = line_starts_of(source);
    let mut out = String::new();
    push_loc_block(&mut out, source, &line_starts, off, span, file);
    return out;
}
