// Diagnostics for every pass: structured records accumulate as (span, message, note chain) rows,
// one vector per severity, against one source buffer; `finalize` dedups the records, then renders
// each one into a caret-annotated terminal block held in a parallel `rendered_*` store (it never
// rewrites a stored record), and `log` prints warnings then errors. The LSP and the build system read the records
// directly; nothing parses rendered text back into data.
// LintFix rows are the structured suggestion store: machine-applicable repairs for `lint --fix`, each
// attached to the warning it repairs (kind 4 carries generated text via `fix_texts`).
import lexer::token as tok;
import utils::diag_codes as dc;
import std::platform::fs as pfs;

/// Per-category cap on recorded diagnostics; emit/warn silently drop rows past it.
pub(package) const ERRORS_MAX: usize = 256;

/// `fmt -s` confirms its removals with a check of the edited program: `log` prints nothing meanwhile.
pub(package) static mut SILENT: bool = false;

/// Structured JSONL diagnostic mode (`--diagnostics-json[=PATH]`).
pub(package) static mut JSON_MODE: bool = false;
static mut JSON_PATH_BUF: [u8; 4096] = [0; 4096];
static mut JSON_PATH_LEN: usize = 0;

/// Enable JSONL diagnostic output. Empty `path` writes to stderr; non-empty truncates and appends to `path`.
pub(package) fn enable_json(path: str) {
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

/// Empty note-chain link (note indexes are dense u32s into Errors.note_pool).
pub(package) const NOTE_NONE: u32 = 0xFFFFFFFF;

/// A machine-applicable fix for a lint diagnostic: kind 0 deletes [start, end); kind 1 inserts '_'
/// before `start` (unused-binding rename); kind 2 inserts 'const ' before `start` (const-fn
/// suggestion); kind 4 replaces [start, end) with `fix_texts[text]` (an edit no delete/insert pair
/// expresses, e.g. unwrapping `(*e)` to `e`). Collected alongside `warn` and applied by `lint --fix`;
/// `warn` indexes the warning it repairs (the LSP turns those into quick fixes).
pub(package) struct LintFix {
    pub(package) start: u32,
    pub(package) end: u32,
    pub(package) kind: u8,
    pub(package) warn: u32, // index into `warns`; 0xFFFFFFFF = unattached
    pub(package) text: u32, // index into `fix_texts` (kind 4); 0xFFFFFFFF = none
    pub(package) module: u32, // owning ModuleId, stamped when fixes drain into the driver's shared vector (0 inside Errors)
}

/// One structured diagnostic. The span is bytes into the owning source buffer; `code` is its stable
/// `utils::diag_codes` code.
pub(package) struct Diagnostic {
    pub(package) code: u16,
    pub(package) start: u32,
    pub(package) len: u32,
    pub(package) msg: String,
    pub(package) note_head: u32, // first attached note in Errors.note_pool; NOTE_NONE = none
    pub(package) note_tail: u32,
}

/// One note line, chained per diagnostic through the shared pool (no vector per diagnostic).
pub(package) struct Note {
    pub(package) text: String,
    pub(package) next: u32, // next note of the same diagnostic; NOTE_NONE at the end
    pub(package) help: bool, // a fix to apply (`= help:`), not a fact about the diagnostic (`= note:`)
}

/// Diagnostic accumulator for one source buffer. Records stay raw for the whole pipeline; `finalize`
/// fills the parallel `rendered_*` vectors the terminal `log` prints.
pub(package) struct Errors {
    pub(package) errors: Vector<Diagnostic>,
    pub(package) warns: Vector<Diagnostic>, // non-fatal lint diagnostics (rendered like errors, never fail the build)
    pub(package) note_pool: Vector<Note>, // shared note storage; per-diagnostic chains via note_head/next
    pub(package) rendered_errors: Vector<String>, // finalize's terminal blocks, parallel to the (deduped) records
    pub(package) rendered_warns: Vector<String>,
    pub(package) fixes: Vector<LintFix>,
    pub(package) fix_texts: Vector<String>, // generated replacement payloads for kind-4 fixes
}

// A diagnostic of `code` at [at, at+len) with no notes.
const fn diagnostic(code: u16, at: u32, len: u32, msg: String) Diagnostic {
    return Diagnostic { code: code, start: at, len: len, msg: msg, note_head: NOTE_NONE, note_tail: NOTE_NONE };
}

// A note link of an appended container, shifted by the `nb` notes already in the pool.
const fn note_rebase(link: u32, nb: u32) u32 {
    return if link == NOTE_NONE {
        NOTE_NONE
    } else {
        link + nb
    };
}

// Move the records of `src` to the end of `dst` up to ERRORS_MAX, with note links shifted by `nb`.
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

/// A borrowed `str` view of the source bytes in the span [start, end), for diagnostic arguments.
pub(package) const fn span_str(src: str, start: u32, end: u32) str {
    return src[start as usize..end as usize];
}

extend Errors {
    /// An empty accumulator with no heap storage.
    pub(package) const fn new() Errors {
        return Errors {};
    }

    /// True once any error is recorded.
    pub(package) const fn has_errors(self: &Self) bool {
        return self.errors.len() != 0;
    }

    /// True once any warning is recorded.
    pub(package) const fn has_warnings(self: &Self) bool {
        return self.warns.len() != 0;
    }

    /// Record a non-fatal warning of `code` at [at, at+len). Takes ownership of `msg`; drops it past
    /// ERRORS_MAX.
    @cold
    pub(package) fn warn(self: &mut Self, code: u16, at: u32, len: u32, msg: String) {
        if self.warns.len() >= ERRORS_MAX {
            return;
        }
        self.warns.push(diagnostic(code, at, len, msg));
    }

    /// `warn` over the source span `sp`.
    @cold
    pub(package) fn warn_span(self: &mut Self, code: u16, sp: tok::Span, msg: String) {
        self.warn(code, sp.start, sp.end - sp.start, msg);
    }

    /// Move every record of `o` (an item's diagnostics) to the end of this container, in `o`'s
    /// order: note chains, fixes and their payloads keep their links through rebased indexes.
    /// `o` is left empty. What a module's
    /// per-item outputs concatenate through, in item order, before `finalize`.
    @cold
    pub(package) fn append(self: &mut Self, o: &mut Errors) {
        let nb = self.note_pool.len() as u32;
        let wb = self.warns.len() as u32;
        let tb = self.fix_texts.len() as u32;
        for k in 0..o.note_pool.len() {
            let n = o.note_pool.index_mut(k);
            self.note_pool.push(
                Note { text: replace(&mut n.text, String::new()), next: note_rebase(n.next, nb), help: n.help },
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

    /// Attach a machine-applicable fix to the warning being emitted (fix() always follows its warn();
    /// past the ERRORS_MAX cap the index degrades to the last kept warning).
    @cold
    pub(package) fn fix(self: &mut Self, start: u32, end: u32, kind: u8) {
        self.fixes.push(LintFix { start: start, end: end, kind: kind, warn: self.last_warn(), text: 0xFFFFFFFF });
    }

    // The index of the last warning. Callers emit a warning first.
    const fn last_warn(self: &Self) u32 {
        return self.warns.len() as u32 - 1;
    }

    /// Attach a replace fix to the WARNING just emitted (kind 4): `lint --fix` deletes [start, end) and
    /// inserts `text` in its place. A single fix expresses an edit that no delete/insert pair can (e.g.
    /// unwrapping `(*e)` to `e`, where the kept text sits between the two deletions). Takes ownership of
    /// `text` (fix() always follows its warn(); past the cap the index degrades to the last kept warning).
    @cold
    pub(package) fn fix_replace(self: &mut Self, start: u32, end: u32, text: String) {
        let t = self.fix_texts.len() as u32;
        self.fix_texts.push(text);
        self.fixes.push(LintFix { start: start, end: end, kind: 4, warn: self.last_warn(), text: t });
    }

    /// Record an error of `code` (an already-formatted message, built with `format(...)`) at the source
    /// span [at, at+len). Takes ownership of `msg` (freed here if the message cap is hit).
    @cold
    pub(package) fn emit(self: &mut Self, code: u16, at: u32, len: u32, msg: String) {
        if self.errors.len() >= ERRORS_MAX {
            return;
        }
        self.errors.push(diagnostic(code, at, len, msg));
    }

    /// `emit` over the source span `sp`.
    @cold
    pub(package) fn emit_span(self: &mut Self, code: u16, sp: tok::Span, msg: String) {
        self.emit(code, sp.start, sp.end - sp.start, msg);
    }

    /// `emit_span` of the first line of `msg`; the text after its line feed, if any, is a note.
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

    /// Record a diagnostic produced OUT of source order: a region/lifetime error the solver
    /// only discovers after the whole function body has been walked. `from` is the index the enclosing
    /// function's diagnostics start at; the record is inserted at the first position in [from, len)
    /// whose span starts after `at`, so it lands where a reader expects it instead of after every other
    /// diagnostic in the function. Diagnostics already recorded keep their relative order. Returns the index it landed at, for `note_at`.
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

    // Append `msg` to error `index`'s note chain (shared pool; insertion order preserved).
    @cold
    fn attach_note(self: &mut Self, index: usize, msg: String) {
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

    /// Attach a help line (`= help:`, how to fix it) to the most recent warning. Takes ownership of
    /// `msg`; its later lines print as they are.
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

    /// Attach a note line to the most recent diagnostic. Takes ownership of `msg`.
    @cold
    pub(package) fn note(self: &mut Self, msg: String) {
        let n = self.errors.len();
        if n == 0 {
            return;
        }
        self.attach_note(n - 1, msg);
    }

    /// Attach a note to a SPECIFIC diagnostic (the index `emit_ordered` returned); `note` always
    /// targets the last one, which is wrong once a diagnostic has been inserted out of order.
    @cold
    pub(package) fn note_at(self: &mut Self, index: usize, msg: String) {
        self.attach_note(index, msg);
    }

    // Structural equality for dedup: span, message bytes, and the note chains. Severity is
    // implied (dedup runs within one record vector).
    @cold
    const fn same_diag(self: &Self, a: &Diagnostic, b: &Diagnostic) bool {
        if a.start != b.start || a.len != b.len || !a.msg.equals(&b.msg) {
            return false;
        }
        let mut x = a.note_head;
        let mut y = b.note_head;
        while x != NOTE_NONE && y != NOTE_NONE {
            if !self.note_pool[x as usize].text.equals(&self.note_pool[y as usize].text) {
                return false;
            }
            x = self.note_pool[x as usize].next;
            y = self.note_pool[y as usize].next;
        }
        return x == NOTE_NONE && y == NOTE_NONE;
    }

    /// Dedup identical records (order-preserving; the same error can be emitted from more than one
    /// pass), then render every survivor into a caret-annotated terminal block against `source`/`file`.
    /// The records themselves are never rewritten. Call once, before `log`.
    @cold
    pub(package) fn finalize(self: &mut Self, source: str, file: str) {
        if self.errors.len() == 0 && self.warns.len() == 0 {
            return;
        }
        // Cold path: move survivors into a fresh vector, drop the rest (note chains stay valid: the
        // pool is append-only and chains are copied by index).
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
        for k in 0..self.warns.len() {
            rw.push(
                if json_on {
                    render_json(self.warns.at(k), source, &line_starts, file, &self.note_pool, "warning")
                } else {
                    render(self.warns.at(k), source, &line_starts, file, &self.note_pool, "warning")
                },
            );
        }
        self.rendered_warns = rw;
    }

    /// Print the finalized blocks to stderr, warnings before errors. Falls back to the raw messages
    /// when `finalize` has not run.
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
                let p = unsafe str::from_raw(&unsafe JSON_PATH_BUF[0], JSON_PATH_LEN);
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

// The start offset of every line of `source`: after `\n`, `\r\n`, or a lone `\r`.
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

/// The 1-based line of byte `off`, given the line ends `line_starts_of` returned for its source.
pub(package) const fn line_in(line_starts: &Vector<u32>, off: u32) u32 {
    return line_index(line_starts, off) as u32 + 1;
}

/// The 1-based line of byte `off` of `source`, with the line ends of `line_starts_of`.
@cold
pub(package) fn line_of(source: str, off: u32) u32 {
    let ls = line_starts_of(source);
    return line_index(&ls, off) as u32 + 1;
}

// The `--> file:line:col` location, the offending source line (windowed to 120 cols), and the
// caret run under the span: the block every rendered diagnostic shares.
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
    // The gutter width is the line number's digit count: the numbered source line reads "<line_no> | ",
    // so the blank and caret lines must pad that many spaces before " | " or the caret run lands one
    // column left of its span for every digit in the line number.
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

// Render one record into a pretty source-annotated block: the message, the location block, and the
// note chain ("\n  = note: <text>" per note, "= help:" for a help line, continuation lines unprefixed).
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
        out.push_str(
            if pool[n as usize].help {
                "\n  = help: "
            } else {
                "\n  = note: "
            },
        );
        out.push_string(&pool[n as usize].text);
        n = pool[n as usize].next;
    }
    return out;
}

@cold
fn push_json_str(out: &mut String, s: str) {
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
        if !first {
            out.push_byte(b',');
        }
        first = false;
        out.push_str("{\"kind\":");
        push_json_str(
            &mut out,
            if pool[n as usize].help {
                "help"
            } else {
                "note"
            },
        );
        out.push_str(",\"text\":");
        push_json_str(&mut out, &pool[n as usize].text);
        out.push_byte(b'}');
        n = pool[n as usize].next;
    }
    out.push_str("]}");
    return out;
}

/// A bare location block for a SECONDARY site, rendered into a note where the primary rendering
/// pass cannot reach another file's source. Builds its own line index (cold path).
@cold
pub(package) fn render_site(source: str, file: str, off: u32, span: u32) String {
    let line_starts = line_starts_of(source);
    let mut out = String::new();
    push_loc_block(&mut out, source, &line_starts, off, span, file);
    return out;
}
