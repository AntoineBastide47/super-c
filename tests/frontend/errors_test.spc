// Self-hosted port of tests/errors_test.c: direct coverage of utils::errors; emit (message + span
// collection), finalize (1-based line:col, caret count/clamping, \r/\n/\r\n line starts, long-line
// windowing, file prefix, notes, offset-past-EOF). The two log-capture cases (plain vs pty-colored
// stderr) test terminal I/O plumbing, not rendering logic, and are covered by the C suite.
import utils::errors as diag;
import lexer::token as tok;
import string as cstring;
import utils::diag_codes as dc;

// Array-field wrappers: `{}` init zero-fills the omitted array.
struct Buf202 {
    pub b: [char; 202],
}
struct Buf151 {
    pub b: [char; 151],
}

const fn offset_of(src: str, needle: str) u32 {
    let p = unsafe cstring::strstr(src.ptr() as *const char, needle.ptr() as *const char);
    if p == null {
        return 0;
    }
    return (p as usize - src.ptr() as usize) as u32;
}

// Emit one message at (off, span) over `src`, finalize with `file`, and return an owned copy of the
// rendered block 0 (owned so the caller can free `e` before inspecting it).
fn render_into(e: &mut diag::Errors, src: str, msg: str, off: u32, span: u32, file: str) String {
    e.emit(dc::NONE, off, span, format("{}", msg));
    e.finalize(src, file);
    return e.rendered_errors.at(0).clone();
}

@test
fn line_col_and_carets() {
    let src = "ab\ncd\n  foo bar\n"; // "bar" on line 3
    let mut e = diag::Errors::new();
    let b = render_into(&mut e, src, "boom", offset_of(src, "bar"), 3, "");
    assert(b.contains("error: boom"), "message");
    assert(b.contains("--> 3:7"), "1-based line:col");
    assert(b.contains("3 | "), "gutter");
    assert(b.contains("  foo bar"), "offending source line");
    assert(b.contains("^^^"), "span == 3 carets");
    assert(!b.contains("^^^^"), "...and no more than 3");
}

@test
fn file_in_location() {
    let src = "ab\ncd\n  foo bar\n";
    let mut e = diag::Errors::new();
    let b = render_into(&mut e, src, "boom", offset_of(src, "bar"), 3, "src/foo.spc");
    assert(b.contains("--> src/foo.spc:3:7"), "file:line:col");
}

@test
fn notes() {
    let src = "let x = y;\n";
    let mut e = diag::Errors::new();
    e.emit(dc::NONE, offset_of(src, "y"), 1, format("{}", "unknown name"));
    e.note(format("did you mean '{}'?", "x"));
    e.finalize(src, "");
    assert(e.errors.at(0).msg.eq_str("unknown name"), "record not rewritten by finalize");
    let b = e.rendered_errors.at(0).clone();
    assert(b.contains("error: unknown name"), "error line");
    assert(b.contains("= note: did you mean 'x'?"), "note line");

    let src2 = "let b = a;\nuse(a);\n";
    let off2 = offset_of(src2, "let b = a;");
    let mut e2 = diag::Errors::new();
    e2.emit(dc::NONE, offset_of(src2, "use(a)"), 6, format("{}", "moved"));
    e2.note_span_at(0, tok::Span::new(off2, off2 + 10), format("{}", "value moved here"));
    e2.finalize(src2, "t.spc");
    let b2 = e2.rendered_errors.at(0).clone();
    assert(b2.contains("= note: value moved here\n--> t.spc:1:1"), "spanned note location");
    assert(b2.contains("1 | let b = a;"), "spanned note source line");

    diag::enable_json("");
    let mut e3 = diag::Errors::new();
    e3.emit(dc::NONE, offset_of(src2, "use(a)"), 6, format("{}", "moved"));
    e3.note_span_at(0, tok::Span::new(off2, off2 + 10), format("{}", "value moved here"));
    e3.finalize(src2, "t.spc");
    let j3 = e3.rendered_errors.at(0).clone();
    assert(j3.contains("\"line\":1,\"col\":1,\"end_line\":1,\"end_col\":11"), "spanned note json range");
}

@test
fn caret_clamping() {
    let src = "ab\ncd\n  foo bar\n";
    let off = offset_of(src, "bar");
    let mut e0 = diag::Errors::new();
    let zero = render_into(&mut e0, src, "m", off, 0, ""); // span < 1 -> a single caret
    assert(zero.contains("^") && !zero.contains("^^"), "zero span -> one caret");

    // A span overrunning the line end is clamped to what remains ("bc" of "abc" -> 2 carets).
    let mut e1 = diag::Errors::new();
    let over = render_into(&mut e1, "abc\n", "m", 1, 100, "");
    assert(over.contains("^^") && !over.contains("^^^"), "overrun clamped");
}

@test
fn line_starts_crlf() {
    // '\r' alone, '\n' alone, and '\r\n' together each start a new line; 'd' is line 4 col 1.
    let src = "a\rb\nc\r\nd";
    let mut e = diag::Errors::new();
    let b = render_into(&mut e, src, "m", offset_of(src, "d"), 1, "");
    assert(b.contains("--> 4:1"), "mixed terminators");
}

@test
fn long_line_windowing() {
    let mut buf = Buf202 {};
    for i in 0..200 {
        unsafe buf.b[i] = 'x' as char;
    }
    buf.b[200] = '\n' as char;
    let mut e = diag::Errors::new();
    e.emit(dc::NONE, 180, 3, format("{}", "m"));
    e.finalize(unsafe str::from_raw(((&buf.b[0]) as *const char) as *const u8, 201), "");
    let b = e.rendered_errors.at(0).clone();
    assert(b.contains("--> 1:181"), "column past the window");
    assert(b.contains("^"), "a caret");
    // 150 x's in a row would mean no windowing; the 200-char line must be trimmed below that.
    let mut needle = Buf151 {};
    for k in 0..150 {
        unsafe needle.b[k] = 'x' as char;
    }
    assert(
        !b.contains(unsafe str::from_raw(((&needle.b[0]) as *const char) as *const u8, 150)),
        "long line windowed below 150 chars",
    );
}

@test
fn offset_past_eof() {
    let src = "abc\n";
    let mut e = diag::Errors::new();
    let b = render_into(&mut e, src, "eof", src.len() as u32 + 50, 1, ""); // clamped to src_len, no OOB
    assert(b.contains("error: eof"), "renders without overrun");
    assert(b.contains("--> 2:1"), "clamped to end of source");
    assert(b.contains("^") && !b.contains("^^"), "single caret at EOF");
}

// Every diagnostic code but a removed one (5) has a stable name, and the name gives the code back.
@test
fn diagnostic_codes_round_trip_their_names() {
    for c in 1..dc::COUNT {
        if c == 5 {
            assert_eq(dc::name(c).len(), 0);
            continue;
        }
        assert(dc::name(c).len() != 0, "a code has a name");
        assert_eq(dc::by_name(dc::name(c)), c);
    }
    assert_eq(dc::by_name("no such code"), dc::NONE);
    assert_eq(dc::by_name(""), dc::NONE);
}
