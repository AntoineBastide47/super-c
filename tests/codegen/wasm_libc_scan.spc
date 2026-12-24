// File listing and minimal token scan for `wasm_libc_test.spc`: extracts C symbols bound by `extern`
// blocks under `ffi/`, `std/`, and `src/` along with whether `@platform`/`@arch` attributes keep wasm32.

import std::platform::fs;

/// One function or static of an `extern` block: its C symbol (`@import` pin, else declared name), its line,
/// and whether a wasm32 build keeps it.
pub struct ExternSym {
    pub name: String,
    pub line: u32,
    pub wasm: bool,
}

/// The scanned `extern` symbols of one source file.
pub struct Scan {
    pub externs: Vector<ExternSym>,
    pub error: String,
    pub error_line: u32,
}

const TOK_IDENT: u8 = 0;
const TOK_STRING: u8 = 1;
const TOK_PUNCT: u8 = 2;

struct Tok {
    pub kind: u8,
    pub start: u32,
    pub len: u32,
    pub line: u32,
}

/// The bytes of the file at `path`; None when it cannot be opened or read.
pub fn read_file(path: str) Option<String> {
    let opened = fs::open(path, fs::OpenOptions { read: true });
    if opened.is_err() {
        return None;
    }
    let mut f = opened.unwrap();
    let md = f.metadata();
    if md.is_err() {
        return None;
    }
    let n = md.unwrap().size as usize;
    let mut text = String::with_capacity(n);
    let got = switch f.read_full(unsafe SliceMut::<u8> { ptr: text.spare_mut(n), len: n }) {
        Ok(k) => k,
        Err(_) => {
            return None;
        },
    };
    if f.close().is_err() {
        return None;
    }
    text.advance_len(got);
    return Some(text);
}

/// The `.spc` files under `dir`, recursively, as paths relative to `dir` in byte order.
pub fn list_spc(dir: str, out: &mut Vector<String>) bool {
    let ok = list_spc_in(dir, "", out);
    out.sort();
    return ok;
}

fn list_spc_in(root: str, rel: str, out: &mut Vector<String>) bool {
    let mut path = String::from_str(root);
    path.push_byte(b'/');
    path.push_str(rel);
    let opened = fs::read_dir(&path);
    if opened.is_err() {
        return false;
    }
    let mut d = opened.unwrap();
    let mut dirs = Vector::<String>::new();
    let mut ok = true;
    // Bounded by the entries of the directory.
    while let Some(r) = d.next() {
        if r.is_err() {
            ok = false;
            break;
        }
        let e = r.unwrap();
        if e.name.starts_with(".") {
            continue;
        }
        let mut child_rel = String::from_str(rel);
        child_rel.push_str(e.name);
        let is_dir = switch e.kind {
            Some(File) => false,
            Some(Dir) => true,
            _ => {
                let mut child = String::from_str(&path);
                child.push_str(e.name);
                fs::stat(&child).map(|m: fs::Metadata| m.kind == fs::FileKind::Dir).unwrap_or(false)
            },
        };
        if is_dir {
            child_rel.push_byte(b'/');
            dirs.push(child_rel);
        } else if child_rel.ends_with(".spc") {
            out.push(child_rel);
        }
    }
    for sub in dirs.iter() {
        ok = list_spc_in(root, sub.as_str(), out) && ok;
    }
    return ok;
}

/// The extern symbols of `src`.
pub fn scan(src: str) Scan {
    let mut s = Scan { externs: Vector::<ExternSym>::new(), error: String::new(), error_line: 0 };
    let mut toks = Vector::<Tok>::new();
    if tokenize(src, &mut toks, &mut s) {
        read_externs(src, &toks, &mut s);
    }
    return s;
}

const fn at(src: str, i: usize) u8 {
    if i < src.len() {
        return src.byte_at(i);
    }
    return 0;
}

const fn is_digit(b: u8) bool {
    return b >= b'0' && b <= b'9';
}

const fn is_word_byte(b: u8) bool {
    return b == b'_' || b >= b'a' && b <= b'z' || b >= b'A' && b <= b'Z' || is_digit(b) || b >= 0x80;
}

const fn utf8_len(b: u8) usize {
    if b >= 0xF0 {
        return 4;
    }
    if b >= 0xE0 {
        return 3;
    }
    if b >= 0xC0 {
        return 2;
    }
    return 1;
}

const fn mt_closer(b: u8) u8 {
    if b == b'(' {
        return b')';
    }
    if b == b'[' {
        return b']';
    }
    return b'}';
}

const fn matchertext_ahead(src: str, i: usize) bool {
    let mut j = i;
    while at(src, j) == b'(' || at(src, j) == b'[' || at(src, j) == b'{' {
        j += 1;
    }
    let openers = j - i;
    for k in 0..openers {
        if at(src, j) != mt_closer(src.byte_at(i + openers - 1 - k)) {
            return false;
        }
        j += 1;
    }
    return at(src, j) == b'"';
}

const fn raw_mt_end(src: str, i: usize, line: &mut u32) usize {
    let o = at(src, i + 1);
    if o != b'(' && o != b'[' && o != b'{' {
        return 0;
    }
    let mut depth: usize = 0;
    let mut j = i + 1;
    while j < src.len() {
        let c = src.byte_at(j);
        if c == b'(' || c == b'[' || c == b'{' {
            depth += 1;
        } else if c == b')' || c == b']' || c == b'}' {
            depth -= 1;
            if depth == 0 {
                return if at(src, j + 1) == b'"' {
                    j + 2
                } else {
                    0
                };
            }
        } else if c == b'\n' {
            *line += 1;
        }
        j += 1;
    }
    return 0;
}

const fn string_end(src: str, i: usize) usize {
    let mut j = i;
    while j < src.len() {
        let b = src.byte_at(j);
        if b == b'"' {
            return j;
        }
        if b == b'\n' {
            return 0;
        }
        j += if b == b'\\' {
            2
        } else {
            1
        };
    }
    return 0;
}

const fn quote_end(src: str, i: usize) usize {
    if at(src, i + 1) == b'\\' {
        let mut j = i + 3;
        while j < src.len() && src.byte_at(j) != b'\'' && src.byte_at(j) != b'\n' {
            j += 1;
        }
        if at(src, j) != b'\'' {
            return 0;
        }
        return j + 1;
    }
    let n = utf8_len(at(src, i + 1));
    if at(src, i + 1 + n) == b'\'' {
        return i + 2 + n;
    }
    return i + 1;
}

fn fail(s: &mut Scan, line: u32, msg: str) bool {
    s.error = String::from_str(msg);
    s.error_line = line;
    return false;
}

fn tokenize(src: str, toks: &mut Vector<Tok>, s: &mut Scan) bool {
    let n = src.len();
    let mut i: usize = 0;
    let mut line: u32 = 1;
    while i < n {
        let b = src.byte_at(i);
        if b == b'\n' {
            line += 1;
            i += 1;
        } else if b == b' ' || b == b'\t' || b == b'\r' {
            i += 1;
        } else if b == b'/' && at(src, i + 1) == b'/' {
            while i < n && src.byte_at(i) != b'\n' {
                i += 1;
            }
        } else if b == b'/' && at(src, i + 1) == b'*' {
            let first = line;
            let mut depth: usize = 1;
            i += 2;
            while depth > 0 {
                if i >= n {
                    return fail(s, first, "unterminated block comment");
                }
                let c = src.byte_at(i);
                if c == b'/' && at(src, i + 1) == b'*' {
                    depth += 1;
                    i += 2;
                } else if c == b'*' && at(src, i + 1) == b'/' {
                    depth -= 1;
                    i += 2;
                } else {
                    if c == b'\n' {
                        line += 1;
                    }
                    i += 1;
                }
            }
        } else if b == b'"' {
            let end = string_end(src, i + 1);
            if end == 0 {
                return fail(s, line, "unterminated string literal");
            }
            toks.push(Tok { kind: TOK_STRING, start: (i + 1) as u32, len: (end - i - 1) as u32, line: line });
            i = end + 1;
        } else if b == b'\'' {
            i = quote_end(src, i);
            if i == 0 {
                return fail(s, line, "unterminated character literal");
            }
        } else if is_digit(b) {
            while i < n && is_word_byte(src.byte_at(i)) {
                i += 1;
            }
        } else if is_word_byte(b) {
            let start = i;
            while i < n && is_word_byte(src.byte_at(i)) {
                i += 1;
            }
            let word = src.slice(start, i);
            if word == "b" && at(src, i) == b'"' {
                let end = string_end(src, i + 1);
                if end == 0 {
                    return fail(s, line, "unterminated byte string literal");
                }
                i = end + 1;
            } else if word == "b" && at(src, i) == b'\'' {
                i = quote_end(src, i);
                if i == 0 {
                    return fail(s, line, "unterminated byte character literal");
                }
            } else if word == "M" && at(src, i) == b'"' {
                let first = line;
                i = raw_mt_end(src, i, &mut line);
                if i == 0 {
                    return fail(s, first, "unterminated matchertext literal");
                }
            } else if word == "M" && matchertext_ahead(src, i) {
                return fail(s, line, "a matchertext literal with holes, which the scan does not read");
            } else {
                toks.push(Tok { kind: TOK_IDENT, start: start as u32, len: (i - start) as u32, line: line });
            }
        } else {
            toks.push(Tok { kind: TOK_PUNCT, start: i as u32, len: 1, line: line });
            i += 1;
        }
    }
    return true;
}

const fn text<'a>(src: str<'a>, toks: &Vector<Tok>, k: usize) str<'a> {
    if k >= toks.len() {
        return "";
    }
    let t = toks[k];
    return src.slice(t.start as usize, (t.start + t.len) as usize);
}

const fn is_kind(toks: &Vector<Tok>, k: usize, kind: u8) bool {
    return k < toks.len() && toks[k].kind == kind;
}

const fn is_punct(src: str, toks: &Vector<Tok>, k: usize, p: str) bool {
    return is_kind(toks, k, TOK_PUNCT) && text(src, toks, k) == p;
}

const fn is_word(src: str, toks: &Vector<Tok>, k: usize, w: str) bool {
    return is_kind(toks, k, TOK_IDENT) && text(src, toks, k) == w;
}

const fn keeps_wasm(src: str, toks: &Vector<Tok>, k: usize, arch: bool, end: &mut usize) bool {
    let want = if arch {
        "wasm32"
    } else {
        "wasm"
    };
    let mut j = k + 1;
    let neg = is_punct(src, toks, j, "!");
    if neg {
        j += 1;
    }
    let mut found = false;
    // Bounded by the tokens.
    while j < toks.len() && !is_punct(src, toks, j, ")") {
        if is_word(src, toks, j, want) {
            found = true;
        }
        j += 1;
    }
    *end = j + 1;
    return found != neg;
}

fn read_externs(src: str, toks: &Vector<Tok>, s: &mut Scan) {
    let mut depth: usize = 0;
    let mut block: usize = 0;
    let mut pin = String::new();
    let mut wasm = true;
    let mut block_wasm = true;
    let mut k: usize = 0;
    while k < toks.len() {
        let line = toks[k].line;
        if is_punct(src, toks, k, "@") && (is_word(src, toks, k + 1, "platform") || is_word(src, toks, k + 1, "arch")) && is_punct(
            src,
            toks,
            k + 2,
            "(",
        ) {
            let mut end: usize = 0;
            wasm = keeps_wasm(src, toks, k + 2, is_word(src, toks, k + 1, "arch"), &mut end) && wasm;
            k = end;
            continue;
        }
        if is_punct(src, toks, k, "{") || is_punct(src, toks, k, "}") || is_punct(src, toks, k, ";") {
            wasm = true;
        }
        if is_punct(src, toks, k, "{") {
            depth += 1;
        } else if is_punct(src, toks, k, "}") {
            if depth == 0 {
                let _ = fail(s, line, "unbalanced '}'");
                return;
            }
            depth -= 1;
            if depth < block {
                block = 0;
            }
            if depth == block {
                pin.clear();
            }
        } else if is_word(src, toks, k, "extern") {
            let mut j = k + 1;
            if !is_kind(toks, j, TOK_STRING) {
                let _ = fail(s, line, "an 'extern' without its ABI string");
                return;
            }
            j += 1;
            if is_kind(toks, j, TOK_STRING) {
                j += 1;
            }
            if !is_punct(src, toks, j, "{") {
                let _ = fail(s, line, "an 'extern' without its '{'");
                return;
            }
            depth += 1;
            block = depth;
            block_wasm = wasm;
            wasm = true;
            pin.clear();
            k = j + 1;
            continue;
        } else if block > 0 && depth == block {
            if is_punct(src, toks, k, "@") && is_word(src, toks, k + 1, "import") && is_punct(src, toks, k + 2, "(") && is_kind(
                toks,
                k + 3,
                TOK_STRING,
            ) && is_punct(src, toks, k + 4, ")") {
                pin = String::from_str(text(src, toks, k + 3));
                k += 5;
                continue;
            }
            let data = is_word(src, toks, k, "static");
            let mut n = k + 1;
            if data && is_word(src, toks, n, "mut") {
                n += 1;
            }
            if (data || is_word(src, toks, k, "fn")) && is_kind(toks, n, TOK_IDENT) {
                let name = if pin.is_empty() {
                    String::from_str(text(src, toks, n))
                } else {
                    pin.clone()
                };
                s.externs.push(ExternSym { name: name, line: line, wasm: block_wasm && wasm });
                pin.clear();
                k = n + 1;
                continue;
            }
            if is_punct(src, toks, k, ";") {
                pin.clear();
            }
        }
        k += 1;
    }
}
