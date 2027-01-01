// Opt-in relaxed JSON / JSONC / JSON5 parsing for `std::json`.
// Strict RFC 8259 paths (`parse_value`, `parse_value_arena`, `from_json`, `TapeParser`) remain
// untouched and zero-overhead; callers opt into comments, trailing commas, single quotes,
// unquoted keys, hex/leading-sign numbers, or non-finite floats via [`ParseOptions`].
import std::json::num as jnum;
import std::json::stage1 as s1;
import std::json::tape as tape;
import std::json::value as jval;
import std::wire as wire;

/// Opt-in parser extensions beyond strict RFC 8259 JSON.
@derive(Copy, Clone, Eq, Format)
pub struct ParseOptions {
    /// Allow `// ...` line comments and `/* ... */` block comments.
    pub allow_comments: bool,
    /// Allow a trailing comma before `}` or `]`.
    pub allow_trailing_commas: bool,
    /// Allow `'...'` single-quoted strings in addition to `"..."`.
    pub allow_single_quotes: bool,
    /// Allow unquoted identifier keys in objects (e.g. `{foo: 1, $bar_2: 2}`).
    pub allow_unquoted_keys: bool,
    /// Allow JSON5 `NaN`, `Infinity`, `+Infinity`, `-Infinity`, leading `+`, `.5`, `5.`, and `0x` hex integers.
    pub allow_non_finite: bool,
}

extend ParseOptions {
    /// Strict RFC 8259 JSON (all relaxed extensions disabled).
    pub const fn strict() ParseOptions {
        return ParseOptions {
            allow_comments: false,
            allow_trailing_commas: false,
            allow_single_quotes: false,
            allow_unquoted_keys: false,
            allow_non_finite: false,
        };
    }

    /// JSON with Comments (JSONC): `//` and `/* */` comments plus trailing commas.
    pub const fn jsonc() ParseOptions {
        return ParseOptions {
            allow_comments: true,
            allow_trailing_commas: true,
            allow_single_quotes: false,
            allow_unquoted_keys: false,
            allow_non_finite: false,
        };
    }

    /// JSON5: comments, trailing commas, single quotes, unquoted keys, hex/sign numbers, and `NaN`/`Infinity`.
    pub const fn json5() ParseOptions {
        return ParseOptions {
            allow_comments: true,
            allow_trailing_commas: true,
            allow_single_quotes: true,
            allow_unquoted_keys: true,
            allow_non_finite: true,
        };
    }

    /// Return `true` if every relaxed extension is disabled.
    pub const fn is_strict(self: Self) bool {
        return !self.allow_comments && !self.allow_trailing_commas && !self.allow_single_quotes && !self.allow_unquoted_keys && !self.allow_non_finite;
    }
}

const fn is_ws_byte(b: u8) bool {
    return b == b' ' || b == b'\t' || b == b'\n' || b == b'\r';
}

const fn is_ident_start(b: u8) bool {
    return b >= b'a' && b <= b'z' || b >= b'A' && b <= b'Z' || b == b'_' || b == b'$';
}

const fn is_ident_cont(b: u8) bool {
    return is_ident_start(b) || b >= b'0' && b <= b'9';
}

const fn hex_val(b: u8) i32 {
    if b >= b'0' && b <= b'9' {
        return b - b'0';
    }
    if b >= b'a' && b <= b'f' {
        return b - b'a' + 10u8;
    }
    if b >= b'A' && b <= b'F' {
        return b - b'A' + 10u8;
    }
    return -1;
}

const fn match_word(p: *const u8, i: usize, n: usize, word: str) bool {
    let wl = word.len();
    if i + wl > n {
        return false;
    }
    let wp = word.ptr();
    for k in 0..wl {
        if unsafe *(p + i + k) != unsafe *(wp + k) {
            return false;
        }
    }
    if i + wl < n && is_ident_cont(unsafe *(p + i + wl)) {
        return false;
    }
    return true;
}

// Skip whitespace and (when `allow_comments` is true) `//` and `/* */` comments.
const fn skip_ws_and_comments(p: *const u8, mut i: usize, n: usize, allow_comments: bool) Result<usize, tape::JsonError> {
    loop {
        while i < n && is_ws_byte(unsafe *(p + i)) {
            i += 1;
        }
        if !allow_comments || i + 1 >= n || unsafe *(p + i) != b'/' {
            return Ok(i);
        }
        let nxt = unsafe *(p + i + 1);
        if nxt == b'/' {
            i += 2;
            while i < n && unsafe *(p + i) != b'\n' {
                i += 1;
            }
        } else if nxt == b'*' {
            let start = i;
            i += 2;
            let mut closed = false;
            while i + 1 < n {
                if unsafe *(p + i) == b'*' && unsafe *(p + i + 1) == b'/' {
                    i += 2;
                    closed = true;
                    break;
                }
                i += 1;
            }
            if !closed {
                return Err(tape::JsonError::new(UnexpectedEof, start));
            }
        } else {
            return Ok(i);
        }
    }
}

// Normalize relaxed JSON/JSONC/JSON5 into canonical JSON, optionally preserving bare `NaN`,
// `Infinity`, and `-Infinity` tokens when `keep_non_finite` is true (setting `*saw_nf = true`).
fn normalize_inner(src: str, opts: ParseOptions, keep_non_finite: bool, saw_nf: &mut bool) Result<
    String,
    tape::JsonError
> {
    let p = src.ptr();
    let n = src.len();
    let mut out = String::with_capacity(n + 16);
    // Container stack: 1 = object (`{`), 2 = array (`[`).
    let mut stack: [u8; 1024] = [0u8; 1024];
    let mut depth: usize = 0;
    // `expect_key` is true immediately after `{` or `,` inside an object.
    let mut expect_key = false;
    let mut i: usize = 0;

    loop {
        i = skip_ws_and_comments(p, i, n, opts.allow_comments)?;
        if i >= n {
            break;
        }
        let b = unsafe *(p + i);
        if b == b'"' {
            out.push_byte(b'"');
            i += 1;
            let mut closed = false;
            while i < n {
                let c = unsafe *(p + i);
                if c == b'\\' {
                    if i + 1 >= n {
                        return Err(tape::JsonError::new(UnclosedString, i));
                    }
                    let esc = unsafe *(p + i + 1);
                    if opts.allow_single_quotes && esc == b'\n' {
                        // JSON5 multi-line string continuation `\` + LF.
                        i += 2;
                        continue;
                    }
                    if opts.allow_single_quotes && esc == b'\r' && i + 2 < n && unsafe *(p + i + 2) == b'\n' {
                        i += 3;
                        continue;
                    }
                    out.push_byte(b'\\');
                    out.push_byte(esc);
                    i += 2;
                } else if c == b'"' {
                    out.push_byte(b'"');
                    i += 1;
                    closed = true;
                    break;
                } else {
                    out.push_byte(c);
                    i += 1;
                }
            }
            if !closed {
                return Err(tape::JsonError::new(UnclosedString, n));
            }
            expect_key = false;
            continue;
        }
        if b == b'\'' && opts.allow_single_quotes {
            out.push_byte(b'"');
            i += 1;
            let mut closed = false;
            while i < n {
                let c = unsafe *(p + i);
                if c == b'\\' {
                    if i + 1 >= n {
                        return Err(tape::JsonError::new(UnclosedString, i));
                    }
                    let esc = unsafe *(p + i + 1);
                    if esc == b'\'' {
                        out.push_byte(b'\'');
                        i += 2;
                    } else if esc == b'\n' {
                        i += 2;
                    } else if esc == b'\r' && i + 2 < n && unsafe *(p + i + 2) == b'\n' {
                        i += 3;
                    } else {
                        out.push_byte(b'\\');
                        out.push_byte(esc);
                        i += 2;
                    }
                } else if c == b'\'' {
                    out.push_byte(b'"');
                    i += 1;
                    closed = true;
                    break;
                } else if c == b'"' {
                    out.push_str("\\\"");
                    i += 1;
                } else {
                    out.push_byte(c);
                    i += 1;
                }
            }
            if !closed {
                return Err(tape::JsonError::new(UnclosedString, n));
            }
            expect_key = false;
            continue;
        }
        if b == b'{' {
            if depth >= tape::TAPE_MAX_DEPTH {
                return Err(tape::JsonError::new(DepthLimit, i));
            }
            stack[depth] = 1u8;
            depth += 1;
            expect_key = true;
            out.push_byte(b'{');
            i += 1;
            continue;
        }
        if b == b'[' {
            if depth >= tape::TAPE_MAX_DEPTH {
                return Err(tape::JsonError::new(DepthLimit, i));
            }
            stack[depth] = 2u8;
            depth += 1;
            expect_key = false;
            out.push_byte(b'[');
            i += 1;
            continue;
        }
        if b == b'}' || b == b']' {
            if depth > 0 {
                depth -= 1;
            }
            expect_key = false;
            out.push_byte(b);
            i += 1;
            continue;
        }
        if b == b':' {
            expect_key = false;
            out.push_byte(b':');
            i += 1;
            continue;
        }
        if b == b',' {
            let next_i = skip_ws_and_comments(p, i + 1, n, opts.allow_comments)?;
            if opts.allow_trailing_commas && next_i < n {
                let nb = unsafe *(p + next_i);
                if nb == b'}' || nb == b']' {
                    // Drop the trailing comma before the closing delimiter.
                    i = next_i;
                    expect_key = false;
                    continue;
                }
            }
            out.push_byte(b',');
            i += 1;
            expect_key = depth > 0 && stack[depth - 1] == 1u8;
            continue;
        }
        if expect_key && opts.allow_unquoted_keys && is_ident_start(b) {
            let start = i;
            i += 1;
            while i < n && is_ident_cont(unsafe *(p + i)) {
                i += 1;
            }
            out.push_byte(b'"');
            out.push_str(unsafe str::from_raw(p + start, i - start));
            out.push_byte(b'"');
            expect_key = false;
            continue;
        }
        // JSON5 extended numbers and non-finite literals (`NaN`, `Infinity`, `+num`, `-Infinity`, `.5`, `5.`, `0xFF`).
        if opts.allow_non_finite && !expect_key {
            if match_word(p, i, n, "NaN") {
                if !keep_non_finite {
                    return Err(tape::JsonError::new(InvalidNumber, i));
                }
                *saw_nf = true;
                out.push_str("NaN");
                i += 3;
                continue;
            }
            if match_word(p, i, n, "Infinity") {
                if !keep_non_finite {
                    return Err(tape::JsonError::new(InvalidNumber, i));
                }
                *saw_nf = true;
                out.push_str("Infinity");
                i += 8;
                continue;
            }
            if b == b'+' || b == b'-' {
                let neg = b == b'-';
                let after_sign = i + 1;
                if match_word(p, after_sign, n, "Infinity") {
                    if !keep_non_finite {
                        return Err(tape::JsonError::new(InvalidNumber, i));
                    }
                    *saw_nf = true;
                    if neg {
                        out.push_str("-Infinity");
                    } else {
                        out.push_str("Infinity");
                    }
                    i = after_sign + 8;
                    continue;
                }
                if match_word(p, after_sign, n, "NaN") {
                    if !keep_non_finite {
                        return Err(tape::JsonError::new(InvalidNumber, i));
                    }
                    *saw_nf = true;
                    out.push_str("NaN");
                    i = after_sign + 3;
                    continue;
                }
                if after_sign + 1 < n && unsafe *(p + after_sign) == b'0' {
                    let hx = unsafe *(p + after_sign + 1);
                    if hx == b'x' || hx == b'X' {
                        let mut j = after_sign + 2;
                        let mut acc: u64 = 0u64;
                        let mut digits: usize = 0;
                        while j < n {
                            let hv = hex_val(unsafe *(p + j));
                            if hv < 0 {
                                break;
                            }
                            if acc > (u64::MAX - hv as u64) / 16u64 {
                                return Err(tape::JsonError::new(InvalidNumber, i));
                            }
                            acc = acc * 16u64 + hv as u64;
                            digits += 1;
                            j += 1;
                        }
                        if digits == 0 {
                            return Err(tape::JsonError::new(InvalidNumber, i));
                        }
                        if neg {
                            out.push_byte(b'-');
                        }
                        out.push_u64(acc);
                        i = j;
                        continue;
                    }
                }
                if after_sign < n && unsafe *(p + after_sign) == b'.' {
                    if neg {
                        out.push_byte(b'-');
                    }
                    out.push_str("0.");
                    i = after_sign + 1;
                    continue;
                }
                if !neg {
                    // Strip leading `+` on JSON5 positive numbers.
                    i += 1;
                    continue;
                }
            }
            if b == b'.' && i + 1 < n {
                let nb = unsafe *(p + i + 1);
                if nb >= b'0' && nb <= b'9' {
                    out.push_str("0.");
                    i += 1;
                    continue;
                }
            }
            if b == b'0' && i + 1 < n && (unsafe *(p + i + 1) == b'x' || unsafe *(p + i + 1) == b'X') {
                let mut j = i + 2;
                let mut acc: u64 = 0u64;
                let mut digits: usize = 0;
                while j < n {
                    let hv = hex_val(unsafe *(p + j));
                    if hv < 0 {
                        break;
                    }
                    if acc > (u64::MAX - hv as u64) / 16u64 {
                        return Err(tape::JsonError::new(InvalidNumber, i));
                    }
                    acc = acc * 16u64 + hv as u64;
                    digits += 1;
                    j += 1;
                }
                if digits == 0 {
                    return Err(tape::JsonError::new(InvalidNumber, i));
                }
                out.push_u64(acc);
                i = j;
                continue;
            }
            // Trailing decimal point on JSON5 numbers like `5.` -> `5.0`.
            if b >= b'0' && b <= b'9' {
                let start = i;
                while i < n {
                    let c = unsafe *(p + i);
                    if c < b'0' || c > b'9' {
                        break;
                    }
                    i += 1;
                }
                out.push_str(unsafe str::from_raw(p + start, i - start));
                if i < n && unsafe *(p + i) == b'.' {
                    let has_frac_digit = i + 1 < n && unsafe *(p + i + 1) >= b'0' && unsafe *(p + i + 1) <= b'9';
                    if !has_frac_digit {
                        out.push_str(".0");
                        i += 1;
                    }
                }
                continue;
            }
        }
        out.push_byte(b);
        i += 1;
    }
    return Ok(out);
}

/// Normalize a relaxed JSON / JSONC / JSON5 document into strict RFC 8259 JSON.
///
/// Note: rejects non-finite float tokens (`NaN`/`Infinity`) because strict RFC 8259 has no
/// representation for them; use [`parse_value_with`] or [`parse_arena_with`] to decode non-finite
/// floats into `Value::Float` / `ArenaValue::Float`.
pub fn normalize_relaxed(src: str, opts: ParseOptions) Result<String, tape::JsonError> {
    if opts.is_strict() {
        return Ok(String::from_str(src));
    }
    let mut saw_nf = false;
    return normalize_inner(src, opts, false, &mut saw_nf);
}

// =========================================================================
// Minimal normalized-JSON parser supporting `NaN` / `Infinity` / `-Infinity`
// =========================================================================

struct NonFiniteParser {
    p: *const u8,
    n: usize,
    pos: usize,
}

extend NonFiniteParser {
    const fn skip_ws(self: &mut Self) {
        self.pos = s1::skip_ws_fast(self.p, self.pos, self.n);
    }

    fn parse_string(self: &mut Self) Result<jval::CompactStr, tape::JsonError> {
        let p = self.p;
        let n = self.n;
        let start = self.pos;
        if start >= n || unsafe *(p + start) != b'"' {
            return Err(tape::JsonError::new(UnexpectedToken, start));
        }
        let body = start + 1;
        let hit = s1::find_string_special(p, body, n);
        if hit >= n {
            return Err(tape::JsonError::new(UnclosedString, start));
        }
        if unsafe *(p + hit) == b'"' {
            self.pos = hit + 1;
            return Ok(jval::CompactStr::from_str(unsafe str::from_raw(p + body, hit - body)));
        }
        let mut buf = String::with_capacity(64);
        let close_pos = switch s1::unescape_into_string(p, body, n, &mut buf) {
            Some(cp) => cp,
            None => {
                return Err(tape::JsonError::new(InvalidEscape, hit));
            },
        };
        self.pos = close_pos + 1;
        return Ok(jval::CompactStr::from_str(&buf));
    }

    fn parse_value(self: &mut Self, depth: usize) Result<jval::Value, tape::JsonError> {
        if depth > tape::TAPE_MAX_DEPTH {
            return Err(tape::JsonError::new(DepthLimit, self.pos));
        }
        self.skip_ws();
        let pos = self.pos;
        if pos >= self.n {
            return Err(tape::JsonError::new(UnexpectedEof, self.n));
        }
        let b = unsafe *(self.p + pos);
        if b == b'"' {
            let cs = self.parse_string()?;
            return Ok(jval::Value::Str(cs));
        }
        if b == b'{' {
            self.pos += 1;
            let mut obj = jval::Value::object();
            self.skip_ws();
            if self.pos < self.n && unsafe *(self.p + self.pos) == b'}' {
                self.pos += 1;
                return Ok(obj);
            }
            loop {
                self.skip_ws();
                let key = self.parse_string()?;
                self.skip_ws();
                if self.pos >= self.n || unsafe *(self.p + self.pos) != b':' {
                    return Err(tape::JsonError::new(UnexpectedToken, self.pos));
                }
                self.pos += 1;
                let val = self.parse_value(depth + 1)?;
                let _ = obj.insert(key.as_str(), val);
                self.skip_ws();
                if self.pos >= self.n {
                    return Err(tape::JsonError::new(UnexpectedEof, self.n));
                }
                let sep = unsafe *(self.p + self.pos);
                if sep == b',' {
                    self.pos += 1;
                    continue;
                }
                if sep == b'}' {
                    self.pos += 1;
                    return Ok(obj);
                }
                return Err(tape::JsonError::new(UnexpectedToken, self.pos));
            }
        }
        if b == b'[' {
            self.pos += 1;
            let mut arr = jval::Value::array();
            self.skip_ws();
            if self.pos < self.n && unsafe *(self.p + self.pos) == b']' {
                self.pos += 1;
                return Ok(arr);
            }
            loop {
                let elem = self.parse_value(depth + 1)?;
                let _ = arr.push(elem);
                self.skip_ws();
                if self.pos >= self.n {
                    return Err(tape::JsonError::new(UnexpectedEof, self.n));
                }
                let sep = unsafe *(self.p + self.pos);
                if sep == b',' {
                    self.pos += 1;
                    continue;
                }
                if sep == b']' {
                    self.pos += 1;
                    return Ok(arr);
                }
                return Err(tape::JsonError::new(UnexpectedToken, self.pos));
            }
        }
        if match_word(self.p, pos, self.n, "true") {
            self.pos = pos + 4;
            return Ok(jval::Value::Bool(true));
        }
        if match_word(self.p, pos, self.n, "false") {
            self.pos = pos + 5;
            return Ok(jval::Value::Bool(false));
        }
        if match_word(self.p, pos, self.n, "null") {
            self.pos = pos + 4;
            return Ok(jval::Value::Null);
        }
        if match_word(self.p, pos, self.n, "NaN") {
            self.pos = pos + 3;
            return Ok(jval::Value::Float(f64::NAN));
        }
        if match_word(self.p, pos, self.n, "Infinity") {
            self.pos = pos + 8;
            return Ok(jval::Value::Float(f64::INFINITY));
        }
        if b == b'-' && match_word(self.p, pos + 1, self.n, "Infinity") {
            self.pos = pos + 9;
            return Ok(jval::Value::Float(f64::NEG_INFINITY));
        }
        if b == b'-' || b >= b'0' && b <= b'9' {
            let start = pos;
            let mut end = pos;
            while end < self.n {
                let c = unsafe *(self.p + end);
                if is_ws_byte(c) || c == b',' || c == b']' || c == b'}' {
                    break;
                }
                end += 1;
            }
            let num_s = unsafe str::from_raw(self.p + start, end - start);
            self.pos = end;
            let mut is_float = false;
            for k in start..end {
                let c = unsafe *(self.p + k);
                if c == b'.' || c == b'e' || c == b'E' {
                    is_float = true;
                    break;
                }
            }
            if !is_float {
                if let Some(iv) = jnum::parse_json_i64(num_s) {
                    return Ok(jval::Value::Int(iv));
                }
                if let Some(uv) = jnum::parse_json_u64(num_s) {
                    return Ok(jval::Value::Uint(uv));
                }
            }
            return switch jnum::parse_json_f64(num_s) {
                Some(fv) => Ok(jval::Value::Float(fv)),
                None => Err(tape::JsonError::new(InvalidNumber, start)),
            };
        }
        return Err(tape::JsonError::new(UnexpectedToken, pos));
    }
}

fn value_to_arena<'a>(arena: &'a jval::ValueArena, v: &jval::Value) jval::ArenaValue<'a> {
    return switch v {
        jval::Value::Null => jval::ArenaValue::Null,
        jval::Value::Bool(b) => jval::ArenaValue::Bool(*b),
        jval::Value::Int(i) => jval::ArenaValue::Int(*i),
        jval::Value::Uint(u) => jval::ArenaValue::Uint(*u),
        jval::Value::Float(f) => jval::ArenaValue::Float(*f),
        jval::Value::Str(s) => jval::ArenaValue::Str(arena.alloc_str(s.as_str())),
        jval::Value::Array(a) => {
            let n = (**a).len();
            let mut arr = arena.new_array_with_capacity(n);
            for i in 0..n {
                let elem = value_to_arena(arena, &(**a)[i]);
                arr = arena.array_push(arr, elem);
            }
            jval::ArenaValue::Array(arr)
        },
        jval::Value::Object(m) => {
            let mut obj = arena.new_object_with_capacity((**m).len());
            let mut it = (**m).iter();
            while let Some((k, val)) = it.next() {
                let av = value_to_arena(arena, val);
                obj = arena.object_insert(obj, k.as_str(), av);
            }
            jval::ArenaValue::Object(obj)
        },
    };
}

/// Parse `src` into an owned [`jval::Value`] using `opts` (strict, JSONC, JSON5, or custom).
pub fn parse_value_with(src: str, opts: ParseOptions) Result<jval::Value, tape::JsonError> {
    if opts.is_strict() {
        return jval::parse_value(src);
    }
    let mut saw_nf = false;
    let norm = normalize_inner(src, opts, opts.allow_non_finite, &mut saw_nf)?;
    if !saw_nf {
        return jval::parse_value(&norm);
    }
    let view = norm.as_str();
    let mut p = NonFiniteParser { p: view.ptr(), n: view.len(), pos: 0 };
    let v = p.parse_value(0)?;
    p.skip_ws();
    if p.pos < p.n {
        return Err(tape::JsonError::new(TrailingData, p.pos));
    }
    return Ok(v);
}

/// Parse `src` into a mutable arena-backed [`jval::ArenaDoc`] using `opts`.
pub fn parse_arena_with(src: str, opts: ParseOptions) Result<jval::ArenaDoc, tape::JsonError> {
    if opts.is_strict() {
        return jval::parse_value_arena(src);
    }
    let mut saw_nf = false;
    let norm = normalize_inner(src, opts, opts.allow_non_finite, &mut saw_nf)?;
    if !saw_nf {
        return jval::parse_value_arena(&norm);
    }
    let view = norm.as_str();
    let mut p = NonFiniteParser { p: view.ptr(), n: view.len(), pos: 0 };
    let v = p.parse_value(0)?;
    p.skip_ws();
    if p.pos < p.n {
        return Err(tape::JsonError::new(TrailingData, p.pos));
    }
    let doc = jval::ArenaDoc::parse("null")?;
    let root = value_to_arena(doc.arena(), &v);
    doc.set_root(root);
    return Ok(doc);
}

/// Parse `src` into a reusable [`tape::TapeParser`] using `opts` (JSONC/JSON5 finite subset).
pub fn parse_tape_with<'a>(tp: &'a mut tape::TapeParser, src: str, opts: ParseOptions) Result<
    tape::TapeRef<'a>,
    tape::JsonError
> {
    if opts.is_strict() {
        return tp.parse(src);
    }
    let norm = normalize_relaxed(src, opts)?;
    return tp.parse(&norm);
}

/// Deserialize `T: wire::Decode` from relaxed JSON / JSONC / JSON5 `src`.
pub fn from_json_with<T: wire::Decode>(src: str, opts: ParseOptions) Result<T, wire::WireError> {
    if opts.is_strict() {
        return wire::from_json::<T>(src);
    }
    let norm = switch normalize_relaxed(src, opts) {
        Ok(s) => s,
        Err(e) => {
            return Err(wire::WireError::new(InvalidSyntax, e.offset));
        },
    };
    return wire::from_json::<T>(&norm);
}
