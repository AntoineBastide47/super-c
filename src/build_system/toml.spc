// Minimal TOML parser for `build.toml`: `[section]` headers, `#` comments, strings, integers,
// booleans, string arrays, and single-line string inline tables.
// Floats, dates, multiline strings, nested arrays, and array-of-tables are intentionally omitted.
import utils::errors as diag;
import utils::diag_codes as dc;

pub(package) const TV_STR: u8 = 0;
pub(package) const TV_INT: u8 = 1;
pub(package) const TV_BOOL: u8 = 2;
pub(package) const TV_ARR: u8 = 3;
pub(package) const TV_TBL: u8 = 4;

const I64_MAX: i64 = 0x7FFFFFFFFFFFFFFF;

/// Single string key-value entry inside an inline TOML table (`TomlVal.tbl`).
pub(package) struct TomlPair {
    pub(package) k: String,
    pub(package) v: String,
}

/// Tagged value produced by the subset TOML parser (`kind` selects string, int, bool, array, or inline table).
pub(package) struct TomlVal {
    pub(package) kind: u8,
    pub(package) s: String,
    pub(package) i: i64,
    pub(package) b: bool,
    pub(package) arr: Vector<String>,
    pub(package) tbl: Vector<TomlPair>,
}

// Bootstrap constraint: the release compiler dispatches generic `Free` to a named `free` symbol.
extend TomlVal as Free {
    pub fn free(self: &mut Self) {
        self.s.free();
        self.arr.free();
        self.tbl.free();
    }
}

extend TomlVal {
    fn empty(kind: u8) TomlVal {
        return TomlVal {
            kind: kind,
            s: String::new(),
            i: 0,
            b: false,
            arr: Vector::<String>::new(),
            tbl: Vector::<TomlPair>::new(),
        };
    }
}

/// Flattened `(section, key, val)` assignment with byte offset `at` for manifest diagnostics.
pub(package) struct TomlItem {
    pub(package) section: String,
    pub(package) key: String,
    pub(package) at: u32,
    pub(package) val: TomlVal,
}

// Single-pass TOML lexer/parser state accumulating flat `TomlItem`s and syntax diagnostics.
struct Parser<'a> {
    pub(package) src: str<'a>,
    pub(package) i: usize,
    pub(package) section: String,
    pub(package) items: Vector<TomlItem>,
    pub(package) errors: diag::Errors,
}

const fn is_key_byte(b: u8) bool {
    return b >= b'a' && b <= b'z' || b >= b'A' && b <= b'Z' || b >= b'0' && b <= b'9' || b == b'-' || b == b'_' || b == b'.';
}

extend Parser {
    const fn at_end(self: &Self) bool {
        return self.i >= self.src.len();
    }

    const fn peek(self: &Self) u8 {
        if self.at_end() {
            return 0;
        }
        return self.src[self.i];
    }

    const fn skip_ws(self: &mut Self, nl: bool) {
        while !self.at_end() {
            let b = self.peek();
            if b == b' ' || b == b'\t' || b == b'\r' {
                self.i = self.i + 1;
            } else if nl && b == b'\n' {
                self.i = self.i + 1;
            } else if b == b'#' {
                while !self.at_end() && self.peek() != b'\n' {
                    self.i = self.i + 1;
                }
            } else {
                break;
            }
        }
    }

    fn err(self: &mut Self, at: usize, msg: String) {
        self.errors.emit(dc::MANIFEST_SYNTAX_ERROR, at as u32, 1, msg);
        while !self.at_end() && self.peek() != b'\n' {
            self.i = self.i + 1;
        }
    }

    fn parse_key(self: &mut Self) String {
        if self.peek() == b'"' {
            return switch self.parse_string() {
                Some(k) => k,
                None => String::new(),
            };
        }
        let start = self.i;
        while !self.at_end() && is_key_byte(self.peek()) {
            self.i = self.i + 1;
        }
        return String::from_str(self.src.slice(start, self.i));
    }

    fn parse_string(self: &mut Self) Option<String> {
        let q = self.i;
        self.i = self.i + 1;
        let mut out = String::new();
        while !self.at_end() {
            let b = self.peek();
            if b == b'"' {
                self.i = self.i + 1;
                return Some(out);
            }
            if b == b'\n' {
                break;
            }
            if b == b'\\' {
                self.i = self.i + 1;
                let e = self.peek();
                if e == b'n' {
                    out.push_byte(b'\n');
                } else if e == b't' {
                    out.push_byte(b'\t');
                } else if e == b'r' {
                    out.push_byte(b'\r');
                } else if e == b'"' || e == b'\\' {
                    out.push_byte(e);
                } else {
                    self.err(self.i, format("unknown escape in string"));
                    return None;
                }
                self.i = self.i + 1;
            } else {
                out.push_byte(b);
                self.i = self.i + 1;
            }
        }
        self.err(q, format("unterminated string"));
        return None;
    }

    fn parse_value(self: &mut Self) Option<TomlVal> {
        self.skip_ws(false);
        let b = self.peek();
        if b == b'"' {
            let s = self.parse_string();
            if s.is_none() {
                return None;
            }
            let mut v = TomlVal::empty(TV_STR);
            v.s = s.unwrap();
            return Some(v);
        }
        if b == b'[' {
            self.i = self.i + 1;
            let mut v = TomlVal::empty(TV_ARR);
            loop {
                self.skip_ws(true);
                if self.peek() == b']' {
                    self.i = self.i + 1;
                    return Some(v);
                }
                if self.peek() != b'"' {
                    self.err(self.i, format("arrays may only contain strings"));
                    return None;
                }
                let s = self.parse_string();
                if s.is_none() {
                    return None;
                }
                v.arr.push(s.unwrap());
                self.skip_ws(true);
                if self.peek() == b',' {
                    self.i = self.i + 1;
                } else if self.peek() != b']' {
                    self.err(self.i, format("expected ',' or ']' in array"));
                    return None;
                }
            }
        }
        if b == b'{' {
            self.i = self.i + 1;
            let mut v = TomlVal::empty(TV_TBL);
            loop {
                self.skip_ws(false);
                if self.peek() == b'}' {
                    self.i = self.i + 1;
                    return Some(v);
                }
                let k = self.parse_key();
                if k.len() == 0 {
                    self.err(self.i, format("expected key in inline table"));
                    return None;
                }
                self.skip_ws(false);
                if self.peek() != b'=' {
                    self.err(self.i, format("expected '=' in inline table"));
                    return None;
                }
                self.i = self.i + 1;
                self.skip_ws(false);
                if self.peek() != b'"' {
                    self.err(self.i, format("inline tables may only contain string values"));
                    return None;
                }
                let s = self.parse_string();
                if s.is_none() {
                    return None;
                }
                v.tbl.push(TomlPair { k: k, v: s.unwrap() });
                self.skip_ws(false);
                if self.peek() == b',' {
                    self.i = self.i + 1;
                } else if self.peek() != b'}' {
                    self.err(self.i, format("expected ',' or '}}' in inline table"));
                    return None;
                }
            }
        }
        if b == b't' || b == b'f' {
            let k = self.parse_key();
            let is_true = k.as_str() == "true";
            let ok = is_true || k.as_str() == "false";
            if ok {
                let mut v = TomlVal::empty(TV_BOOL);
                v.b = is_true;
                return Some(v);
            }
            self.err(self.i, format("expected value"));
            return None;
        }
        if b == b'-' || b >= b'0' && b <= b'9' {
            let neg = b == b'-';
            if neg {
                self.i = self.i + 1;
            }
            let ds = self.i;
            let mut n: i64 = 0;
            while !self.at_end() && self.peek() >= b'0' && self.peek() <= b'9' {
                let d = (self.peek() - b'0') as i64;
                if n > (I64_MAX - d) / 10 {
                    self.err(ds, format("integer out of range"));
                    return None;
                }
                n = n * 10 + d;
                self.i = self.i + 1;
            }
            if self.i == ds {
                self.err(self.i, format("expected digits"));
                return None;
            }
            let mut v = TomlVal::empty(TV_INT);
            v.i = if neg {
                -n
            } else {
                n
            };
            return Some(v);
        }
        self.err(self.i, format("expected value"));
        return None;
    }

    fn parse_line(self: &mut Self) {
        if self.peek() == b'[' {
            let at = self.i;
            self.i = self.i + 1;
            let name = self.parse_key();
            if name.len() == 0 || self.peek() != b']' {
                self.err(at, format("malformed section header"));
                return;
            }
            self.i = self.i + 1;
            self.section = name;
            // Record bare section headers as keyless items so schema validation sees empty `[lib]`.
            self.items.push(
                TomlItem {
                    section: self.section.clone(),
                    key: String::new(),
                    at: at as u32,
                    val: TomlVal::empty(TV_BOOL),
                },
            );
            return;
        }
        let at = self.i;
        let key = self.parse_key();
        if key.len() == 0 {
            self.err(at, format("expected key"));
            return;
        }
        self.skip_ws(false);
        if self.peek() != b'=' {
            self.err(self.i, format("expected '=' after key"));
            return;
        }
        self.i = self.i + 1;
        let val = self.parse_value();
        if val.is_none() {
            return;
        }
        self.items.push(TomlItem { section: self.section.clone(), key: key, at: at as u32, val: val.unwrap() });
        self.skip_ws(false);
        if !self.at_end() && self.peek() != b'\n' {
            self.err(self.i, format("unexpected trailing characters"));
        }
    }
}

/// Parse `src` into file-order items, appending unfinalized diagnostics into `errs`.
/// Returns `None` on any error (resyncing per line); callers decide whether to render or inspect spans.
pub(package) fn parse_into(src: str, errs: &mut diag::Errors) Option<Vector<TomlItem>> {
    let mut p = Parser {
        src: src,
        i: 0,
        section: String::new(),
        items: Vector::<TomlItem>::new(),
        errors: diag::Errors::new(),
    };
    loop {
        p.skip_ws(true);
        if p.at_end() {
            break;
        }
        p.parse_line();
    }
    let bad = p.errors.has_errors();
    errs.append(&mut p.errors);
    if bad {
        return None;
    }
    return Some(replace(&mut p.items, Vector::<TomlItem>::new()));
}
