// Ordered key/value JSON DOM, iterative depth-capped parser, and serializer for the LSP.
// Uses an explicit value stack (no recursion), SWAR string scanning, and `\uXXXX` surrogate-pair
// decoding. `dump` re-escapes strings and formats integral numbers without `.0` for LSP IDs/positions.
import string as cstring;
import lsp::text as text;

const MAX_NESTING_DEPTH: usize = 1024;

@derive(Clone)
/// Single key-value entry stored in a `JSON::Obj` preserving insertion order.
pub(package) struct JSONPair {
    pub(package) key: String,
    pub(package) value: JSON,
}

/// Owned dynamically-typed JSON value used for LSP JSON-RPC request decoding and response serialization.
pub(package) enum JSON {
    Null,
    Bool(bool),
    Num(f64),
    Str(String),
    Arr(Vector<JSON>),
    Obj(Vector<JSONPair>),
}

extend JSON {
    pub(package) const fn integer(value: i64) JSON {
        return Num(value as f64);
    }

    pub(package) fn str(value: str) JSON {
        return Str(String::from_str(value));
    }

    pub(package) const fn string(value: String) JSON {
        return Str(value);
    }

    pub(package) fn array() JSON {
        return Arr(Vector::<JSON>::new());
    }

    pub(package) fn object() JSON {
        return Obj(Vector::<JSONPair>::new());
    }

    pub(package) const fn is_null(self: &Self) bool {
        return switch self {
            Null => true,
            _ => false,
        };
    }

    pub(package) const fn is_number(self: &Self) bool {
        return switch self {
            Num(_) => true,
            _ => false,
        };
    }

    pub(package) const fn is_string(self: &Self) bool {
        return switch self {
            Str(_) => true,
            _ => false,
        };
    }

    pub(package) const fn is_array(self: &Self) bool {
        return switch self {
            Arr(_) => true,
            _ => false,
        };
    }

    pub(package) const fn is_object(self: &Self) bool {
        return switch self {
            Obj(_) => true,
            _ => false,
        };
    }

    pub(package) const fn get_bool(self: &Self) bool {
        return switch self {
            Bool(b) => *b,
            _ => panic("JSON::get_bool called on a non-boolean type"),
        };
    }

    pub(package) const fn get_number(self: &Self) f64 {
        return switch self {
            Num(n) => *n,
            _ => panic("JSON::get_number called on a non-number type"),
        };
    }

    pub(package) const fn get_i64(self: &Self) i64 {
        let n = self.get_number();
        if !in_i64_range(n) {
            panic("JSON::get_i64 called on a number outside the i64 range");
        }
        return n as i64;
    }

    pub(package) const fn get_str(self: &Self) str {
        return switch self {
            Str(s) => s.as_str(),
            _ => panic("JSON::get_str called on a non-string type"),
        };
    }

    pub(package) const fn at(self: &Self, index: usize) &JSON {
        return switch self {
            Arr(a) => a.at(index),
            _ => panic("JSON::at on a non array-type"),
        };
    }

    pub(package) const fn at_key(self: &Self, key: str) &JSON {
        return switch self.value(key) {
            Some(v) => v,
            None => panic("JSON::at_key called with a missing key or on a non object-type"),
        };
    }

    pub(package) const fn value(self: &Self, key: str) Option<&JSON> {
        if let Obj(o) = self {
            for i in 0..o.len() {
                if o.at(i).key.as_str() == key {
                    return Some(&o.at(i).value);
                }
            }
        }
        return None;
    }

    pub(package) const fn contains_key(self: &Self, key: str) bool {
        return self.value(key).is_some();
    }

    pub(package) const fn value_i64(self: &Self, key: str, dflt: i64) i64 {
        if let Some(v) = self.value(key) {
            if let Num(n) = v {
                if in_i64_range(*n) {
                    return (*n) as i64;
                }
            }
        }
        return dflt;
    }

    pub(package) const fn value_bool(self: &Self, key: str) bool {
        if let Some(v) = self.value(key) {
            if let Bool(b) = v {
                return *b;
            }
        }
        return false;
    }

    pub(package) const fn value_str(self: &Self, key: str) str {
        if let Some(v) = self.value(key) {
            if let Str(s) = v {
                return s.as_str();
            }
        }
        return "";
    }

    pub(package) const fn size(self: &Self) usize {
        return switch self {
            Arr(a) => a.len(),
            Obj(o) => o.len(),
            _ => panic("JSON::size called on non-array or non-object type"),
        };
    }

    pub(package) fn push_back(self: &mut Self, value: JSON) {
        if !self.is_array() {
            *self = JSON::array();
        }
        self.items_mut().push(value);
    }

    pub(package) fn emplace(self: &mut Self, key: str, value: JSON) {
        if !self.is_object() {
            *self = JSON::object();
        }
        let o = self.members_mut();
        for i in 0..o.len() {
            if o.at(i).key.as_str() == key {
                o[i].value = value;
                return;
            }
        }
        o.push(JSONPair { key: String::from_str(key), value: value });
    }

    pub(package) fn reserve(self: &mut Self, size: usize) {
        switch self {
            Arr(a) => a.reserve(size),
            Obj(o) => o.reserve(size),
            _ => panic("JSON::reserve called on non-array and non-object type"),
        }
    }

    const fn items_mut(self: &mut Self) &mut Vector<JSON> {
        return switch self {
            Arr(a) => a,
            _ => panic("JSON::items_mut called on a non-array type"),
        };
    }

    const fn members_mut(self: &mut Self) &mut Vector<JSONPair> {
        return switch self {
            Obj(o) => o,
            _ => panic("JSON::members_mut called on a non-object type"),
        };
    }

    const fn count(self: &Self) usize {
        return switch self {
            Arr(a) => a.len(),
            Obj(o) => o.len(),
            _ => 0,
        };
    }

    pub(package) fn dump(self: &Self) String {
        let mut out = String::with_capacity(256);
        self.dump_into(&mut out);
        return out;
    }

    pub(package) fn dump_into(self: &Self, out: &mut String) {
        switch self {
            Null => out.push_str("null"),
            Bool(true) => out.push_str("true"),
            Bool(false) => out.push_str("false"),
            Num(n) => dump_number(*n, out),
            Str(s) => dump_escaped(s.as_str(), out),
            Arr(a) => {
                out.push_byte(b'[');
                for i in 0..a.len() {
                    if i > 0 {
                        out.push_byte(b',');
                    }
                    a.at(i).dump_into(out);
                }
                out.push_byte(b']');
            },
            Obj(o) => {
                out.push_byte(b'{');
                for i in 0..o.len() {
                    if i > 0 {
                        out.push_byte(b',');
                    }
                    dump_escaped(&o.at(i).key, out);
                    out.push_byte(b':');
                    o.at(i).value.dump_into(out);
                }
                out.push_byte(b'}');
            },
        }
    }
}

extend JSON as Clone {
    pub fn clone(self: &Self) JSON {
        return switch self {
            Arr(a) => Arr(a.clone()),
            Obj(o) => Obj(o.clone()),
            Str(s) => Str(s.clone()),
            Num(n) => Num(*n),
            Bool(b) => Bool(*b),
            Null => JSON::Null,
        };
    }
}

extend JSON as Default {
    pub fn default() JSON {
        return Null;
    }
}

const fn in_i64_range(n: f64) bool {
    return n >= -9223372036854775808.0 && n < 9223372036854775808.0;
}

fn dump_number(n: f64, out: &mut String) {
    if n != n || n > 1.7976931348623157e308 || n < -1.7976931348623157e308 {
        out.push_str("null");
        return;
    }
    if n >= -9007199254740992.0 && n <= 9007199254740992.0 {
        let i = n as i64;
        if i as f64 == n {
            out.push_i64(i);
            return;
        }
    }
    out.push_f64(n);
}

pub(package) fn dump_escaped(s: str, out: &mut String) {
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
            out.push_byte("0123456789abcdef"[(b >> 4) as usize]);
            out.push_byte("0123456789abcdef"[(b & 15) as usize]);
        } else {
            out.push_byte(b);
        }
    }
    out.push_byte(b'"');
}

const SWAR_LO: u64 = 0x0101010101010101;
const SWAR_HI: u64 = 0x8080808080808080;

const fn has_zero_byte(v: u64) bool {
    return (v.wrapping_sub(SWAR_LO) & ~v & SWAR_HI) != 0;
}

const fn find_string_stop(s: str, from: usize, to: usize) usize {
    let quote_mask = SWAR_LO * 0x22;
    let slash_mask = SWAR_LO * 0x5C;
    let ctrl_mask = SWAR_LO * 0x20;
    let base = s.ptr() as usize;
    let mut p = from;
    while to - p >= 8 {
        let mut chunk: u64 = 0;
        unsafe cstring::memcpy((&mut chunk) as *mut u64, (base + p) as *const void, 8);
        let has_ctrl = (chunk.wrapping_sub(ctrl_mask) & ~chunk & SWAR_HI) != 0;
        if has_zero_byte(chunk ^ quote_mask) || has_zero_byte(chunk ^ slash_mask) || has_ctrl {
            break;
        }
        p += 8;
    }
    while p < to {
        let c = s[p];
        if c == b'"' || c == b'\\' || c <= 0x1F {
            break;
        }
        p += 1;
    }
    return p;
}

const fn is_number_byte(b: u8) bool {
    return b >= b'0' && b <= b'9' || b == b'e' || b == b'E' || b == b'-' || b == b'+' || b == b'.';
}

const fn is_ws(b: u8) bool {
    return b == b' ' || b == b'\t' || b == b'\r' || b == b'\n';
}

// Active open container frame on `JSONParser`'s explicit non-recursive stack.
struct OpenFrame {
    pub(package) val: JSON,
    pub(package) key: String,
    pub(package) has_key: bool,
}

// Iterative JSON parser state machine bounded by `MAX_NESTING_DEPTH`; populates `err` on first syntax error.
struct JSONParser<'a> {
    pub(package) src: str<'a>,
    pub(package) stack: Vector<OpenFrame>,
    pub(package) root: JSON,
    pub(package) pending_key: String,
    pub(package) candidate_key: String,
    pub(package) candidate_key_set: bool,
    pub(package) pending_key_set: bool,
    pub(package) comma_detected: bool,
    pub(package) found_data: bool,
    pub(package) err: String,
}

extend JSONParser {
    fn fail(self: &mut Self, msg: str) {
        if self.err.len() == 0 {
            self.err.push_str(msg);
        }
    }

    const fn fail_s(self: &mut Self, msg: String) {
        if self.err.len() == 0 {
            self.err = msg;
        }
    }

    fn take_err(self: &mut Self) String {
        let e = replace(&mut self.err, String::new());
        return e;
    }

    fn unexpected(self: &mut Self, c: u8) {
        if c == 0 {
            self.fail("Unexpected character '\\0'");
            return;
        }
        let mut m = String::from_str("Unexpected character '");
        m.push_byte(c);
        m.push_byte(b'\'');
        self.fail_s(m);
    }

    fn eof_junk(self: &mut Self, c: u8) {
        if c == 0 {
            self.fail("Unexpected null byte after JSON end");
            return;
        }
        let mut m = String::from_str("Unexpected character '");
        m.push_byte(c);
        m.push_str("' after JSON end");
        self.fail_s(m);
    }

    const fn top(self: &Self) &JSON {
        return &self.stack.at(self.stack.len() - 1).val;
    }

    const fn top_mut(self: &mut Self) &mut JSON {
        let idx = self.stack.len() - 1;
        return &mut self.stack.index_mut(idx).val;
    }

    fn set_object_value(self: &mut Self, json: JSON) bool {
        if !self.comma_detected && self.top().count() != 0 {
            self.fail("Missing ',' between object members");
            return false;
        }
        if !self.pending_key_set {
            self.fail("Expected a key before adding an inner value");
            return false;
        }
        let k = replace(&mut self.pending_key, String::new());
        self.candidate_key.clear();
        self.top_mut().members_mut().push(JSONPair { key: k, value: json });
        self.pending_key_set = false;
        self.comma_detected = false;
        return true;
    }

    fn add_value(self: &mut Self, json: JSON) bool {
        if self.top().is_object() {
            return self.set_object_value(json);
        }
        return self.set_array_value(json);
    }

    fn set_array_value(self: &mut Self, json: JSON) bool {
        if !self.comma_detected && self.top().count() != 0 {
            self.fail("Missing ',' between array members");
            return false;
        }
        self.top_mut().items_mut().push(json);
        self.comma_detected = false;
        return true;
    }

    fn open_child(self: &mut Self, child: JSON) bool {
        if self.top().is_object() {
            if !self.comma_detected && self.top().count() != 0 {
                self.fail("Missing ',' between object members");
                return false;
            }
            if !self.pending_key_set {
                self.fail("Expected a key before adding an inner value");
                return false;
            }
            let k = replace(&mut self.pending_key, String::new());
            self.candidate_key.clear();
            self.pending_key_set = false;
            self.comma_detected = false;
            self.stack.push(OpenFrame { val: child, key: k, has_key: true });
            return true;
        }
        if !self.comma_detected && self.top().count() != 0 {
            self.fail("Missing ',' between array members");
            return false;
        }
        self.comma_detected = false;
        self.stack.push(OpenFrame { val: child, key: String::new(), has_key: false });
        return true;
    }

    fn close_top(self: &mut Self) bool {
        let mut frame = self.stack.pop().unwrap();
        let val = replace(&mut frame.val, JSON::Null);
        if self.stack.len() == 0 {
            self.root = val;
            return true;
        }
        if frame.has_key {
            let key = replace(&mut frame.key, String::new());
            self.top_mut().members_mut().push(JSONPair { key: key, value: val });
        } else {
            self.top_mut().items_mut().push(val);
        }
        return false;
    }

    fn parse_raw_string(self: &mut Self, from: usize, to: usize) String {
        let mut out = String::with_capacity(to - from);
        let base = self.src.ptr() as usize;
        let mut p = from;
        while p < to {
            let hit = unsafe cstring::memchr((base + p) as *const void, 92, to - p);
            let mut stop = to;
            if hit != null {
                stop = hit as usize - base;
            }
            if stop > p {
                out.push_str(self.src.slice(p, stop));
            }
            p = stop;
            if p >= to {
                break;
            }
            p += 1;
            if p >= to {
                self.fail("Unterminated escape sequence");
                return out;
            }
            let e = self.src[p];
            if e == b'"' || e == b'\\' || e == b'/' {
                out.push_byte(e);
                p += 1;
            } else if e == b'b' {
                out.push_byte(8);
                p += 1;
            } else if e == b'f' {
                out.push_byte(12);
                p += 1;
            } else if e == b'n' {
                out.push_byte(b'\n');
                p += 1;
            } else if e == b'r' {
                out.push_byte(b'\r');
                p += 1;
            } else if e == b't' {
                out.push_byte(b'\t');
                p += 1;
            } else if e == b'u' {
                p += 1;
                if to - p < 4 {
                    self.fail("Incomplete unicode escape");
                    return out;
                }
                let first = self.parse_hex4(p);
                p += 4;
                if self.err.len() != 0 {
                    return out;
                }
                let mut code = first;
                if first >= 0xD800 && first <= 0xDBFF {
                    if to - p < 6 {
                        self.fail("Unexpected end of input: missing low surrogate after high surrogate (\\uXXXX)");
                        return out;
                    }
                    if self.src[p] != b'\\' || self.src[p + 1] != b'u' {
                        self.fail_s(format("Expected '\\u' after high surrogate, found '{}'", self.src.slice(p, p + 2)));
                        return out;
                    }
                    p += 2;
                    let second = self.parse_hex4(p);
                    p += 4;
                    if self.err.len() != 0 {
                        return out;
                    }
                    if second < 0xDC00 || second > 0xDFFF {
                        self.fail_s(
                            format(
                                "Invalid low surrogate: expected value in range \\uDC00..\\uDFFF, got \\u{:04X}",
                                second,
                            ),
                        );
                        return out;
                    }
                    code = 0x10000 + (first - 0xD800 << 10 | second - 0xDC00);
                } else if first >= 0xDC00 && first <= 0xDFFF {
                    self.fail_s(format("Unexpected low surrogate \\u{:04X} without preceding high surrogate", first));
                    return out;
                }
                out.push(code);
            } else {
                self.fail("Invalid escape sequence");
                return out;
            }
        }
        return out;
    }

    fn parse_hex4(self: &mut Self, at: usize) u32 {
        let mut code: u32 = 0;
        for k in 0..4 as usize {
            let h = text::hex_val(self.src[at + k]);
            if h < 0 {
                self.fail("Invalid hex digit in \\uXXXX");
                return 0;
            }
            code = code << 4 | h as u32;
        }
        return code;
    }

    fn parse_number(self: &mut Self, from: usize, to: usize) f64 {
        let mut p = from;
        if self.src[p] == b'-' {
            p += 1;
        }
        if p == to {
            self.fail("Invalid number: digit expected after '-'");
            return 0.0;
        }
        let b0 = self.src[p];
        if b0 == b'0' {
            p += 1;
            if p < to && self.src[p] >= b'0' && self.src[p] <= b'9' {
                self.fail("Invalid number: Leading zeros are not allowed");
                return 0.0;
            }
        } else if b0 >= b'1' && b0 <= b'9' {
            while p < to && self.src[p] >= b'0' && self.src[p] <= b'9' {
                p += 1;
            }
        } else {
            self.fail("Invalid number: digit expected after '-'");
            return 0.0;
        }
        if p < to && self.src[p] == b'.' {
            p += 1;
            if p == to || self.src[p] < b'0' || self.src[p] > b'9' {
                self.fail("Invalid number: digit expected after '.'");
                return 0.0;
            }
            while p < to && self.src[p] >= b'0' && self.src[p] <= b'9' {
                p += 1;
            }
        }
        if p < to && (self.src[p] == b'e' || self.src[p] == b'E') {
            p += 1;
            if p < to && (self.src[p] == b'+' || self.src[p] == b'-') {
                p += 1;
            }
            if p == to || self.src[p] < b'0' || self.src[p] > b'9' {
                self.fail("Invalid number: digit expected after exponent");
                return 0.0;
            }
            while p < to && self.src[p] >= b'0' && self.src[p] <= b'9' {
                p += 1;
            }
        }
        if p != to {
            self.fail("Invalid character in number");
            return 0.0;
        }
        return self.src.slice(from, to).parse_f64().unwrap();
    }

    // Iteratively tokenize and construct the JSON DOM for `self.src` using `self.stack`, enforcing
    // `MAX_NESTING_DEPTH` and strict separator rules; returns the byte offset consumed (or error site).
    fn parse_buffer(self: &mut Self) usize {
        let n = self.src.len();
        let mut i: usize = 0;
        while i < n {
            if self.err.len() != 0 {
                return i;
            }
            let c = self.src[i];
            if is_ws(c) {} else if c == b'{' {
                if self.stack.len() >= MAX_NESTING_DEPTH {
                    self.fail("Nesting depth limit exceeded");
                    return i;
                }
                let child = JSON::Obj(Vector::<JSONPair>::with_capacity(8));
                if self.top().is_object() || self.top().is_array() {
                    if !self.open_child(child) {
                        return i;
                    }
                } else if self.stack.len() == 1 {
                    *self.top_mut() = child;
                }
                self.found_data = true;
            } else if c == b'}' {
                if self.top().is_object() {
                    if self.pending_key_set {
                        self.fail_s(format("Missing value for key '{}' in object", self.pending_key.as_str()));
                        return i;
                    }
                    if self.candidate_key_set {
                        self.fail("Missing a colon after a key");
                        return i;
                    }
                    if self.comma_detected && self.top().count() != 0 {
                        self.fail("Trailing ',' before closing '}'");
                        return i;
                    }
                    if self.close_top() {
                        return i + 1;
                    }
                } else if self.top().is_array() {
                    self.fail("Expected ']' but found '}'");
                    return i;
                } else {
                    self.fail("Unexpected '}'");
                    return i;
                }
                self.found_data = true;
            } else if c == b'[' {
                if self.stack.len() >= MAX_NESTING_DEPTH {
                    self.fail("Nesting depth limit exceeded");
                    return i;
                }
                if self.top().is_object() || self.top().is_array() {
                    if !self.open_child(JSON::Arr(Vector::<JSON>::with_capacity(8))) {
                        return i;
                    }
                } else if self.stack.len() == 1 {
                    let mut cap: usize = 16;
                    if n / 512 > cap {
                        cap = n / 512;
                    }
                    *self.top_mut() = Arr(Vector::<JSON>::with_capacity(cap));
                }
                self.found_data = true;
            } else if c == b']' {
                if self.top().is_array() {
                    if self.comma_detected && self.top().count() != 0 {
                        self.fail("Trailing ',' before closing ']'");
                        return i;
                    }
                    if self.close_top() {
                        return i + 1;
                    }
                } else if self.top().is_object() {
                    self.fail("Expected '}' but found ']'");
                    return i;
                } else {
                    self.fail("Unexpected ']'");
                    return i;
                }
                self.found_data = true;
            } else if c == b':' {
                if self.top().is_array() {
                    self.fail("Unexpected ':' in an array, did you mean ','?");
                    return i;
                }
                if !self.candidate_key_set {
                    self.fail("Expected a string key before ':'");
                    return i;
                }
                self.pending_key = replace(&mut self.candidate_key, String::new());
                self.pending_key_set = true;
                self.candidate_key_set = false;
                self.found_data = true;
            } else if c == b',' {
                if self.pending_key_set {
                    self.fail_s(format("Missing value for key '{}' in object", self.pending_key.as_str()));
                    return i;
                }
                if self.candidate_key_set {
                    self.fail("Missing a colon after a key");
                    return i;
                }
                if self.comma_detected {
                    self.fail("Duplicate ','");
                    return i;
                }
                if self.top().count() == 0 {
                    self.fail("Unexpected ','");
                    return i;
                }
                self.comma_detected = true;
                self.found_data = true;
            } else if c == b'"' {
                let mut q = i + 1;
                let mut needs_decode = false;
                let mut done = false;
                while q < n {
                    q = find_string_stop(self.src, q, n);
                    if q >= n {
                        break;
                    }
                    let cq = self.src[q];
                    if cq == b'"' {
                        let mut text = String::new();
                        if needs_decode {
                            text = self.parse_raw_string(i + 1, q);
                            if self.err.len() != 0 {
                                return i;
                            }
                        } else {
                            text = String::from_str(self.src.slice(i + 1, q));
                        }
                        self.found_data = true;
                        if self.top().is_object() {
                            if !self.pending_key_set {
                                if !self.candidate_key_set {
                                    self.candidate_key = text;
                                    self.candidate_key_set = true;
                                } else {
                                    self.fail("Missing a colon after a key");
                                    return i;
                                }
                            } else {
                                let _ = self.set_object_value(JSON::string(text));
                            }
                        } else if self.top().is_array() {
                            let _ = self.set_array_value(JSON::string(text));
                        } else if self.stack.len() == 1 {
                            self.root = JSON::string(text);
                            let _ = self.stack.pop();
                            return q + 1;
                        }

                        i = q;
                        done = true;
                        break;
                    }
                    if cq <= 0x1F {
                        self.fail("Control character in string");
                        return i;
                    }
                    if cq == b'\\' {
                        needs_decode = true;
                        if q + 1 < n {
                            q += 2;
                        } else {
                            q += 1;
                        }
                        continue;
                    }
                    q += 1;
                }
                if !done {
                    self.fail("Unterminated string");
                    return i;
                }
            } else if c == b'-' || c >= b'0' && c <= b'9' {
                if self.top().is_object() && !self.pending_key_set {
                    self.fail("Expected a key before adding a number");
                    return i;
                }
                let mut q = i + 1;
                while q < n && is_number_byte(self.src[q]) {
                    q += 1;
                }
                let num = self.parse_number(i, q);
                if self.err.len() != 0 {
                    return i;
                }
                self.found_data = true;
                if self.top().is_object() || self.top().is_array() {
                    let _ = self.add_value(JSON::Num(num));
                } else if self.stack.len() == 1 {
                    self.root = Num(num);
                    let _ = self.stack.pop();
                    return q;
                }
                i = q - 1;
            } else if c == b't' || c == b'f' || c == b'n' {
                if self.top().is_object() && !self.pending_key_set {
                    self.fail("Expected a key before adding a boolean or null value");
                    return i;
                }
                let mut lit = "null";
                if c == b't' {
                    lit = "true";
                } else if c == b'f' {
                    lit = "false";
                }
                if i + lit.len() > n {
                    self.unexpected(self.src[n - 1]);
                    return i;
                }
                for k in 0..lit.len() {
                    if self.src[i + k] != lit[k] {
                        self.unexpected(self.src[i + k]);
                        return i;
                    }
                }
                let mut val = JSON::default();
                if c == b't' {
                    val = Bool(true);
                } else if c == b'f' {
                    val = Bool(false);
                }
                self.found_data = true;
                if self.top().is_object() || self.top().is_array() {
                    let _ = self.add_value(val);
                } else if self.stack.len() == 1 {
                    self.root = val;
                    let _ = self.stack.pop();
                    return i + lit.len();
                }
                i += lit.len() - 1;
            } else {
                self.unexpected(c);
                return i;
            }
            i += 1;
        }
        return i;
    }
}

pub(package) fn parse(src: str) Result<JSON, String> {
    let mut p = JSONParser {
        src: src,
        stack: Vector::<OpenFrame>::new(),
        root: JSON::default(),
        pending_key: String::new(),
        candidate_key: String::new(),
        candidate_key_set: false,
        pending_key_set: false,
        comma_detected: false,
        found_data: false,
        err: String::new(),
    };
    p.stack.push(OpenFrame { val: JSON::default(), key: String::new(), has_key: false });
    let consumed = p.parse_buffer();
    if p.err.len() != 0 {
        return Err(p.take_err());
    }
    if !p.found_data {
        return Err(String::from_str("Empty input is not valid JSON"));
    }
    if p.stack.len() != 0 {
        if p.top().is_object() {
            return Err(String::from_str("Missing closing '}' for object"));
        }
        if p.top().is_array() {
            return Err(String::from_str("Missing closing ']' for array"));
        }
    }
    let mut tail = consumed;
    while tail < src.len() && is_ws(src[tail]) {
        tail += 1;
    }
    if tail < src.len() {
        p.eof_junk(src[tail]);
        return Err(p.take_err());
    }
    return Ok(replace(&mut p.root, JSON::Null));
}
