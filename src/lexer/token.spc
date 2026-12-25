// Packed 64-bit tokens (bits 0..32 start offset, 32..56 byte length, 56..64 `TokenType`),
// half-open byte `Span`s indexing the source buffer, and shared literal decoders.
// Invariants: every lexeme is at most `TOKEN_MAX_LEN` (< 2^24) bytes and `TokenType` fits in 8 bits.
import lexer::token_type as *;
import utils::persist as *;

// Bootstrap constraint: the release compiler checks `Copy` bounds against written conformances.
@derive(Copy)
pub(package) struct Span {
    pub(package) start: u32,
    pub(package) end: u32,
}

extend Span as PlainPersist {}

extend Span {
    pub(package) const fn new(start: u32, end: u32) Span {
        return Span { start: start, end: end };
    }

    pub(package) const fn empty() Span {
        return Span { start: 0, end: 0 };
    }
}

pub(package) type Token = u64;

/// Maximum lexeme byte length encodable in a `Token`'s 24-bit length field.
pub(package) const TOKEN_MAX_LEN: usize = 0xFFFFFF;

extend Token {
    /// Pack `(kind, start, len)` into a `Token`. Caller must enforce `len <= TOKEN_MAX_LEN`;
    /// larger values bleed into the `kind` bits because `new` does not mask `len`.
    pub(package) const fn new(kind: TokenType, start: u32, len: u32) Token {
        return start as u64 | len as u64 << 32 | kind as u64 << 56;
    }

    pub(package) const fn start(self: Self) u32 {
        return self as u32;
    }

    pub(package) const fn len(self: Self) u32 {
        return (self >> 32 & 0xFFFFFF) as u32;
    }

    pub(package) const fn end(self: Self) u32 {
        return self.start() + self.len();
    }

    pub(package) const fn kind(self: Self) TokenType {
        return (self >> 56) as TokenType;
    }

    pub(package) const fn span(self: Self) Span {
        return Span::new(self.start(), self.end());
    }
}

/// Decode the scalar value of a `'x'` or `b'x'` literal at `sp` in `src`. Shared across
/// typecheck, pattern analysis, lowering, and CTFE; returns `None` if malformed.
pub(package) const fn char_literal_value(src: str, sp: Span) Option<i64> {
    if sp.end < sp.start + 3 || sp.end as usize > src.len() {
        return None;
    }
    let mut i = sp.start as usize + 1;
    if src[sp.start as usize] == b'b' {
        i += 1;
    }
    let end = sp.end as usize - 1;
    if i >= end {
        return None;
    }
    let b = src[i];
    if b != b'\\' {
        let mut n: usize = 4;
        let mut v = (b & 0x07u8) as i64;
        if b < 0x80u8 {
            n = 1;
            v = b;
        } else if b < 0xE0u8 {
            n = 2;
            v = b & 0x1Fu8;
        } else if b < 0xF0u8 {
            n = 3;
            v = b & 0x0Fu8;
        }
        if i + n != end {
            return None;
        }
        for k in i + 1..end {
            v = v << 6 | (src[k] & 0x3Fu8) as i64;
        }
        return Some(v);
    }
    if i + 1 >= end {
        return None;
    }
    let e = src[i + 1];
    let mut from = i + 2;
    let mut to = end;
    if e == b'x' {
        if to != from + 2 {
            return None;
        }
    } else if e == b'u' {
        if to < from + 3 || src[from] != b'{' || src[to - 1] != b'}' {
            return None;
        }
        from += 1;
        to -= 1;
    } else {
        if from != end {
            return None;
        }
        if e == b'n' {
            return Some(10);
        }
        if e == b'r' {
            return Some(13);
        }
        if e == b't' {
            return Some(9);
        }
        if e == b'0' {
            return Some(0);
        }
        if e == b'\\' || e == b'\'' || e == b'"' {
            return Some(e);
        }
        return None;
    }
    let mut v: i64 = 0;
    for k in from..to {
        let c = src[k];
        let mut d: i64 = 16;
        if c >= b'0' && c <= b'9' {
            d = c - b'0';
        } else if c >= b'a' && c <= b'f' {
            d = (c - b'a') as i64 + 10;
        } else if c >= b'A' && c <= b'F' {
            d = (c - b'A') as i64 + 10;
        }
        if d == 16 {
            return None;
        }
        v = v << 4 | d;
    }
    return Some(v);
}

const fn hexv(b: u8) u32 {
    if b >= 48 && b <= 57 {
        return b - 48;
    }
    if b >= 97 && b <= 102 {
        return b - 97 + 10;
    }
    if b >= 65 && b <= 70 {
        return b - 65 + 10;
    }
    return 0;
}

fn push_utf8(cp: u32, dst: &mut String) {
    if cp < 0x80 {
        dst.push_byte(cp as u8);
    } else if cp < 0x800 {
        dst.push_byte((0xC0 | cp >> 6) as u8);
        dst.push_byte((0x80 | cp & 0x3F) as u8);
    } else if cp < 0x10000 {
        dst.push_byte((0xE0 | cp >> 12) as u8);
        dst.push_byte((0x80 | cp >> 6 & 0x3F) as u8);
        dst.push_byte((0x80 | cp & 0x3F) as u8);
    } else {
        dst.push_byte((0xF0 | cp >> 18) as u8);
        dst.push_byte((0x80 | cp >> 12 & 0x3F) as u8);
        dst.push_byte((0x80 | cp >> 6 & 0x3F) as u8);
        dst.push_byte((0x80 | cp & 0x3F) as u8);
    }
}

pub(package) fn str_decode(raw: str, dst: &mut String) {
    let mut i: usize = 0;
    while i < raw.len() {
        let b = raw.byte_at(i);
        if b != 92 || i + 1 >= raw.len() {
            dst.push_byte(b);
            i += 1;
            continue;
        }
        let e = raw.byte_at(i + 1);
        i += 2;
        if e == b'n' {
            dst.push_byte(10);
        } else if e == b'r' {
            dst.push_byte(13);
        } else if e == b't' {
            dst.push_byte(9);
        } else if e == b'0' {
            dst.push_byte(0);
        } else if e == b'x' && i + 1 < raw.len() {
            dst.push_byte((hexv(raw.byte_at(i)) << 4 | hexv(raw.byte_at(i + 1))) as u8);
            i += 2;
        } else if e == b'u' && i < raw.len() && raw.byte_at(i) == b'{' {
            i += 1;
            let mut cp: u32 = 0;
            while i < raw.len() && raw.byte_at(i) != b'}' {
                cp = cp << 4 | hexv(raw.byte_at(i));
                i += 1;
            }
            if i < raw.len() {
                i += 1;
            }
            push_utf8(cp, dst);
        } else {
            dst.push_byte(e);
        }
    }
}

/// Decode a `CK_STR` literal (`raw` = token text, `form` = `TokenType | seg << 8`) onto `out`,
/// using `tmp` as scratch to collapse doubled braces in format segments.
pub(package) fn str_const_bytes(raw: str, form: i64, tmp: &mut String, out: &mut String) {
    let tk = form & 255;
    let seg = (form & 256) != 0;
    let mut r = raw;
    if tk == TokenType::ByteStringLiteral as i64 && r.len() >= 1 && r.byte_at(0) == b'b' {
        r = r.slice(1, r.len());
    }
    if r.len() >= 2 && r.byte_at(0) == 34 && r.byte_at(r.len() - 1) == 34 {
        r = r.slice(1, r.len() - 1);
    } else if r.len() >= 5 && r.byte_at(0) == b'M' && r.byte_at(r.len() - 1) == 34 {
        let mut q: usize = 1;
        while q < r.len() && r.byte_at(q) != 34 {
            q += 1;
        }
        let n = r.len();
        if q + 4 <= n && mt_pair(r.byte_at(q + 1), r.byte_at(n - 2)) {
            r = r.slice(q + 2, n - 2);
        }
    }
    if seg && (tk == TokenType::StringLiteral as i64 || tk == TokenType::RawStringLiteral as i64) {
        tmp.truncate(0);
        let mut i: usize = 0;
        while i < r.len() {
            let c = r.byte_at(i);
            tmp.push_byte(c);
            if (c == 123 || c == 125) && i + 1 < r.len() && r.byte_at(i + 1) == c {
                i += 2;
            } else {
                i += 1;
            }
        }
        r = tmp.as_str();
    }
    if tk == TokenType::StringLiteral as i64 || tk == TokenType::ByteStringLiteral as i64 {
        str_decode(r, out);
    } else {
        out.push_str(r);
    }
}

const fn mt_pair(o: u8, c: u8) bool {
    return o == b'(' && c == b')' || o == b'[' && c == b']' || o == b'{' && c == b'}';
}
