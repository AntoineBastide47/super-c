// Text position mapping and URI conversion for the LSP. The compiler speaks byte offsets; LSP positions
// are (line, character) with character counted in UTF-16 code units (1 unit per BMP scalar, 2 per 4-byte
// astral scalar).

/// True for a byte of an identifier: an ASCII letter, digit or '_'.
pub(package) const fn ident_byte(b: u8) bool {
    return b == b'_' || b >= b'a' && b <= b'z' || b >= b'A' && b <= b'Z' || b >= b'0' && b <= b'9';
}

/// An LSP position: 0-based line, `character` counted in UTF-16 code units (not bytes).
pub(package) struct Pos {
    pub(package) line: u32,
    pub(package) character: u32,
}

/// Byte offset of each line start (line 0 starts at 0; a new line after every '\n', '\r\n', or lone '\r').
pub(package) fn line_starts(src: str) Vector<u32>
    panics if true
    ensures |r| r.view().len() >= 1
{
    let mut ls = Vector::<u32>::new();
    ls.push(0);
    for i in 0..src.len()
        invariant ls.view().len() >= 1
    {
        if src[i] == b'\n' || src[i] == b'\r' && (i + 1 == src.len() || src[i + 1] != b'\n') {
            ls.push((i + 1) as u32);
        }
    }
    return ls;
}

/// UTF-16 code units in src[start..end] (clamped to the source).
pub(package) const fn utf16_len(src: str, start: u32, end: u32) u32 {
    let mut e = end as usize;
    if e > src.len() {
        e = src.len();
    }
    let mut n: u32 = 0;
    let mut i = start as usize;
    while i < e {
        let b = src[i];
        if b < 0x80 {
            n += 1;
            i += 1;
        } else if b < 0xC0 {
            // Stray continuation byte: zero width.
            i += 1;
        } else if b < 0xE0 {
            n += 1;
            i += 2;
        } else if b < 0xF0 {
            n += 1;
            i += 3;
        } else {
            // Astral plane: one UTF-16 surrogate pair.
            n += 2;
            i += 4;
        }
    }
    return n;
}

/// Byte offset -> LSP position (clamped to the source end).
pub(package) const fn offset_to_pos(src: str, ls: &Vector<u32>, off: u32) Pos {
    let mut o = off;
    if o as usize > src.len() {
        o = src.len() as u32;
    }
    // Largest line start <= o; ls is never empty because line 0 is always pushed.
    let mut lo: usize = 0;
    let mut hi = ls.len();
    while hi - lo > 1 {
        let mid = lo + (hi - lo) / 2;
        if *ls.at(mid) <= o {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    return Pos { line: lo as u32, character: utf16_len(src, *ls.at(lo), o) };
}

/// LSP position -> byte offset. Clamps: an out-of-range line maps to the last line start, an
/// out-of-range character to the line end. A character landing inside a surrogate pair stops before it.
pub(package) const fn pos_to_offset(src: str, ls: &Vector<u32>, line: u32, character: u32) u32 {
    let mut li = line as usize;
    if li >= ls.len() {
        li = ls.len() - 1;
    }
    let mut i = (*ls.at(li)) as usize;
    let mut left = character;
    while left > 0 && i < src.len() {
        let b = src[i];
        if b == b'\n' || b == b'\r' {
            break;
        }
        if b < 0x80 {
            i += 1;
            left -= 1;
        } else if b < 0xC0 {
            i += 1;
        } else if b < 0xE0 {
            i += 2;
            left -= 1;
        } else if b < 0xF0 {
            i += 3;
            left -= 1;
        } else {
            if left < 2 {
                break;
            }
            i += 4;
            left -= 2;
        }
    }
    if i > src.len() {
        i = src.len();
    }
    return i as u32;
}

/// LSP position -> byte offset without allocating a line-starts table. Matches `line_starts` +
/// `pos_to_offset` on every line ending (`\n`, `\r\n`, lone `\r`) and UTF-16 clamping rule.
pub(package) const fn pos_to_offset_direct(src: str, line: u32, character: u32) u32 {
    let mut cur_line: u32 = 0;
    let mut i: usize = 0;
    let mut line_start: usize = 0;
    while cur_line < line && i < src.len() {
        let b = src[i];
        if b == b'\n' {
            cur_line += 1;
            i += 1;
            line_start = i;
        } else if b == b'\r' {
            cur_line += 1;
            if i + 1 < src.len() && src[i + 1] == b'\n' {
                i += 2;
            } else {
                i += 1;
            }
            line_start = i;
        } else {
            i += 1;
        }
    }
    i = line_start;
    let mut left = character;
    while left > 0 && i < src.len() {
        let b = src[i];
        if b == b'\n' || b == b'\r' {
            break;
        }
        if b < 0x80 {
            i += 1;
            left -= 1;
        } else if b < 0xC0 {
            i += 1;
        } else if b < 0xE0 {
            i += 2;
            left -= 1;
        } else if b < 0xF0 {
            i += 3;
            left -= 1;
        } else {
            if left < 2 {
                break;
            }
            i += 4;
            left -= 2;
        }
    }
    if i > src.len() {
        i = src.len();
    }
    return i as u32;
}

/// `b` with an ASCII upper-case letter made lower-case.
pub(package) const fn ascii_lower(b: u8) u8 {
    if b >= b'A' && b <= b'Z' {
        return b + 32;
    }
    return b;
}

/// True when `needle` occurs at byte `at` of `hay`, ASCII case ignored. Requires
/// `at + needle.len() <= hay.len()`.
pub(package) const fn ci_at(hay: str, at: usize, needle: str) bool {
    for k in 0..needle.len() {
        if ascii_lower(hay[at + k]) != ascii_lower(needle[k]) {
            return false;
        }
    }
    return true;
}

/// The value of hex digit `b`, or -1.
pub(package) const fn hex_val(b: u8) i32 {
    if b >= b'0' && b <= b'9' {
        return b - b'0';
    }
    if b >= b'a' && b <= b'f' {
        return (b - b'a') as i32 + 10;
    }
    if b >= b'A' && b <= b'F' {
        return (b - b'A') as i32 + 10;
    }
    return -1;
}

const fn is_drive_letter(b: u8) bool {
    return b >= b'a' && b <= b'z' || b >= b'A' && b <= b'Z';
}

/// file:// URI -> filesystem path (strips the scheme + authority, percent-decodes). Both Windows drive
/// spellings are accepted: the well-formed `file:///C:/x` (and its `file:///C%3A/x` encoding, which is
/// what editors send) and the `file://C:/x` shape, whose drive letter sits where the authority goes.
pub(package) fn uri_to_path(uri: str) String {
    let mut out = String::with_capacity(uri.len());
    let mut i: usize = 0;
    if uri.starts_with("file://") {
        i = 7;
        // Skip the (usually empty) authority up to the path's leading '/'. A drive letter there is part of
        // the path, not a host; consuming it would strip the drive.
        if !(i + 1 < uri.len() && is_drive_letter(uri[i]) && uri[i + 1] == b':') {
            while i < uri.len() && uri[i] != b'/' {
                i += 1;
            }
        }
    }
    while i < uri.len() {
        let b = uri[i];
        if b == b'%' && i + 2 < uri.len() {
            let h = hex_val(uri[i + 1]);
            let l = hex_val(uri[i + 2]);
            if h >= 0 && l >= 0 {
                out.push_byte((h * 16 + l) as u8);
                i += 3;
                continue;
            }
        }
        out.push_byte(b);
        i += 1;
    }
    // "/C:/x": the slash ahead of a drive letter is the URI's path root, not part of the file name.
    let mut drive = false;
    {
        let s = out.as_str();
        drive = s.len() >= 3 && s[0] == b'/' && is_drive_letter(s[1]) && s[2] == b':';
    }
    if drive {
        return String::from_str(out.as_str().slice(1, out.len()));
    }
    return out;
}

/// Absolute filesystem path -> file:// URI (unreserved bytes kept, the rest percent-encoded).
pub(package) fn path_to_uri(path: str) String {
    let mut out = String::with_capacity(path.len() + 8);
    out.push_str("file://");
    if path.len() != 0 && path[0] != b'/' {
        // A drive path is still an absolute URI path: C:/x -> file:///C%3A/x.
        out.push_byte(b'/');
    }
    for i in 0..path.len() {
        let b = path[i];
        let keep = b >= b'a' && b <= b'z' || b >= b'A' && b <= b'Z' || b >= b'0' && b <= b'9' || b == b'/' || b == b'-' || b == b'.' || b == b'_' || b == b'~';
        if keep {
            out.push_byte(b);
        } else {
            out.push_byte(b'%');
            out.push_byte("0123456789ABCDEF"[(b >> 4) as usize]);
            out.push_byte("0123456789ABCDEF"[(b & 15) as usize]);
        }
    }
    return out;
}
