// Borrowed immutable string view (`str`), UTF-8 specification lemmas, iterators, and numeric parsers.
// A `str` is a non-owning `(ptr, len)` byte slice; literals and `String::as_str` uphold UTF-8,
// while `str::from_raw` and byte-indexed slicing rely on the caller to maintain UTF-8 boundaries.
// All indexing, slicing, and search operations use byte offsets.

import std::spec::seq as *;

extern "C" {
    fn memcmp(a: *const void, b: *const void, n: usize) i32;
}

/// Borrowed immutable view of a contiguous UTF-8 byte sequence.
///
/// Carries a pointer and byte length without owning the backing storage. Byte-indexed
/// operations require valid bounds and expect callers to slice on UTF-8 character boundaries.
///
/// Examples:
///
/// ```superc
/// let s: str = "  hello, world  ".trim();
/// assert(s.starts_with("hello"));
/// assert(s.contains("world"));
/// assert(s.len() == 12);
/// let n = "42".parse_i64().unwrap();
/// assert(n == 42);
/// ```
pub struct str<'a> {
    ptr: *const u8,
    len: usize,
}

/// Returns the valid UTF-8 sequence length (`1..=4`) starting at byte `i` of `b`, or `0` if invalid.
pub spec fn utf8_seq_len(b: Seq<u8>, i: int) int
    requires 0 <= i && i < b.len()
{
    return if b[i] < 0x80 {
        1
    } else if (b[i] & 0xE0) == 0xC0 {
        if i + 2 <= b.len() && (b[i + 1] & 0xC0) == 0x80 {
            let cp = (b[i] & 0x1F) as u32 << 6 | (b[i + 1] & 0x3F) as u32;
            if cp >= 0x80 {
                2
            } else {
                0
            }
        } else {
            0
        }
    } else if (b[i] & 0xF0) == 0xE0 {
        if i + 3 <= b.len() && (b[i + 1] & 0xC0) == 0x80 && (b[i + 2] & 0xC0) == 0x80 {
            let cp = (b[i] & 0x0F) as u32 << 12 | (b[i + 1] & 0x3F) as u32 << 6 | (b[i + 2] & 0x3F) as u32;
            if cp >= 0x800 && (cp < 0xD800 || cp > 0xDFFF) {
                3
            } else {
                0
            }
        } else {
            0
        }
    } else if (b[i] & 0xF8) == 0xF0 {
        if i + 4 <= b.len() && (b[i + 1] & 0xC0) == 0x80 && (b[i + 2] & 0xC0) == 0x80 && (b[i + 3] & 0xC0) == 0x80 {
            let cp = (b[i] & 0x07) as u32 << 18 | (b[i + 1] & 0x3F) as u32 << 12 | (b[i + 2] & 0x3F) as u32 << 6 | (b[i + 3] & 0x3F) as u32;
            if cp >= 0x10000 && cp <= 0x10FFFF {
                4
            } else {
                0
            }
        } else {
            0
        }
    } else {
        0
    };
}

/// Holds when the suffix `b[i..]` is valid UTF-8.
pub spec fn utf8_valid_from(b: Seq<u8>, i: int) bool
    requires 0 <= i && i <= b.len()
    decreases b.len() - i
{
    return if i == b.len() {
        true
    } else {
        let step = utf8_seq_len(b, i);
        step > 0 && i + step <= b.len() && utf8_valid_from(b, i + step)
    };
}

lemma utf8_step_bad(b: Seq<u8>, i: int)
    requires 0 <= i && i < b.len()
    requires b[i] >= 0x80 && !(b[i] >= 0xC2 && b[i] <= 0xDF) && !(b[i] >= 0xE0 && b[i] <= 0xEF) && !(b[i] >= 0xF0 && b[i] <= 0xF4)
    ensures utf8_seq_len(b, i) == 0
{
    let b0 = b[i];
    if (b0 & 0xE0) == 0xC0 {
        if i + 2 <= b.len() && (b[i + 1] & 0xC0) == 0x80 {
            let b1 = b[i + 1];
            assert ((b0 & 0x1F) as u32 << 6 | (b1 & 0x3F) as u32) < 0x80 by {};
        }
    } else if (b0 & 0xF0) == 0xE0 {
        assert false by {};
    } else if (b0 & 0xF8) == 0xF0 {
        if i + 4 <= b.len() && (b[i + 1] & 0xC0) == 0x80 && (b[i + 2] & 0xC0) == 0x80 && (b[i + 3] & 0xC0) == 0x80 {
            let b1 = b[i + 1];
            let b2 = b[i + 2];
            let b3 = b[i + 3];
            assert ((b0 & 0x07) as u32 << 18 | (b1 & 0x3F) as u32 << 12 | (b2 & 0x3F) as u32 << 6 | (b3 & 0x3F) as u32) > 0x10FFFF by {};
        }
    }
}

lemma utf8_step_short(b: Seq<u8>, i: int, n: int)
    requires 0 <= i && i < b.len() && i + n > b.len()
    requires n == 2 && b[i] >= 0xC2 && b[i] <= 0xDF || n == 3 && b[i] >= 0xE0 && b[i] <= 0xEF || n == 4 && b[i] >= 0xF0 && b[i] <= 0xF4
    ensures utf8_seq_len(b, i) == 0
{
    let b0 = b[i];
    if n == 2 {
        assert (b0 & 0xE0) == 0xC0 by {};
    } else if n == 3 {
        assert (b0 & 0xF0) == 0xE0 && (b0 & 0xE0) != 0xC0 by {};
    } else {
        assert (b0 & 0xF8) == 0xF0 && (b0 & 0xF0) != 0xE0 && (b0 & 0xE0) != 0xC0 by {};
    }
}

lemma utf8_step_2(b0: u8, b1: u8)
    requires b0 >= 0xC2 && b0 <= 0xDF
    ensures (b0 & 0xE0) == 0xC0
    ensures (b1 >= 0x80 && b1 <= 0xBF) == ((b1 & 0xC0) == 0x80 && ((b0 & 0x1F) as u32 << 6 | (b1 & 0x3F) as u32) >= 0x80)
{}

lemma utf8_step_3(b0: u8, b1: u8, b2: u8, lo: u8, hi: u8)
    requires b0 >= 0xE0 && b0 <= 0xEF
    requires lo == if b0 == 0xE0 {
        0xA0u8
    } else {
        0x80u8
    }
    requires hi == if b0 == 0xED {
        0x9Fu8
    } else {
        0xBFu8
    }
    ensures (b0 & 0xF0) == 0xE0 && (b0 & 0xE0) != 0xC0
    ensures (b1 >= lo && b1 <= hi && (b2 & 0xC0) == 0x80) == ((b1 & 0xC0) == 0x80 && (b2 & 0xC0) == 0x80 && {
        let cp = (b0 & 0x0F) as u32 << 12 | (b1 & 0x3F) as u32 << 6 | (b2 & 0x3F) as u32;
        cp >= 0x800 && (cp < 0xD800 || cp > 0xDFFF)
    })
{}

lemma utf8_step_4(b0: u8, b1: u8, b2: u8, b3: u8, lo: u8, hi: u8)
    requires b0 >= 0xF0 && b0 <= 0xF4
    requires lo == if b0 == 0xF0 {
        0x90u8
    } else {
        0x80u8
    }
    requires hi == if b0 == 0xF4 {
        0x8Fu8
    } else {
        0xBFu8
    }
    ensures (b0 & 0xF8) == 0xF0 && (b0 & 0xF0) != 0xE0 && (b0 & 0xE0) != 0xC0
    ensures (b1 >= lo && b1 <= hi && (b2 & 0xC0) == 0x80 && (b3 & 0xC0) == 0x80) == ((b1 & 0xC0) == 0x80 && (b2 & 0xC0) == 0x80 && (b3 & 0xC0) == 0x80 && {
        let cp = (b0 & 0x07) as u32 << 18 | (b1 & 0x3F) as u32 << 12 | (b2 & 0x3F) as u32 << 6 | (b3 & 0x3F) as u32;
        cp >= 0x10000 && cp <= 0x10FFFF
    })
{}

/// Holds when `i` is a valid UTF-8 code-point boundary in `b` (including `0` and `b.len()`).
pub spec fn is_utf8_boundary(b: Seq<u8>, i: int) bool {
    return 0 <= i && i <= b.len() && (i == b.len() || (b[i] & 0xC0) != 0x80);
}

/// Proves two byte sequences with matching slices at `ia` and `ib` have the same UTF-8 sequence length.
pub lemma utf8_seq_len_same(a: Seq<u8>, b: Seq<u8>, ia: int, ib: int)
    requires 0 <= ia && ia < a.len() && 0 <= ib && ib < b.len()
    requires utf8_seq_len(a, ia) > 0 && ia + utf8_seq_len(a, ia) <= a.len() && ib + utf8_seq_len(a, ia) <= b.len()
    requires a.subrange(ia, ia + utf8_seq_len(a, ia)) == b.subrange(ib, ib + utf8_seq_len(a, ia))
    ensures utf8_seq_len(b, ib) == utf8_seq_len(a, ia)
{
    let k = utf8_seq_len(a, ia);
    let sa = a.subrange(ia, ia + k);
    let sb = b.subrange(ib, ib + k);
    assert a[ia] == sa[0] && b[ib] == sb[0] by {};
    if k >= 2 {
        assert a[ia + 1] == sa[1] && b[ib + 1] == sb[1] by {};
    }
    if k >= 3 {
        assert a[ia + 2] == sa[2] && b[ib + 2] == sb[2] by {};
    }
    if k >= 4 {
        assert a[ia + 3] == sa[3] && b[ib + 3] == sb[3] by {};
    }
}

/// Proves every interior byte of a valid multi-byte UTF-8 sequence is a continuation byte (`0x80..=0xBF`).
pub lemma utf8_seq_len_cont(b: Seq<u8>, i: int, k: int)
    requires 0 <= i && i < b.len() && utf8_seq_len(b, i) > 0
    ensures utf8_seq_len(b, i) <= 4 && (b[i] & 0xC0) != 0x80
    ensures 1 <= k && k < utf8_seq_len(b, i) ==> (b[i + k] & 0xC0) == 0x80
{
    let b0 = b[i];
    if b0 < 0x80 {
        assert (b0 & 0xC0) != 0x80 && utf8_seq_len(b, i) == 1 by {};
    } else if (b0 & 0xE0) == 0xC0 {
        assert (b0 & 0xC0) != 0x80 && utf8_seq_len(b, i) == 2 by {};
        if k == 1 {
            assert (b[i + 1] & 0xC0) == 0x80 by {};
        }
    } else if (b0 & 0xF0) == 0xE0 {
        assert (b0 & 0xC0) != 0x80 && utf8_seq_len(b, i) == 3 by {};
        if k == 1 {
            assert (b[i + 1] & 0xC0) == 0x80 by {};
        } else if k == 2 {
            assert (b[i + 2] & 0xC0) == 0x80 by {};
        }
    } else {
        assert (b0 & 0xF8) == 0xF0 && (b0 & 0xC0) != 0x80 && utf8_seq_len(b, i) == 4 by {};
        if k == 1 {
            assert (b[i + 1] & 0xC0) == 0x80 by {};
        } else if k == 2 {
            assert (b[i + 2] & 0xC0) == 0x80 by {};
        } else if k == 3 {
            assert (b[i + 3] & 0xC0) == 0x80 by {};
        }
    }
}

/// Transfers `utf8_valid_from` between two byte sequences whose suffixes from `ia` and `ib` are equal.
pub lemma utf8_valid_shift(a: Seq<u8>, b: Seq<u8>, ia: int, ib: int)
    requires 0 <= ia && ia <= a.len() && 0 <= ib && ib <= b.len()
    requires a.skip(ia) == b.skip(ib) && utf8_valid_from(a, ia)
    ensures utf8_valid_from(b, ib)
    decreases a.len() - ia
{
    assert a.len() - ia == b.len() - ib by {
        assert a.skip(ia).len() == b.skip(ib).len() by {};
    };
    if ia < a.len() {
        let step = utf8_seq_len(a, ia);
        sub_sub(a, ia, a.len(), 0, step);
        sub_sub(b, ib, b.len(), 0, step);
        utf8_seq_len_same(a, b, ia, ib);
        sub_sub(a, ia, a.len(), step, a.len() - ia);
        sub_sub(b, ib, b.len(), step, b.len() - ib);
        utf8_valid_shift(a, b, ia + step, ib + step);
    }
}

lemma utf8_valid_concat_from(a: Seq<u8>, b: Seq<u8>, i: int)
    requires 0 <= i && i <= a.len() && utf8_valid_from(a, i) && utf8_valid_from(b, 0)
    ensures utf8_valid_from(a.concat(b), i)
    decreases a.len() - i
{
    let ab = a.concat(b);
    if i == a.len() {
        assert b.skip(0) == ab.skip(a.len()) by {};
        utf8_valid_shift(b, ab, 0, a.len());
    } else {
        let step = utf8_seq_len(a, i);
        assert a.subrange(i, i + step) == ab.subrange(i, i + step) by {};
        utf8_seq_len_same(a, ab, i, i);
        utf8_valid_concat_from(a, b, i + step);
    }
}

/// Proves concatenating two valid UTF-8 byte sequences produces valid UTF-8.
pub lemma utf8_valid_concat(a: Seq<u8>, b: Seq<u8>)
    requires utf8_valid_from(a, 0) && utf8_valid_from(b, 0)
    ensures utf8_valid_from(a.concat(b), 0)
{
    utf8_valid_concat_from(a, b, 0);
}

/// Proves splitting valid UTF-8 at a non-continuation boundary preserves validity on both halves.
pub lemma utf8_valid_split_at(b: Seq<u8>, i: int, j: int)
    requires 0 <= i && i <= j && j <= b.len() && utf8_valid_from(b, i)
    requires j == b.len() || (b[j] & 0xC0) != 0x80
    ensures utf8_valid_from(b, j)
    ensures utf8_valid_from(b.subrange(i, j), 0)
    ensures utf8_valid_from(b.skip(j), 0)
    decreases j - i
{
    if i == j {
        assert b.skip(j).skip(0) == b.skip(j) by {};
        utf8_valid_shift(b, b.skip(j), j, 0);
    } else {
        let step = utf8_seq_len(b, i);
        if j < i + step {
            utf8_seq_len_cont(b, i, j - i);
            assert false by {};
        }
        utf8_valid_split_at(b, i + step, j);
        let s = b.subrange(i, j);
        assert b.subrange(i, i + step) == s.subrange(0, step) by {};
        utf8_seq_len_same(b, s, i, 0);
        assert b.subrange(i + step, j).skip(0) == s.skip(step) by {};
        utf8_valid_shift(b.subrange(i + step, j), s, 0, step);
    }
}

lemma utf8_valid_match_step(b: Seq<u8>, pat: Seq<u8>, i: int, k: int)
    requires 0 <= i && 0 <= k && k <= pat.len() && i + pat.len() <= b.len()
    requires utf8_valid_from(b, i + k) && utf8_valid_from(pat, k)
    requires b.subrange(i + k, i + pat.len()) == pat.skip(k)
    ensures utf8_valid_from(b, i + pat.len())
    decreases pat.len() - k
{
    if k < pat.len() {
        let step = utf8_seq_len(pat, k);
        sub_sub(pat, k, pat.len(), 0, step);
        sub_sub(b, i + k, i + pat.len(), 0, step);
        utf8_seq_len_same(pat, b, k, i + k);
        sub_sub(pat, k, pat.len(), step, pat.len() - k);
        sub_sub(b, i + k, i + pat.len(), step, pat.len() - k);
        utf8_valid_match_step(b, pat, i, k + step);
    }
}

/// Proves the byte immediately following a valid UTF-8 pattern match inside valid UTF-8 is a valid boundary.
pub lemma utf8_valid_match_end(b: Seq<u8>, pat: Seq<u8>, i: int)
    requires 0 <= i && pat.len() > 0 && i + pat.len() <= b.len()
    requires utf8_valid_from(b, 0) && utf8_valid_from(pat, 0)
    requires b.subrange(i, i + pat.len()) == pat
    ensures utf8_valid_from(b, i) && utf8_valid_from(b, i + pat.len())
    ensures utf8_valid_from(b.take(i), 0) && utf8_valid_from(b.skip(i + pat.len()), 0)
{
    utf8_seq_len_cont(pat, 0, 0);
    assert b[i] == pat[0] by {
        assert b.subrange(i, i + pat.len())[0] == pat[0] by {};
    };
    utf8_valid_split_at(b, 0, i);
    assert b.subrange(0, i) == b.take(i) by {};
    assert b.subrange(i, i + pat.len()) == pat.skip(0) by {};
    utf8_valid_match_step(b, pat, i, 0);
    assert b.skip(i + pat.len()).skip(0) == b.skip(i + pat.len()) by {};
    utf8_valid_shift(b, b.skip(i + pat.len()), i + pat.len(), 0);
}

/// Proves appending an ASCII byte (`< 0x80`) preserves UTF-8 validity.
pub lemma utf8_valid_push_ascii(b: Seq<u8>, c: u8)
    requires utf8_valid_from(b, 0) && c < 0x80
    ensures utf8_valid_from(b.push(c), 0)
{
    let one = Seq::<u8>::empty().push(c);
    assert one.len() == 1 && one[0] == c && utf8_seq_len(one, 0) == 1 && utf8_valid_from(one, 1) by {};
    assert utf8_valid_from(one, 0) by {};
    concat_one(b, c);
    utf8_valid_concat(b, one);
}

/// Proves replacing an ASCII byte with another ASCII byte preserves UTF-8 validity.
pub lemma utf8_valid_update_ascii(b: Seq<u8>, idx: int, c: u8)
    requires utf8_valid_from(b, 0) && 0 <= idx && idx < b.len() && b[idx] < 0x80 && c < 0x80
    ensures utf8_valid_from(b.update(idx, c), 0)
{
    assert (b[idx] & 0xC0) != 0x80 by {};
    utf8_valid_split_at(b, 0, idx);
    assert b.subrange(0, idx) == b.take(idx) by {};
    assert utf8_seq_len(b, idx) == 1 by {};
    assert b.skip(idx + 1).skip(0) == b.skip(idx + 1) by {};
    utf8_valid_shift(b, b.skip(idx + 1), idx + 1, 0);
    utf8_valid_push_ascii(b.take(idx), c);
    utf8_valid_concat(b.take(idx).push(c), b.skip(idx + 1));
    assert b.update(idx, c) == b.take(idx).push(c).concat(b.skip(idx + 1)) by {};
}

/// Proves UTF-8 encoding any Unicode scalar value produces a valid UTF-8 sequence.
pub lemma utf8_valid_char(ch: u32)
    requires ch <= 0x10FFFF && (ch < 0xD800 || ch > 0xDFFF)
    ensures utf8_valid_from(utf8(ch), 0)
{
    let s = utf8(ch);
    if ch < 0x80 {
        assert s.len() == 1 && s[0] == ch as u8 && utf8_seq_len(s, 0) == 1 && utf8_valid_from(s, 1) by {};
        assert utf8_valid_from(s, 0) by {};
    } else if ch < 0x800 {
        let b0 = (0xC0 | ch >> 6) as u8;
        let b1 = (0x80 | ch & 0x3F) as u8;
        assert s.len() == 2 && s[0] == b0 && s[1] == b1 by {};
        assert b0 >= 0x80 && (b0 & 0xE0) == 0xC0 && (b1 & 0xC0) == 0x80 && ((b0 & 0x1F) as u32 << 6 | (b1 & 0x3F) as u32) == ch by {};
        assert utf8_seq_len(s, 0) == 2 && utf8_valid_from(s, 2) by {};
        assert utf8_valid_from(s, 0) by {};
    } else if ch < 0x10000 {
        let b0 = (0xE0 | ch >> 12) as u8;
        let b1 = (0x80 | ch >> 6 & 0x3F) as u8;
        let b2 = (0x80 | ch & 0x3F) as u8;
        assert s.len() == 3 && s[0] == b0 && s[1] == b1 && s[2] == b2 by {};
        assert b0 >= 0x80 && (b0 & 0xE0) != 0xC0 && (b0 & 0xF0) == 0xE0 && (b1 & 0xC0) == 0x80 && (b2 & 0xC0) == 0x80 && ((b0 & 0x0F) as u32 << 12 | (b1 & 0x3F) as u32 << 6 | (b2 & 0x3F) as u32) == ch by {};
        assert utf8_seq_len(s, 0) == 3 && utf8_valid_from(s, 3) by {};
        assert utf8_valid_from(s, 0) by {};
    } else {
        let b0 = (0xF0 | ch >> 18) as u8;
        let b1 = (0x80 | ch >> 12 & 0x3F) as u8;
        let b2 = (0x80 | ch >> 6 & 0x3F) as u8;
        let b3 = (0x80 | ch & 0x3F) as u8;
        assert s.len() == 4 && s[0] == b0 && s[1] == b1 && s[2] == b2 && s[3] == b3 by {};
        assert b0 >= 0x80 && (b0 & 0xE0) != 0xC0 && (b0 & 0xF0) != 0xE0 && (b0 & 0xF8) == 0xF0 && (b1 & 0xC0) == 0x80 && (b2 & 0xC0) == 0x80 && (b3 & 0xC0) == 0x80 && ((b0 & 0x07) as u32 << 18 | (b1 & 0x3F) as u32 << 12 | (b2 & 0x3F) as u32 << 6 | (b3 & 0x3F) as u32) == ch by {};
        assert utf8_seq_len(s, 0) == 4 && utf8_valid_from(s, 4) by {};
        assert utf8_valid_from(s, 0) by {};
    }
}

extend str {
    /// Constructs a `str` from a raw byte pointer and byte length.
    ///
    /// Safety: `ptr` must be readable for `len` bytes for the returned lifetime `'a`.
    pub unsafe const fn from_raw<'a>(ptr: *const u8, len: usize) str<'a> {
        return str { ptr: ptr, len: len };
    }

    /// Constructs a `str` from a NUL-terminated C string by scanning to the first `0` byte.
    ///
    /// Safety: `s` must point to a readable NUL-terminated byte sequence valid for `'a`.
    pub unsafe const fn from_cstr<'a>(s: *const char) str<'a> {
        let mut n: usize = 0;
        while s[n] != 0 as char {
            n += 1;
        }
        return str::from_raw(s as *const u8, n);
    }

    /// Constructs a `str` from the prefix of `buf` before the first NUL byte, or all of `buf` if none.
    pub const fn from_cbuf<'a>(buf: Slice<'a, char>) str<'a> {
        let mut n: usize = 0;
        while n < buf.len && buf[n] != 0 as char {
            n += 1;
        }
        return unsafe str::from_raw(buf.ptr as *const u8, n);
    }

    /// Returns `true` if `self` has zero bytes.
    pub const fn is_empty(self: &str) bool
        ensures |r| r == (self.len() == 0)
    {
        return self.len == 0;
    }

    /// Returns a raw pointer to the first byte of `self`.
    @always_inline
    pub const fn ptr(self: &str) *const u8 {
        return self.ptr;
    }

    /// Returns the byte at `index`.
    ///
    /// Panics: if `index >= self.len()`.
    pub const fn byte_at(self: &str, index: usize) u8
        panics if index >= self.len
        ensures |r| r == self.view()[index as int]
    {
        let bytes = unsafe Slice::<u8> { ptr: self.ptr, len: self.len };
        assert bytes.view() == self.view() by {};
        if index >= bytes.len {
            panic("str::byte_at: index out of bounds");
        }
        return bytes[index];
    }

    /// Returns the sub-view covering bytes `[start, end)`.
    ///
    /// Panics: if `start > end` or `end > self.len()`.
    pub const fn slice<'a>(self: &str<'a>, start: usize, end: usize) str<'a>
        panics if start > end || end > self.len()
        ensures |r| r.len() == end - start && r.view() == self.view().subrange(start as int, end as int)
    {
        if start > end || end > self.len {
            panic("str::slice: range out of bounds");
        }
        return str { ptr: unsafe (self.ptr + start), len: end - start };
    }

    /// Returns `true` if `self` begins with the bytes of `prefix`.
    pub const fn starts_with(self: &str, prefix: str) bool
        ensures |r| !r || prefix.len() <= self.len()
    {
        if prefix.len > self.len {
            return false;
        }
        if prefix.len == 0 {
            return true;
        }
        return unsafe memcmp(self.ptr, prefix.ptr, prefix.len) == 0;
    }

    /// Returns `true` if `self` ends with the bytes of `suffix`.
    pub const fn ends_with(self: &str, suffix: str) bool
        ensures |r| !r || suffix.len() <= self.len()
    {
        if suffix.len > self.len {
            return false;
        }
        if suffix.len == 0 {
            return true;
        }
        return unsafe memcmp(self.ptr + (self.len - suffix.len), suffix.ptr, suffix.len) == 0;
    }

    /// Returns the byte index of the first occurrence of `byte`, or `-1` if absent.
    pub const fn find_byte(self: &str, byte: u8) isize
        ensures |r| r < 0 || r as usize < self.len()
        ensures |r| r >= 0 ==> self.view()[r as int] == byte
        ensures |r| self.len() <= isize::MAX as usize ==> r == -1 || r >= 0
    {
        let bytes = unsafe Slice::<u8> { ptr: self.ptr, len: self.len };
        assert bytes.view() == self.view() by {};
        for i in 0..bytes.len {
            if bytes[i] == byte {
                return i as isize;
            }
        }
        return -1;
    }

    /// Returns the starting byte index of the first occurrence of `needle`, or `-1` if absent.
    ///
    /// Returns `0` when `needle` is empty.
    pub const fn find(self: &str, needle: str) isize
        ensures |r| r < 0 || r as usize + needle.len() <= self.len()
        ensures |r| r >= 0 ==> self.view().subrange(r as int, r as int + needle.view().len()) == needle.view()
        ensures |r| self.len() <= isize::MAX as usize ==> r == -1 || r >= 0
    {
        if needle.len == 0 {
            return 0;
        }
        if needle.len == 1 {
            let nb = needle.byte_at(0);
            let r = self.find_byte(nb);
            if r >= 0 {
                ghost let s = self.view().subrange(r as int, r as int + 1);
                assert s.len() == 1 && needle.view().len() == 1 && s[0] == needle.view()[0] by {};
                assert s == needle.view() by {};
            }
            return r;
        }
        if needle.len > self.len {
            return -1;
        }
        let last = self.len - needle.len;
        for i in 0..=last {
            if unsafe memcmp(self.ptr + i, needle.ptr, needle.len) == 0 {
                return i as isize;
            }
        }
        return -1;
    }

    /// Returns `true` if `needle` occurs anywhere inside `self`.
    pub const fn contains(self: &str, needle: str) bool
        ensures |r| !r || needle.len() <= self.len()
    {
        return self.find(needle) >= 0;
    }

    /// Returns a sub-view with leading ASCII whitespace (` `, `\t`, `\r`, `\n`) removed.
    pub const fn trim_start<'a>(self: &str<'a>) str<'a>
        ensures |r| r.len() <= self.len()
        ensures |r| utf8_valid_from(self.view(), 0) ==> utf8_valid_from(r.view(), 0)
    {
        let bytes = unsafe Slice::<u8> { ptr: self.ptr, len: self.len };
        assert bytes.view() == self.view() by {};
        let mut start: usize = 0;
        while start < bytes.len
            invariant start <= bytes.len
            invariant utf8_valid_from(bytes.view(), 0) ==> utf8_valid_from(bytes.view(), start as int)
        {
            let b = bytes[start];
            if b != 32 && b != 9 && b != 10 && b != 13 {
                break;
            }
            assert utf8_seq_len(bytes.view(), start as int) == 1 by {};
            start = start + 1;
        }
        let r = self.slice(start, self.len);
        assert utf8_valid_from(self.view(), 0) ==> utf8_valid_from(r.view(), 0) by {
            if utf8_valid_from(self.view(), 0) {
                assert r.view().skip(0) == self.view().skip(start as int) by {};
                utf8_valid_shift(self.view(), r.view(), start as int, 0);
            }
        };
        return r;
    }

    /// Returns a sub-view with trailing ASCII whitespace (` `, `\t`, `\r`, `\n`) removed.
    pub const fn trim_end<'a>(self: &str<'a>) str<'a>
        ensures |r| r.len() <= self.len()
        ensures |r| utf8_valid_from(self.view(), 0) ==> utf8_valid_from(r.view(), 0)
    {
        let bytes = unsafe Slice::<u8> { ptr: self.ptr, len: self.len };
        assert bytes.view() == self.view() by {};
        let mut end = bytes.len;
        while end > 0
            invariant end <= bytes.len
            invariant end == bytes.len || bytes.view()[end as int] < 0x80
        {
            let b = bytes[end - 1];
            if b != 32 && b != 9 && b != 10 && b != 13 {
                break;
            }
            end = end - 1;
        }
        let r = str { ptr: self.ptr, len: end };
        assert utf8_valid_from(self.view(), 0) ==> utf8_valid_from(r.view(), 0) by {
            if utf8_valid_from(self.view(), 0) {
                if end < self.len {
                    assert (self.view()[end as int] & 0xC0) != 0x80 by {};
                }
                utf8_valid_split_at(self.view(), 0, end as int);
                assert r.view() == self.view().subrange(0, end as int) by {};
            }
        };
        return r;
    }

    /// Returns a sub-view with leading and trailing ASCII whitespace removed.
    pub const fn trim<'a>(self: &str<'a>) str<'a>
        ensures |r| r.len() <= self.len()
        ensures |r| utf8_valid_from(self.view(), 0) ==> utf8_valid_from(r.view(), 0)
    {
        let t = self.trim_start();
        return t.trim_end();
    }

    /// Returns the number of UTF-8 code points in `self` by counting non-continuation bytes.
    pub const fn char_count(self: &str) usize
        ensures |r| r <= self.len()
    {
        let mut count: usize = 0;
        for i in 0..self.len
            invariant count <= i
        {
            if (self.byte_at(i) & 0xC0) != 0x80 {
                count = count + 1;
            }
        }
        return count;
    }

    /// Returns `true` if `self` is well-formed UTF-8 (rejecting overlong forms and surrogates).
    pub const fn is_valid_utf8(self: &str) bool
        ensures |r| r == utf8_valid_from(self.view(), 0)
        panics if false
        decreases 0
    {
        let bytes = unsafe Slice::<u8> { ptr: self.ptr, len: self.len };
        assert bytes.view() == self.view() by {};
        let mut i: usize = 0;
        while i < bytes.len
            invariant i <= bytes.len
            invariant utf8_valid_from(bytes.view(), 0) == utf8_valid_from(bytes.view(), i as int)
            decreases bytes.len - i
        {
            let b = bytes[i];
            if b < 0x80 {
                assert utf8_seq_len(bytes.view(), i as int) == 1 by {};
                i += 1;
                continue;
            }
            let mut n: usize = 0;
            let mut lo: u8 = 0x80;
            let mut hi: u8 = 0xBF;
            if b >= 0xC2 && b <= 0xDF {
                n = 2;
            } else if b >= 0xE0 && b <= 0xEF {
                n = 3;
                if b == 0xE0 {
                    lo = 0xA0;
                } else if b == 0xED {
                    hi = 0x9F;
                }
            } else if b >= 0xF0 && b <= 0xF4 {
                n = 4;
                if b == 0xF0 {
                    lo = 0x90;
                } else if b == 0xF4 {
                    hi = 0x8F;
                }
            } else {
                utf8_step_bad(bytes.view(), i as int);
                return false;
            }
            if n > bytes.len - i {
                utf8_step_short(bytes.view(), i as int, n as int);
                return false;
            }
            let b1 = bytes[i + 1];
            if n == 2 {
                utf8_step_2(b, b1);
                if b1 < lo || b1 > hi {
                    assert utf8_seq_len(bytes.view(), i as int) == 0 by {};
                    return false;
                }
                assert utf8_seq_len(bytes.view(), i as int) == 2 by {};
            } else if n == 3 {
                let b2 = bytes[i + 2];
                utf8_step_3(b, b1, b2, lo, hi);
                if b1 < lo || b1 > hi || (b2 & 0xC0) != 0x80 {
                    assert utf8_seq_len(bytes.view(), i as int) == 0 by {};
                    return false;
                }
                assert utf8_seq_len(bytes.view(), i as int) == 3 by {};
            } else {
                let b2 = bytes[i + 2];
                let b3 = bytes[i + 3];
                utf8_step_4(b, b1, b2, b3, lo, hi);
                if b1 < lo || b1 > hi || (b2 & 0xC0) != 0x80 || (b3 & 0xC0) != 0x80 {
                    assert utf8_seq_len(bytes.view(), i as int) == 0 by {};
                    return false;
                }
                assert utf8_seq_len(bytes.view(), i as int) == 4 by {};
            }
            i += n;
        }
        return true;
    }

    /// Allocates an owned [`String`] containing a copy of `self`.
    pub fn to_string(self: &str) String {
        let mut out = String::with_capacity(self.len);
        out.push_str(*self);
        return out;
    }
}

unsafe extend str as Send {}
unsafe extend str as Sync {}

extend str as Eq {
    spec fn equiv(self: &str, other: &str) bool {
        return self.view() == other.view();
    }

    @always_inline
    pub const fn eq(self: &str, other: &str) bool {
        if self.len() != other.len() {
            return false;
        }
        if self.len() == 0 {
            return true;
        }
        return unsafe memcmp(self.ptr(), other.ptr(), self.len()) == 0;
    }

    lemma equiv_refl(a: &str) {}

    lemma equiv_sym(a: &str, b: &str) {}

    lemma equiv_trans(a: &str, b: &str, c: &str) {}
}

/// Holds when byte sequence `a` is lexicographically strictly less than `b`.
pub spec fn bytes_less(a: Seq<u8>, b: Seq<u8>) bool {
    return seq_less(a, b);
}

/// Proves that when two byte sequences share all `min(a.len(), b.len())` bytes, the shorter one is strictly less.
pub lemma bytes_prefix(a: Seq<u8>, b: Seq<u8>, n: int)
    requires 0 <= n && n <= a.len() && n <= b.len() && (n == a.len() || n == b.len())
    ensures a.subrange(0, n) != b.subrange(0, n) ==> seq_less(a, b) == bytes_less(a.subrange(0, n), b.subrange(0, n))
    ensures a.subrange(0, n) != b.subrange(0, n) ==> seq_less(b, a) == bytes_less(b.subrange(0, n), a.subrange(0, n))
    ensures a.subrange(0, n) == b.subrange(0, n) ==> seq_less(a, b) == a.len() < b.len() && seq_less(b, a) == b.len() < a.len()
    ensures a.subrange(0, n) == b.subrange(0, n) ==> a == b == (a.len() == b.len())
    ensures (n == a.len() ==> a.subrange(0, n) == a) && (n == b.len() ==> b.subrange(0, n) == b)
{
    let x = a.subrange(0, n);
    let y = b.subrange(0, n);
    seq_diff_facts(x, y, 0);
    let d = seq_diff(x, y, 0);
    assert forall j in 0..n { x[j] == a[j] && y[j] == b[j] } by {};
    if d < n {
        seq_diff_is(a, b, d);
    } else {
        seq_diff_is(a, b, n);
        assert x == y by {};
    }
    seq_diff_sym(a, b);
    seq_diff_sym(x, y);
    assert n == a.len() ==> x == a by {};
    assert n == b.len() ==> y == b by {};
}

extend str as Ord {
    spec fn less(self: &str, other: &str) bool {
        return seq_less(self.view(), other.view());
    }

    pub const fn cmp(self: &str, other: &str) i32 {
        let mut n = self.len;
        if other.len < n {
            n = other.len;
        }
        bytes_prefix(self.view(), other.view(), n as int);
        if n > 0 {
            let c = unsafe memcmp(self.ptr, other.ptr, n);
            if c != 0 {
                return c;
            }
        }
        if self.len < other.len {
            return -1;
        }
        if self.len > other.len {
            return 1;
        }
        return 0;
    }

    lemma less_irrefl(a: &str) {
        seq_less_irrefl(a.view());
    }

    lemma less_trans(a: &str, b: &str, c: &str) {
        seq_less_trans(a.view(), b.view(), c.view());
    }

    lemma less_total(a: &str, b: &str) {
        seq_less_total(a.view(), b.view());
        if seq_equiv(a.view(), b.view()) {
            bytes_equiv(a.view(), b.view());
        }
    }

    lemma less_equiv(a: &str, b: &str, c: &str) {
        seq_equiv_refl(a.view());
        seq_less_equiv(a.view(), b.view(), c.view());
    }
}

extend str as Hash {
    spec fn hash_chunks(self: &str) Seq<Seq<u8>> {
        return Seq::<Seq<u8>>::empty().push(self.view()).push(Seq::<u8>::empty().push(0xFF));
    }

    lemma hash_equiv(a: &str, b: &str) {}

    pub fn hash_into<H: Hasher>(self: &str, h: &mut H) {
        ghost let h0 = &old(*h);
        let b = unsafe Slice::<u8> { ptr: self.ptr, len: self.len };
        assert b.view() == self.view() by {};
        h.write(b);
        after_one(h0, self.view());
        after_push(h0, Seq::<Seq<u8>>::empty().push(self.view()), Seq::<u8>::empty().push(0xFF));
        h.write_u8(0xFF);
    }
}

unsafe extend str as Zeroable {}

extend str as Default {
    pub const fn default() str<'static> {
        return str { ptr: null, len: 0 };
    }
}

extend str as Len {
    @always_inline
    pub const fn len(self: &str) usize {
        return self.len;
    }
}

extend str as Index<u8, str> {
    pub const fn index<'a>(self: &str<'a>, i: usize) &'a u8 {
        if i >= self.len() {
            panic_parts(type_info::<Self>().qualified_name, "[i]: index out of bounds");
        }
        return &unsafe self.ptr[i];
    }
    pub const fn index_range<'a>(self: &str<'a>, r: Range<usize>) str<'a> {
        if r.inclusive && r.end >= self.len() {
            panic_parts(type_info::<Self>().qualified_name, "[a..b]: range out of bounds");
        }
        let hi = if r.inclusive {
            r.end + 1
        } else {
            r.end
        };
        if r.start > hi || hi > self.len() {
            panic_parts(type_info::<Self>().qualified_name, "[a..b]: range out of bounds");
        }
        return self.slice(r.start, hi);
    }
}

/// Borrowing iterator yielding each byte (`u8`) of a [`str`].
pub struct Bytes<'a> {
    /// Borrowed string view.
    pub s: str<'a>,
    /// Byte index of the next byte to yield.
    pub i: usize,
}
/// Borrowing iterator decoding UTF-8 scalar values (`u32`) from a [`str`].
///
/// Malformed byte sequences yield U+FFFD (`0xFFFD`) and advance one byte.
pub struct Chars<'a> {
    /// Borrowed string view.
    pub s: str<'a>,
    /// Byte index of the next code point to decode.
    pub i: usize,
}
/// Borrowing iterator yielding sub-views separated by `sep`.
///
/// Yields a single whole-string item if `sep` is empty, and preserves trailing empty segments.
pub struct Split<'a> {
    /// Borrowed string view being split.
    pub s: str<'a>,
    /// Byte offset of the next segment (`s.len() + 1` once exhausted).
    pub i: usize,
    /// Separator pattern.
    pub sep: str<'a>,
}
/// Borrowing iterator yielding lines delimited by `\n` or `\r\n` without line endings.
pub struct Lines<'a> {
    /// Borrowed string view being split into lines.
    pub s: str<'a>,
    /// Byte offset of the next line.
    pub i: usize,
}

extend str {
    /// Returns an iterator over the raw bytes of `self`.
    pub const fn bytes<'a>(self: &str<'a>) Bytes<'a>
        ensures |r| r.s.view() == self.view() && r.i == 0
    {
        return Bytes { s: self.slice(0, self.len), i: 0 };
    }

    /// Returns an iterator decoding the UTF-8 scalar values of `self`.
    pub const fn chars<'a>(self: &str<'a>) Chars<'a>
        ensures |r| r.s.view() == self.view() && r.i == 0
    {
        return Chars { s: self.slice(0, self.len), i: 0 };
    }

    /// Returns an iterator over sub-views of `self` separated by `sep`.
    pub const fn split<'a>(self: &str<'a>, sep: str<'a>) Split<'a>
        ensures |r| r.s.view() == self.view() && r.i == 0 && r.sep.view() == sep.view()
    {
        return Split { s: self.slice(0, self.len), i: 0, sep: sep };
    }

    /// Returns an iterator over the lines of `self`, stripping trailing `\n` and `\r\n`.
    pub const fn lines<'a>(self: &str<'a>) Lines<'a>
        ensures |r| r.s.view() == self.view() && r.i == 0
    {
        return Lines { s: self.slice(0, self.len), i: 0 };
    }

    /// Parses the entire string as an unsigned 64-bit integer in `radix` (`2..=36`).
    ///
    /// Accepts an optional leading `+` and case-insensitive digits; rejects whitespace, invalid digits, or overflow with `None`.
    pub const fn parse_u64_radix(self: &str, radix: u32) Option<u64> {
        let mut start: usize = 0;
        if self.len > 0 && self.byte_at(0) == b'+' {
            start = 1;
        }
        return __str_digits_u64(self, radix, start);
    }

    /// Parses the entire string as a signed 64-bit integer in `radix` (`2..=36`).
    ///
    /// Accepts an optional `+` or `-` and case-insensitive digits; returns `None` on invalid input or overflow.
    pub const fn parse_i64_radix(self: &str, radix: u32) Option<i64> {
        if self.len == 0 {
            return None;
        }
        let b0 = self.byte_at(0);
        let neg = b0 == b'-';
        let mut start: usize = 0;
        if neg || b0 == b'+' {
            start = 1;
        }
        return switch __str_digits_u64(self, radix, start) {
            Some(v) => switch neg {
                true => switch v <= 0x8000_0000_0000_0000u64 {
                    true => Some(v.wrapping_neg() as i64),
                    false => None,
                },
                false => switch v <= 0x7FFF_FFFF_FFFF_FFFFu64 {
                    true => Some(v as i64),
                    false => None,
                },
            },
            None => Option::<i64>::None,
        };
    }

    /// Parses the entire string as a base-10 `u64`, or returns `None` on invalid input or overflow.
    pub const fn parse_u64(self: &str) Option<u64> {
        return self.parse_u64_radix(10);
    }
    /// Parses the entire string as a base-10 `i64`, or returns `None` on invalid input or overflow.
    pub const fn parse_i64(self: &str) Option<i64> {
        return self.parse_i64_radix(10);
    }
    /// Parses the entire string as a base-10 `usize`, or returns `None` on invalid input or overflow.
    pub const fn parse_usize(self: &str) Option<usize> {
        return switch self.parse_u64() {
            Some(v) => switch v <= usize::MAX as u64 {
                true => Some(v as usize),
                false => None,
            },
            None => Option::<usize>::None,
        };
    }
    /// Parses the entire string as a base-10 `isize`, or returns `None` on invalid input or overflow.
    pub const fn parse_isize(self: &str) Option<isize> {
        return switch self.parse_i64() {
            Some(v) => switch v >= isize::MIN as i64 && v <= isize::MAX as i64 {
                true => Some(v as isize),
                false => None,
            },
            None => Option::<isize>::None,
        };
    }
    /// Parses the entire string as a base-10 `u32`, or returns `None` on invalid input or overflow.
    pub const fn parse_u32(self: &str) Option<u32> {
        return switch self.parse_u64() {
            Some(v) => switch v <= 0xFFFF_FFFFu64 {
                true => Some(v as u32),
                false => None,
            },
            None => Option::<u32>::None,
        };
    }
    /// Parses the entire string as a base-10 `u16`, or returns `None` on invalid input or overflow.
    pub const fn parse_u16(self: &str) Option<u16> {
        return switch self.parse_u64() {
            Some(v) => switch v <= 65535 {
                true => Some(v as u16),
                false => None,
            },
            None => Option::<u16>::None,
        };
    }
    /// Parses the entire string as a base-10 `u8`, or returns `None` on invalid input or overflow.
    pub const fn parse_u8(self: &str) Option<u8> {
        return switch self.parse_u64() {
            Some(v) => switch v <= 255 {
                true => Some(v as u8),
                false => None,
            },
            None => Option::<u8>::None,
        };
    }
    /// Parses the entire string as a base-10 `i32`, or returns `None` on invalid input or overflow.
    pub const fn parse_i32(self: &str) Option<i32> {
        return switch self.parse_i64() {
            Some(v) => switch v >= -2_147_483_648 && v <= 2_147_483_647 {
                true => Some(v as i32),
                false => None,
            },
            None => Option::<i32>::None,
        };
    }
    /// Parses the entire string as a base-10 `i16`, or returns `None` on invalid input or overflow.
    pub const fn parse_i16(self: &str) Option<i16> {
        return switch self.parse_i64() {
            Some(v) => switch v >= -32_768 && v <= 32_767 {
                true => Some(v as i16),
                false => None,
            },
            None => Option::<i16>::None,
        };
    }
    /// Parses the entire string as a base-10 `i8`, or returns `None` on invalid input or overflow.
    pub const fn parse_i8(self: &str) Option<i8> {
        return switch self.parse_i64() {
            Some(v) => switch v >= -128 && v <= 127 {
                true => Some(v as i8),
                false => None,
            },
            None => Option::<i8>::None,
        };
    }

    /// Parses the entire string as a correctly rounded IEEE 754 `f64`.
    ///
    /// Accepts optional sign, decimal mantissa and exponent, `inf`/`infinity`, and `nan` (case-insensitive); returns `None` otherwise.
    pub const fn parse_f64(self: &str) Option<f64> {
        let mut mant: u64 = 0;
        let mut nd: usize = 0;
        let mut dp: i64 = 0;
        let mut neg = false;
        let st = self.parse_decimal_fast(&mut mant, &mut nd, &mut dp, &mut neg);
        if st == 0 {
            return None;
        }
        if st == 1 {
            let e10 = dp - nd as i64;
            if mant <= 1u64 << 53 && e10 >= -22 && e10 <= 22 {
                let mut p: f64 = 1.0;
                let mut k: i64 = 0;
                while k < e10 || k < 0 - e10 {
                    p = p * 10.0;
                    k += 1;
                }
                let mut v = if e10 < 0 {
                    mant as f64 / p
                } else {
                    mant as f64 * p
                };
                if neg {
                    v = -v;
                }
                return Some(v);
            }
        }
        let mut sneg = false;
        return switch parse_float_slow(self, 52, 11, &mut sneg) {
            Some(bits) => {
                let mut v = StrF64Bits { u: bits }.f;
                if sneg {
                    v = -v;
                }
                Some(v)
            },
            None => Option::<f64>::None,
        };
    }

    /// Parses the entire string as a correctly rounded IEEE 754 `f32`.
    ///
    /// Accepts optional sign, decimal mantissa and exponent, `inf`/`infinity`, and `nan` (case-insensitive); returns `None` otherwise.
    pub const fn parse_f32(self: &str) Option<f32> {
        let mut mant: u64 = 0;
        let mut nd: usize = 0;
        let mut dp: i64 = 0;
        let mut neg = false;
        let st = self.parse_decimal_fast(&mut mant, &mut nd, &mut dp, &mut neg);
        if st == 0 {
            return None;
        }
        if st == 1 {
            let e10 = dp - nd as i64;
            if mant <= 1u64 << 24 && e10 >= -10 && e10 <= 10 {
                let mut p: f32 = 1.0;
                let mut k: i64 = 0;
                while k < e10 || k < 0 - e10 {
                    p = p * 10.0;
                    k += 1;
                }
                let mut v = if e10 < 0 {
                    mant as f32 / p
                } else {
                    mant as f32 * p
                };
                if neg {
                    v = -v;
                }
                return Some(v);
            }
        }
        let mut sneg = false;
        return switch parse_float_slow(self, 23, 8, &mut sneg) {
            Some(bits) => {
                let mut v = StrF32Bits { u: bits as u32 }.f;
                if sneg {
                    v = -v;
                }
                Some(v)
            },
            None => Option::<f32>::None,
        };
    }

    const fn parse_decimal_fast(
        self: &str,
        mant_out: &mut u64,
        nd_out: &mut usize,
        dp_out: &mut i64,
        neg_out: &mut bool,
    ) u8 {
        let n = self.len;
        if n == 0 {
            return 0;
        }
        let mut i: usize = 0;
        let b0 = self.byte_at(0);
        let neg = b0 == b'-';
        *neg_out = neg;
        if neg || b0 == b'+' {
            i = 1;
        }
        let mut any = false;
        let mut seen_dot = false;
        let mut mant: u64 = 0;
        let mut nd: usize = 0;
        let mut zero_run: usize = 0;
        let mut dp: i64 = 0;
        while i < n {
            let b = self.byte_at(i);
            if b == b'.' && !seen_dot {
                seen_dot = true;
                i += 1;
                continue;
            }
            if b < b'0' || b > b'9' {
                break;
            }
            any = true;
            if b == b'0' && nd == 0 {
                if seen_dot {
                    dp -= 1;
                }
            } else {
                if !seen_dot && dp < 1_000_000 {
                    dp += 1;
                }
                if b == b'0' {
                    zero_run += 1;
                } else {
                    let next_nd = nd + zero_run + 1;
                    if next_nd > 19 {
                        return 2;
                    }
                    while zero_run > 0 {
                        mant = mant.wrapping_mul(10);
                        zero_run -= 1;
                    }
                    mant = mant.wrapping_mul(10).wrapping_add(b - b'0');
                    nd = next_nd;
                }
            }
            i += 1;
        }
        if !any {
            return 0;
        }
        if i < n && (self.byte_at(i) == b'e' || self.byte_at(i) == b'E') {
            i += 1;
            let mut eneg = false;
            if i < n && (self.byte_at(i) == b'+' || self.byte_at(i) == b'-') {
                eneg = self.byte_at(i) == b'-';
                i += 1;
            }
            let mut e: i64 = 0;
            let mut eany = false;
            while i < n {
                let b = self.byte_at(i);
                if b < b'0' || b > b'9' {
                    break;
                }
                eany = true;
                if e < 10_000 {
                    e = e * 10 + (b - b'0') as i64;
                }
                i += 1;
            }
            if !eany {
                return 0;
            }
            if eneg {
                dp -= e;
            } else {
                dp += e;
            }
        }
        if i != n {
            return 0;
        }
        if nd == 0 {
            dp = 0;
        }
        *mant_out = mant;
        *nd_out = nd;
        *dp_out = dp;
        return 1;
    }

    const fn parse_decimal(self: &str, dec: &mut DecDigits, neg: &mut bool) bool {
        let n = self.len;
        if n == 0 {
            return false;
        }
        let mut i: usize = 0;
        let b0 = self.byte_at(0);
        *neg = b0 == b'-';
        if *neg || b0 == b'+' {
            i = 1;
        }
        let mut any = false;
        let mut seen_dot = false;
        while i < n {
            let b = self.byte_at(i);
            if b == b'.' && !seen_dot {
                seen_dot = true;
                i += 1;
                continue;
            }
            if b < b'0' || b > b'9' {
                break;
            }
            any = true;
            if b == b'0' && dec.nd == 0 {
                if seen_dot {
                    dec.dp -= 1;
                }
            } else {
                if !seen_dot && dec.dp < 1_000_000 {
                    dec.dp += 1;
                }
                if dec.nd < DEC_DIGITS {
                    dec.d[dec.nd] = b - b'0';
                    dec.nd += 1;
                } else if b != b'0' {
                    dec.trunc = true;
                }
            }
            i += 1;
        }
        if !any {
            return false;
        }
        if i < n && (self.byte_at(i) == b'e' || self.byte_at(i) == b'E') {
            i += 1;
            let mut eneg = false;
            if i < n && (self.byte_at(i) == b'+' || self.byte_at(i) == b'-') {
                eneg = self.byte_at(i) == b'-';
                i += 1;
            }
            let mut e: i64 = 0;
            let mut eany = false;
            while i < n {
                let b = self.byte_at(i);
                if b < b'0' || b > b'9' {
                    break;
                }
                eany = true;
                if e < 10_000 {
                    e = e * 10 + (b - b'0') as i64;
                }
                i += 1;
            }
            if !eany {
                return false;
            }
            if eneg {
                dec.dp -= e;
            } else {
                dec.dp += e;
            }
        }
        if i != n {
            return false;
        }
        dec.trim();
        return true;
    }
}

// Bit-cast overlay between `u64` and IEEE-754 `f64` for exact float assembly during `str::parse_f64`.
union StrF64Bits {
    pub u: u64,
    pub f: f64,
}

// Bit-cast overlay between `u32` and IEEE-754 `f32` for exact float assembly during `str::parse_f32`.
union StrF32Bits {
    pub u: u32,
    pub f: f32,
}

// 800 digits cover the longest exact binary fraction in f64 (767 significant digits);
// dropped nonzero digits past this limit set `trunc` so ties still round upward.
const DEC_DIGITS: usize = 800;

const DEC_POW2: [i64; 9] = [1, 3, 6, 9, 13, 16, 19, 23, 26];

// Exact decimal significand `0.d[0..nd] * 10^dp` for correctly rounded float parsing;
// fields are `pub` only so `extend str` methods in this file can access them.
struct DecDigits {
    pub d: Array<u8, 800>,
    pub nd: usize,
    pub dp: i64,
    pub trunc: bool,
}

extend DecDigits {
    const fn trim(self: &mut DecDigits) {
        while self.nd > 0 && self.d[self.nd - 1] == 0 {
            self.nd -= 1;
        }
        if self.nd == 0 {
            self.dp = 0;
        }
    }

    const fn shr(self: &mut DecDigits, k: u64) {
        let mut r: usize = 0;
        let mut w: usize = 0;
        let mut n: u64 = 0;
        while n >> k == 0 {
            if r >= self.nd {
                while n >> k == 0 {
                    n = n * 10;
                    r += 1;
                }
                break;
            }
            n = n * 10 + self.d[r] as u64;
            r += 1;
        }
        self.dp -= r as i64 - 1;
        let mask = (1u64 << k) - 1;
        while r < self.nd {
            let c = self.d[r] as u64;
            self.d[w] = (n >> k) as u8;
            w += 1;
            n = (n & mask) * 10 + c;
            r += 1;
        }
        while n > 0 {
            let dig = n >> k;
            n = n & mask;
            if w < DEC_DIGITS {
                self.d[w] = dig as u8;
                w += 1;
            } else if dig > 0 {
                self.trunc = true;
            }
            n = n * 10;
        }
        self.nd = w;
        self.trim();
    }

    const fn shl(self: &mut DecDigits, k: u64) {
        let mut out = Array::<u8, 820>::new();
        let mut w: usize = 820;
        let mut n: u64 = 0;
        let mut r = self.nd;
        while r > 0 {
            r -= 1;
            n = n + (self.d[r] as u64 << k);
            w -= 1;
            out[w] = (n % 10) as u8;
            n = n / 10;
        }
        while n > 0 {
            w -= 1;
            out[w] = (n % 10) as u8;
            n = n / 10;
        }
        let cnt = 820 - w;
        self.dp += (cnt - self.nd) as i64;
        let mut keep = cnt;
        if keep > DEC_DIGITS {
            keep = DEC_DIGITS;
        }
        for j in 0..cnt {
            if j < keep {
                self.d[j] = out[w + j];
            } else if out[w + j] != 0 {
                self.trunc = true;
            }
        }
        self.nd = keep;
        self.trim();
    }

    const fn shift(self: &mut DecDigits, k: i64) {
        if self.nd == 0 {
            return;
        }
        let mut kk = k;
        while kk > 60 {
            self.shl(60);
            kk -= 60;
        }
        while kk < -60 {
            self.shr(60);
            kk += 60;
        }
        if kk > 0 {
            self.shl(kk as u64);
        } else if kk < 0 {
            self.shr((0 - kk) as u64);
        }
    }

    const fn round_up_at(self: &DecDigits, i: i64) bool {
        if i < 0 || i >= self.nd as i64 {
            return false;
        }
        let u = i as usize;
        if self.d[u] == 5 && u + 1 == self.nd {
            if self.trunc {
                return true;
            }
            return u > 0 && self.d[u - 1] % 2 == 1;
        }
        return self.d[u] >= 5;
    }

    const fn rounded_integer(self: &DecDigits) u64 {
        let mut n: u64 = 0;
        let mut i: i64 = 0;
        while i < self.dp {
            n = n * 10;
            if i < self.nd as i64 {
                n = n + self.d[i as usize] as u64;
            }
            i += 1;
        }
        if self.round_up_at(self.dp) {
            n += 1;
        }
        return n;
    }

    const fn to_bits(self: &mut DecDigits, mbits: u64, ebits: u64) u64 {
        let bias: i64 = 1 - (1i64 << (ebits - 1) as i64);
        let emask = (1u64 << ebits) - 1;
        let inf = emask << mbits;
        if self.nd == 0 || self.dp < -330 {
            return 0;
        }
        if self.dp > 310 {
            return inf;
        }
        let mut exp: i64 = 0;
        while self.dp > 0 {
            let n: i64 = if self.dp >= 9 {
                27
            } else {
                DEC_POW2[self.dp as usize]
            };
            self.shift(0 - n);
            exp += n;
        }
        while self.dp < 0 || self.dp == 0 && self.d[0] < 5 {
            let n: i64 = if 0 - self.dp >= 9 {
                27
            } else {
                DEC_POW2[(0 - self.dp) as usize]
            };
            self.shift(n);
            exp -= n;
        }
        exp -= 1;
        if exp < bias + 1 {
            let n = bias + 1 - exp;
            self.shift(0 - n);
            exp += n;
        }
        if exp - bias >= emask as i64 {
            return inf;
        }
        self.shift(1 + mbits as i64);
        let mut mant = self.rounded_integer();
        if mant == 2u64 << mbits {
            mant = mant >> 1;
            exp += 1;
            if exp - bias >= emask as i64 {
                return inf;
            }
        }
        if (mant & 1u64 << mbits) == 0 {
            exp = bias;
        }
        return mant & (1u64 << mbits) - 1 | ((exp - bias) as u64 & emask) << mbits;
    }
}

@noinline
@cold
const fn parse_float_slow(s: &str, mbits: u64, ebits: u64, neg_out: &mut bool) Option<u64> {
    let mut dec = DecDigits { d: Array::<u8, 800>::new(), nd: 0, dp: 0, trunc: false };
    if !s.parse_decimal(&mut dec, neg_out) {
        return None;
    }
    return Some(dec.to_bits(mbits, ebits));
}

const fn __str_digits_u64(s: &str, radix: u32, start: usize) Option<u64> {
    let len = s.len();
    if radix < 2 || radix > 36 || start >= len {
        return None;
    }
    let mut acc: u64 = 0;
    let mut i = start;
    if radix == 10 {
        if len - start <= 19 {
            while i < len {
                let b = s.byte_at(i);
                if b < b'0' || b > b'9' {
                    return None;
                }
                acc = acc.wrapping_mul(10).wrapping_add(b - b'0');
                i += 1;
            }
            return Some(acc);
        }
        while i < len {
            let b = s.byte_at(i);
            if b < b'0' || b > b'9' {
                return None;
            }
            let dv = (b - b'0') as u64;
            if acc > 1_844_674_407_370_955_161u64 || acc == 1_844_674_407_370_955_161u64 && dv > 5 {
                return None;
            }
            acc = acc.wrapping_mul(10).wrapping_add(dv);
            i += 1;
        }
        return Some(acc);
    }
    let r = radix as u64;
    if radix < 10 {
        while i < len {
            let b = s.byte_at(i);
            if b < b'0' || b > b'9' {
                return None;
            }
            let d = (b - b'0') as u32;
            if d >= radix {
                return None;
            }
            let dv = d as u64;
            if acc > (0xFFFF_FFFF_FFFF_FFFFu64 - dv) / r {
                return None;
            }
            acc = acc.wrapping_mul(r).wrapping_add(dv);
            i += 1;
        }
        return Some(acc);
    }
    while i < len {
        let b = s.byte_at(i);
        let mut d: u32 = 99;
        if b >= b'0' && b <= b'9' {
            d = b - b'0';
        } else if b >= b'a' && b <= b'z' {
            d = (b - b'a') as u32 + 10;
        } else if b >= b'A' && b <= b'Z' {
            d = (b - b'A') as u32 + 10;
        }
        if d >= radix {
            return None;
        }
        let dv = d as u64;
        if acc > (0xFFFF_FFFF_FFFF_FFFFu64 - dv) / r {
            return None;
        }
        acc = acc.wrapping_mul(r).wrapping_add(dv);
        i += 1;
    }
    return Some(acc);
}

extend Bytes as Iterator<u8> {
    pub const fn next(self: &mut Bytes) Option<u8>
        ensures |r| old(self.i) >= self.s.len() ==> r.is_none() && self.i == old(self.i)
        ensures |r| old(self.i) < self.s.len() ==> r == Some(self.s.view()[old(self.i) as int]) && self.i == old(self.i) + 1
    {
        if self.i >= self.s.len() {
            return None;
        }
        let b = self.s.byte_at(self.i);
        self.i = self.i + 1;
        return Some(b);
    }
}

extend Chars as Iterator<u32> {
    pub const fn next(self: &mut Chars) Option<u32>
        ensures |r| old(self.i) >= self.s.len() ==> r.is_none() && self.i == old(self.i)
        ensures |r| old(self.i) < self.s.len() ==> r.is_some() && self.i > old(self.i) && self.i <= self.s.len()
    {
        if self.i >= self.s.len() {
            return None;
        }
        let b0 = self.s.byte_at(self.i);
        let mut cp: u32 = 0;
        let mut n: usize = 1;
        if b0 < 0x80 {
            cp = b0;
            n = 1;
        } else if (b0 & 0xE0) == 0xC0 {
            cp = b0 & 0x1F;
            n = 2;
        } else if (b0 & 0xF0) == 0xE0 {
            cp = b0 & 0x0F;
            n = 3;
        } else if (b0 & 0xF8) == 0xF0 {
            cp = b0 & 0x07;
            n = 4;
        } else {
            self.i = self.i + 1;
            return Some(0xFFFD);
        }
        if n > self.s.len() - self.i {
            self.i = self.i + 1;
            return Some(0xFFFD);
        }
        let mut k: usize = 1;
        while k < n
            invariant 1 <= k && k <= n && n <= self.s.len() - self.i
        {
            let cb = self.s.byte_at(self.i + k);
            if (cb & 0xC0) != 0x80 {
                self.i = self.i + 1;
                return Some(0xFFFD);
            }
            cp = cp << 6 | (cb & 0x3F) as u32;
            k = k + 1;
        }
        self.i = self.i + n;
        return Some(cp);
    }
}

lemma utf8_split_piece_ok(s: Seq<u8>, sep: Seq<u8>, i: int, pos: int)
    requires 0 <= i && i <= s.len() && sep.len() > 0 && 0 <= pos && i + pos + sep.len() <= s.len()
    requires utf8_valid_from(s, i) && utf8_valid_from(sep, 0)
    requires s.subrange(i, s.len()).subrange(pos, pos + sep.len()) == sep
    ensures utf8_valid_from(s.subrange(i, i + pos), 0) && utf8_valid_from(s, i + pos + sep.len())
{
    let rest = s.subrange(i, s.len());
    assert rest.skip(0) == s.skip(i) by {};
    utf8_valid_shift(s, rest, i, 0);
    utf8_valid_match_end(rest, sep, pos);
    sub_sub(s, i, s.len(), 0, pos);
    sub_sub(s, i, s.len(), pos + sep.len(), s.len() - i);
    utf8_valid_shift(rest, s, pos + sep.len(), i + pos + sep.len());
}

lemma utf8_lines_piece_ok(s: Seq<u8>, start: int, end: int, j: int, next_i: int)
    requires 0 <= start && start <= end && end <= j && j <= s.len()
    requires utf8_valid_from(s, start)
    requires j == s.len() || s[j] == 10
    requires end == j || s[end] == 13
    requires next_i == if j < s.len() {
        j + 1
    } else {
        s.len()
    }
    ensures utf8_valid_from(s.subrange(start, end), 0) && utf8_valid_from(s, next_i)
{
    if j < s.len() {
        assert (s[j] & 0xC0) != 0x80 by {};
    }
    utf8_valid_split_at(s, start, j);
    if j < s.len() {
        assert utf8_seq_len(s, j) == 1 by {};
    }
    if end < j {
        assert (s[end] & 0xC0) != 0x80 by {};
        utf8_valid_split_at(s, start, end);
    }
}

extend Split as Iterator<str> {
    pub const fn next<'a>(self: &mut Split<'a>) Option<str<'a>>
        panics if self.s.len() == usize::MAX
        ensures |r| old(self.i) > self.s.len() ==> r.is_none() && self.i == old(self.i)
        ensures |r| old(self.i) <= self.s.len() ==> r.is_some() && self.i > old(self.i) && self.i <= self.s.len() + 1
        ensures |r| old(self.i) <= self.s.len() && utf8_valid_from(self.s.view(), old(self.i) as int) && utf8_valid_from(
            self.sep.view(),
            0,
        ) ==> (switch r {
            Some(p) => utf8_valid_from(p.view(), 0) && (self.i <= self.s.len() ==> utf8_valid_from(
                self.s.view(),
                self.i as int,
            )),
            None => false,
        })
    {
        if self.i > self.s.len() {
            return None;
        }
        if self.sep.len() == 0 {
            let whole = self.s.slice(self.i, self.s.len());
            assert utf8_valid_from(self.s.view(), self.i as int) ==> utf8_valid_from(whole.view(), 0) by {
                if utf8_valid_from(self.s.view(), self.i as int) {
                    assert whole.view().skip(0) == self.s.view().skip(self.i as int) by {};
                    utf8_valid_shift(self.s.view(), whole.view(), self.i as int, 0);
                }
            };
            self.i = self.s.len() + 1;
            return Some(whole);
        }
        let rest = self.s.slice(self.i, self.s.len());
        let pos = rest.find(self.sep);
        if pos < 0 {
            assert utf8_valid_from(self.s.view(), self.i as int) ==> utf8_valid_from(rest.view(), 0) by {
                if utf8_valid_from(self.s.view(), self.i as int) {
                    assert rest.view().skip(0) == self.s.view().skip(self.i as int) by {};
                    utf8_valid_shift(self.s.view(), rest.view(), self.i as int, 0);
                }
            };
            self.i = self.s.len() + 1;
            return Some(rest);
        }
        let j = self.i + pos as usize;
        let piece = self.s.slice(self.i, j);
        let next_i = j + self.sep.len();

        assert utf8_valid_from(self.s.view(), self.i as int) && utf8_valid_from(self.sep.view(), 0) ==> utf8_valid_from(
            piece.view(),
            0,
        ) && utf8_valid_from(self.s.view(), next_i as int) by {
            if utf8_valid_from(self.s.view(), self.i as int) && utf8_valid_from(self.sep.view(), 0) {
                utf8_split_piece_ok(self.s.view(), self.sep.view(), self.i as int, pos as int);
            }
        };
        self.i = next_i;
        return Some(piece);
    }
}

extend Lines as Iterator<str> {
    pub const fn next<'a>(self: &mut Lines<'a>) Option<str<'a>>
        ensures |r| old(self.i) >= self.s.len() ==> r.is_none() && self.i == old(self.i)
        ensures |r| old(self.i) < self.s.len() ==> r.is_some() && self.i > old(self.i) && self.i <= self.s.len()
        ensures |r| old(self.i) < self.s.len() && utf8_valid_from(self.s.view(), old(self.i) as int) ==> (switch r {
            Some(p) => utf8_valid_from(p.view(), 0) && utf8_valid_from(self.s.view(), self.i as int),
            None => false,
        })
    {
        if self.i >= self.s.len() {
            return None;
        }
        let start = self.i;
        let mut j = self.i;
        while j < self.s.len() && self.s.byte_at(j) != 10
            invariant start <= j && j <= self.s.len()
        {
            j = j + 1;
        }
        let mut end = j;
        if end > start && self.s.byte_at(end - 1) == 13 {
            end = end - 1;
        }
        let piece = self.s.slice(start, end);
        let next_i = if j < self.s.len() {
            j + 1
        } else {
            self.s.len()
        };

        assert utf8_valid_from(self.s.view(), start as int) ==> utf8_valid_from(piece.view(), 0) && utf8_valid_from(
            self.s.view(),
            next_i as int,
        ) by {
            if utf8_valid_from(self.s.view(), start as int) {
                utf8_lines_piece_ok(self.s.view(), start as int, end as int, j as int, next_i as int);
            }
        };
        self.i = next_i;
        return Some(piece);
    }
}

// `{}` formats `str` natively; this conformance satisfies generic `V: Format` bounds.
extend str as Format {
    pub fn fmt(self: &str) String {
        return format("{}", *self);
    }
}
