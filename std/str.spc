// The `str` module: the borrowed UTF-8 view that is the type of every string literal. This module is
// auto-imported as the prelude, so `str` is in scope unqualified everywhere.
//
// `str` is a non-owning (ptr, len) view: it never allocates, resizes, or mutates the bytes it points
// at, so its whole API returns either sub-views (`str`) or scalar values. Owning/mutating operations
// live on `String`. The `(ptr, len)` fields are PRIVATE: read them through the `.ptr()` / `.len()`
// accessors, and build a view from raw parts with `str::from_raw(ptr, len)` (the only way to make one).
//
// Borrowed iterators (`bytes`, `chars`, `split`, `lines`) live at the bottom of this module as small
// cursor structs implementing `Iterator`, so `for b in s.bytes() { .. }` works.

import std::spec::seq as *;

extern "C" {
    fn memcmp(a: *const void, b: *const void, n: usize) i32;
}

/// A borrowed view over UTF-8 bytes: the type of a string literal. Non-owning: the bytes outlive it.
pub struct str<'a> {
    ptr: *const u8, // start of the bytes
    len: usize, // number of bytes
}

/// Length (1..=4) of the well-formed RFC 3629 UTF-8 sequence starting at `b[i]`, or 0 if ill-formed.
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

/// True when the suffix `b[i..]` is a sequence of well-formed RFC 3629 UTF-8 scalar encodings.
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

/// True when `i` is a UTF-8 character boundary in `b` (the end or a non-continuation byte).
pub spec fn is_utf8_boundary(b: Seq<u8>, i: int) bool {
    return 0 <= i && i <= b.len() && (i == b.len() || (b[i] & 0xC0) != 0x80);
}

/// A well-formed UTF-8 sequence depends only on its own bytes.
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

/// The lead byte of a valid sequence is not a continuation byte; every trailing byte is.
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

/// Equal suffixes share UTF-8 validity.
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

/// Concatenating two valid UTF-8 sequences yields valid UTF-8.
pub lemma utf8_valid_concat(a: Seq<u8>, b: Seq<u8>)
    requires utf8_valid_from(a, 0) && utf8_valid_from(b, 0)
    ensures utf8_valid_from(a.concat(b), 0)
{
    utf8_valid_concat_from(a, b, 0);
}

/// Splitting a valid UTF-8 sequence at any character boundary preserves validity on both sides.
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

/// Self-synchronization: any match of a non-empty valid UTF-8 pattern in valid UTF-8 starts and ends on boundaries.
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

/// Appending an ASCII byte preserves UTF-8 validity.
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

/// Replacing an ASCII byte with another ASCII byte preserves UTF-8 validity.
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

/// The UTF-8 encoding of any Unicode scalar value is valid UTF-8.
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
    /// Construct a view over `len` bytes at `ptr`. The building block for the rest of std and for callers
    /// bridging from a raw C buffer: the fields are private, so this is the only way to make a `str`.
    /// Unsafe: the caller promises `len` readable bytes at `ptr` for `'a`, which nothing writes meanwhile.
    pub unsafe const fn from_raw<'a>(ptr: *const u8, len: usize) str<'a> {
        return str { ptr: ptr, len: len };
    }

    /// View a NUL-terminated C string as a `str` (length found by scanning to the NUL). Zero-copy:
    /// the returned view borrows `s`. The bridge for callers holding a raw `*const char`. Unsafe: the
    /// caller promises a NUL-terminated string at `s` for `'a`, which nothing writes meanwhile.
    pub unsafe const fn from_cstr<'a>(s: *const char) str<'a> {
        let mut n: usize = 0;
        while s[n] != 0 as char {
            n += 1;
        }
        return str::from_raw(s as *const u8, n);
    }

    /// View the text of a C string buffer: the bytes of `buf` up to its first NUL, or all of them when
    /// it holds none. The safe form of `from_cstr` for a buffer the program owns.
    pub const fn from_cbuf<'a>(buf: Slice<'a, char>) str<'a> {
        let mut n: usize = 0;
        while n < buf.len && buf[n] != 0 as char {
            n += 1;
        }
        return unsafe str::from_raw(buf.ptr as *const u8, n);
    }

    // --- length & raw access -------------------------------------------------------------------.

    /// True when the view has no bytes.
    pub const fn is_empty(self: &str) bool
        ensures |r| r == (self.len() == 0)
    {
        return self.len == 0;
    }

    /// A read-only pointer to the first byte (the view's backing storage; not NUL-terminated).
    @always_inline
    pub const fn ptr(self: &str) *const u8 {
        return self.ptr;
    }

    /// The byte at `index`. Panics unless `index < len`.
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

    /// The sub-view of bytes [start, end): allocation-free, it borrows `self`'s bytes. Panics unless
    /// `start <= end <= len`; the caller keeps `start`/`end` on UTF-8 boundaries.
    pub const fn slice<'a>(self: &str<'a>, start: usize, end: usize) str<'a>
        panics if start > end || end > self.len()
        ensures |r| r.len() == end - start && r.view() == self.view().subrange(start as int, end as int)
    {
        if start > end || end > self.len {
            panic("str::slice: range out of bounds");
        }
        return str { ptr: unsafe (self.ptr + start), len: end - start };
    }

    // --- search --------------------------------------------------------------------------------.

    /// True when the bytes begin with `prefix`.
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

    /// True when the bytes end with `suffix`.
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

    /// First index of byte `byte`, or -1 if absent.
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

    /// First byte index where `needle` occurs, or -1 if absent (naive O(n*m) window scan; a byte search,
    /// which vectorizes, for a one-byte needle).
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

    /// True when `needle` occurs as a substring.
    pub const fn contains(self: &str, needle: str) bool
        ensures |r| !r || needle.len() <= self.len()
    {
        return self.find(needle) >= 0;
    }

    // --- trim (returns sub-views; no allocation) -----------------------------------------------.

    /// The view with leading ASCII whitespace (space, tab, newline, carriage return) removed.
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

    /// The view with trailing ASCII whitespace removed.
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

    /// The view with ASCII whitespace removed from both ends.
    pub const fn trim<'a>(self: &str<'a>) str<'a>
        ensures |r| r.len() <= self.len()
        ensures |r| utf8_valid_from(self.view(), 0) ==> utf8_valid_from(r.view(), 0)
    {
        let t = self.trim_start();
        return t.trim_end();
    }

    // --- UTF-8 queries -------------------------------------------------------------------------.

    /// Number of UTF-8 scalar values: every byte that is not a 0b10xxxxxx continuation starts one.
    /// (Assumes valid UTF-8; pair with `is_valid_utf8` if the source is untrusted.)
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

    /// True if the bytes are well-formed UTF-8 (Unicode Table 3-7): no overlong encoding, no
    /// surrogate scalar (U+D800..U+DFFF), no scalar above U+10FFFF, and no truncated sequence.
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
            // The second byte's range carries the overlong, surrogate and U+10FFFF limits; every
            // later byte is a plain 0x80..=0xBF continuation.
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
                // A continuation byte as a leader, C0/C1 (always overlong), or F5..FF.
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

    /// Allocate an owning String holding a copy of this view's bytes.
    pub fn to_string(self: &str) String {
        let mut out = String::with_capacity(self.len);
        out.push_str(*self);
        return out;
    }
}

// A view of bytes nothing writes while it lives (`from_raw`'s contract): another thread may read them.
unsafe extend str as Send {}
unsafe extend str as Sync {}

// Standard-interface conformances. `eq`/`cmp` take `other: &str` (the `&Self` convention), so `str` works
// behind `T: Eq`/`T: Ord` bounds and the `==`/`<` operators dispatch to it.
extend str as Eq {
    /// The same bytes.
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

/// The lexicographic order of byte sequences (`seq_less` of `u8`): the sign of a `memcmp` of them, which the
/// prover's model of `memcmp` gives.
pub spec fn bytes_less(a: Seq<u8>, b: Seq<u8>) bool {
    return seq_less(a, b);
}

/// Byte sequences `a` and `b` whose first `n` bytes, `n` at most both lengths, decide where they differ:
/// their order is those bytes' (`bytes_less`), and where those are the same, the shorter is less and
/// equal lengths are the same sequence.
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
    /// The bytes' lexicographic order (`seq_less`).
    spec fn less(self: &str, other: &str) bool {
        return seq_less(self.view(), other.view());
    }

    /// Lexicographic byte comparison: <0 if self < other, 0 if equal, >0 if self > other. Shorter strings
    /// sort before longer ones sharing their prefix.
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

    /// The bytes, then a 0xFF terminator that no UTF-8 text contains, so the boundary between two
    /// strings of a key is part of what the hasher sees.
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
    /// The empty view (a null, zero-length `str`).
    pub const fn default() str<'static> {
        return str { ptr: null, len: 0 };
    }
}

// Index conformance: `s[i]` borrows the byte at `i`; `s[lo..hi]`; any range form, `..=` including the
// end byte, an open end meaning `len()`: is the sub-view `slice(lo, hi)`. Byte-addressed: bounds past
// `len` panic, and the caller keeps them on UTF-8 boundaries, exactly like `byte_at`/`slice`.
// No IndexMut: a `str` is a read-only view. The byte and the sub-view borrow what the view borrows.
extend str as Len {
    /// Number of bytes in the view. `s.len()` is the accessor for the private `len` field.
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

// --- iterators -----------------------------------------------------------------------------------
// Borrowing cursors over a `str`. Each holds a copy of the (ptr, len) view, so the borrowed bytes must
// outlive the iterator (the same borrowing contract as `Vector::iter`). Bind the source first: iterating a
// TEMPORARY (`for c in make_string().chars() { .. }`) reads freed memory once the temporary is dropped at
// the end of the construction expression: bind it to a `let` whose scope covers the loop. They live in
// this module (alongside `str`), so no prelude header cycle arises.

/// Iterator over the bytes of a `str`.
pub struct Bytes<'a> {
    pub s: str<'a>,
    pub i: usize,
}
/// Iterator over the Unicode scalars of a `str` (assumes valid UTF-8).
pub struct Chars<'a> {
    pub s: str<'a>,
    pub i: usize,
}
/// Iterator over the pieces of a `str` between occurrences of a separator; an empty input yields one
/// empty piece.
pub struct Split<'a> {
    pub s: str<'a>,
    pub i: usize,
    pub sep: str<'a>,
}
/// Iterator over the lines of a `str` without their terminators (`\n` or `\r\n`).
pub struct Lines<'a> {
    pub s: str<'a>,
    pub i: usize,
}

extend str {
    /// Iterate the raw bytes (`u8`).
    pub const fn bytes<'a>(self: &str<'a>) Bytes<'a>
        ensures |r| r.s.view() == self.view() && r.i == 0
    {
        return Bytes { s: self.slice(0, self.len), i: 0 };
    }

    /// Iterate Unicode scalar values (`u32` code points), decoding UTF-8. Assumes valid UTF-8; a
    /// malformed leading byte yields U+FFFD and advances one byte.
    pub const fn chars<'a>(self: &str<'a>) Chars<'a>
        ensures |r| r.s.view() == self.view() && r.i == 0
    {
        return Chars { s: self.slice(0, self.len), i: 0 };
    }

    /// Iterate the sub-views separated by `sep`. An empty `sep` yields the whole view once; adjacent or
    /// edge separators produce empty views.
    pub const fn split<'a>(self: &str<'a>, sep: str<'a>) Split<'a>
        ensures |r| r.s.view() == self.view() && r.i == 0 && r.sep.view() == sep.view()
    {
        return Split { s: self.slice(0, self.len), i: 0, sep: sep };
    }

    /// Iterate lines split on '\n', dropping a trailing '\r' (so "\r\n" works). A final newline does not
    /// yield a trailing empty line.
    pub const fn lines<'a>(self: &str<'a>) Lines<'a>
        ensures |r| r.s.view() == self.view() && r.i == 0
    {
        return Lines { s: self.slice(0, self.len), i: 0 };
    }

    // --- string -> number parsing ----------------------------------------------------------------
    // Whole-string parses: the entire view must be `[+|-]digits` (no surrounding whitespace; trim
    // first). Radix forms accept 2..=36 with case-insensitive digits. Empty input, a stray sign,
    // an invalid digit, or overflow all yield `None`.

    /// Parse an unsigned integer in `radix` (2..=36) with an optional leading `+`; None on an empty string,
    /// a bad digit, or overflow.
    pub const fn parse_u64_radix(self: &str, radix: u32) Option<u64> {
        let mut start: usize = 0;
        if self.len > 0 && self.byte_at(0) == b'+' {
            start = 1;
        }
        return __str_digits_u64(self, radix, start);
    }

    /// Parse a signed integer in `radix` (2..=36) with an optional sign; None on an empty string, a bad
    /// digit, or overflow.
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
                // |i64::MIN| = 2^63 is spellable only with the sign; a wrapping negate avoids overflow.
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

    /// `parse_u64_radix(10)`.
    pub const fn parse_u64(self: &str) Option<u64> {
        return self.parse_u64_radix(10);
    }
    /// `parse_i64_radix(10)`.
    pub const fn parse_i64(self: &str) Option<i64> {
        return self.parse_i64_radix(10);
    }
    /// Decimal parse into usize; None on overflow for the target width.
    pub const fn parse_usize(self: &str) Option<usize> {
        return switch self.parse_u64() {
            Some(v) => switch v <= usize::MAX as u64 {
                true => Some(v as usize),
                false => None,
            },
            None => Option::<usize>::None,
        };
    }
    /// Decimal parse into isize; None on overflow for the target width.
    pub const fn parse_isize(self: &str) Option<isize> {
        return switch self.parse_i64() {
            Some(v) => switch v >= isize::MIN as i64 && v <= isize::MAX as i64 {
                true => Some(v as isize),
                false => None,
            },
            None => Option::<isize>::None,
        };
    }
    /// Decimal parse; None when the value does not fit.
    pub const fn parse_u32(self: &str) Option<u32> {
        return switch self.parse_u64() {
            Some(v) => switch v <= 0xFFFF_FFFFu64 {
                true => Some(v as u32),
                false => None,
            },
            None => Option::<u32>::None,
        };
    }
    /// Decimal parse; None when the value does not fit.
    pub const fn parse_u16(self: &str) Option<u16> {
        return switch self.parse_u64() {
            Some(v) => switch v <= 65535 {
                true => Some(v as u16),
                false => None,
            },
            None => Option::<u16>::None,
        };
    }
    /// Decimal parse; None when the value does not fit.
    pub const fn parse_u8(self: &str) Option<u8> {
        return switch self.parse_u64() {
            Some(v) => switch v <= 255 {
                true => Some(v as u8),
                false => None,
            },
            None => Option::<u8>::None,
        };
    }
    /// Decimal parse; None when the value does not fit.
    pub const fn parse_i32(self: &str) Option<i32> {
        return switch self.parse_i64() {
            Some(v) => switch v >= -2_147_483_648 && v <= 2_147_483_647 {
                true => Some(v as i32),
                false => None,
            },
            None => Option::<i32>::None,
        };
    }
    /// Decimal parse; None when the value does not fit.
    pub const fn parse_i16(self: &str) Option<i16> {
        return switch self.parse_i64() {
            Some(v) => switch v >= -32_768 && v <= 32_767 {
                true => Some(v as i16),
                false => None,
            },
            None => Option::<i16>::None,
        };
    }
    /// Decimal parse; None when the value does not fit.
    pub const fn parse_i8(self: &str) Option<i8> {
        return switch self.parse_i64() {
            Some(v) => switch v >= -128 && v <= 127 {
                true => Some(v as i8),
                false => None,
            },
            None => Option::<i8>::None,
        };
    }

    /// Decimal float: `[+|-] digits [. digits] [(e|E) [+|-] digits]`, correctly rounded (to nearest,
    /// ties to even), so it agrees with the C compiler's reading of the same literal. Up to 19
    /// significant digits and a power of ten within 10^22 take one exact IEEE operation; anything else
    /// takes exact decimal arithmetic (`DecDigits`).
    pub const fn parse_f64(self: &str) Option<f64> {
        let mut dec = DecDigits { d: Array::<u8, 800>::new(), nd: 0, dp: 0, trunc: false };
        let mut neg = false;
        if !self.parse_decimal(&mut dec, &mut neg) {
            return None;
        }
        let mut v: f64 = 0.0;
        let mut exact = false;
        if dec.nd <= 19 {
            let mut mant: u64 = 0;
            for k in 0..dec.nd {
                mant = mant * 10 + dec.d[k] as u64;
            }
            let e10 = dec.dp - dec.nd as i64;
            if mant <= 1u64 << 53 && e10 >= -22 && e10 <= 22 {
                // Both operands are exact (every power of ten up to 10^22 is a double), so the one
                // multiply or divide is the only rounding.
                let mut p: f64 = 1.0;
                let mut k: i64 = 0;
                while k < e10 || k < 0 - e10 {
                    p = p * 10.0;
                    k += 1;
                }
                v = if e10 < 0 {
                    mant as f64 / p
                } else {
                    mant as f64 * p
                };
                exact = true;
            }
        }
        if !exact {
            v = StrF64Bits { u: dec.to_bits(52, 11) }.f;
        }
        if neg {
            v = -v;
        }
        return Some(v);
    }

    /// The f32 twin of `parse_f64`, rounded once from the decimal text (a detour through f64 would
    /// round twice).
    pub const fn parse_f32(self: &str) Option<f32> {
        let mut dec = DecDigits { d: Array::<u8, 800>::new(), nd: 0, dp: 0, trunc: false };
        let mut neg = false;
        if !self.parse_decimal(&mut dec, &mut neg) {
            return None;
        }
        let mut v: f32 = 0.0;
        let mut exact = false;
        if dec.nd <= 19 {
            let mut mant: u64 = 0;
            for k in 0..dec.nd {
                mant = mant * 10 + dec.d[k] as u64;
            }
            let e10 = dec.dp - dec.nd as i64;
            if mant <= 1u64 << 24 && e10 >= -10 && e10 <= 10 {
                // Every power of ten up to 10^10 is exact in f32.
                let mut p: f32 = 1.0;
                let mut k: i64 = 0;
                while k < e10 || k < 0 - e10 {
                    p = p * 10.0;
                    k += 1;
                }
                v = if e10 < 0 {
                    mant as f32 / p
                } else {
                    mant as f32 * p
                };
                exact = true;
            }
        }
        if !exact {
            v = StrF32Bits { u: dec.to_bits(23, 8) as u32 }.f;
        }
        if neg {
            v = -v;
        }
        return Some(v);
    }

    // The float grammar of `parse_f64` read into `dec` (trailing zeros trimmed) and `neg`; false when the
    // text does not match it.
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
                // A leading zero only moves the point after the dot.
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

union StrF64Bits {
    pub u: u64,
    pub f: f64,
}

union StrF32Bits {
    pub u: u32,
    pub f: f32,
}

// Digits kept exactly by the decimal slow path. 800 covers every digit that can decide the rounding of
// an f64 (the longest exact binary fraction has 767 significant digits); digits past it only set `trunc`,
// which still settles an apparent tie upward.
const DEC_DIGITS: usize = 800;

// For a decimal point at dp (value below 10^dp), a power of two that keeps the value at least 1/2 after
// dividing by it (from Go's strconv, like the algorithm below).
const DEC_POW2: [i64; 9] = [1, 3, 6, 9, 13, 16, 19, 23, 26];

// Exact decimal arithmetic for correctly rounded float parsing: the simple decimal conversion algorithm
// of Go's strconv. The value is 0.d[0]d[1]..d[nd-1] * 10^dp with digit values 0..=9 and no leading or
// trailing zero digit; nd == 0 is zero. It is scaled by exact powers of two into [1/2, 1), then shifted
// by the significand width, and the integer part is rounded to nearest even.
// (Fields `pub` only so the parser methods on `str` reach them; the type itself is module-private.)
struct DecDigits {
    pub d: Array<u8, 800>,
    pub nd: usize,
    pub dp: i64,
    pub trunc: bool, // nonzero digits were dropped past DEC_DIGITS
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

    // Divide by 2^k, 1 <= k <= 60 (so n * 10 below stays within 64 bits). Requires a nonzero value.
    const fn shr(self: &mut DecDigits, k: u64) {
        let mut r: usize = 0;
        let mut w: usize = 0;
        let mut n: u64 = 0;
        // Enough leading digits to produce the first output digit.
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

    // Multiply by 2^k, 1 <= k <= 60: the carry stays below 2^60, so n stays within 64 bits. The product
    // is written least significant digit first from the end of `out` (at most 19 digits longer).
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

    // Multiply by 2^k (k > 0) or divide by 2^-k (k < 0), in steps of at most 60 bits.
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

    // Whether cutting the digits at index i rounds up: past the half, or exactly at it with an odd digit
    // before the cut or dropped nonzero digits after it.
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

    // The integer part, rounded to nearest even. The caller keeps it below 2^64.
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

    // The IEEE binary encoding (sign bit clear) with `mbits` stored fraction bits and `ebits` exponent
    // bits, correctly rounded; infinity past the largest finite value. Consumes the digits.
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
        // Scale into [1/2, 1), tracking the binary exponent.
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
        // [1/2, 1) is [1, 2) one exponent down.
        exp -= 1;
        if exp < bias + 1 {
            // Subnormal: denormalize to the minimum exponent.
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
            // Rounding carried into a new bit.
            mant = mant >> 1;
            exp += 1;
            if exp - bias >= emask as i64 {
                return inf;
            }
        }
        if (mant & 1u64 << mbits) == 0 {
            // No implicit bit: a subnormal, encoded with a zero exponent field.
            exp = bias;
        }
        return mant & (1u64 << mbits) - 1 | ((exp - bias) as u64 & emask) << mbits;
    }
}

// Digits of `s` in `[start, s.len)` in `radix`, all consumed exactly.
// `None` on radix outside 2..=36, empty digit run, an invalid digit, or u64 overflow.
const fn __str_digits_u64(s: &str, radix: u32, start: usize) Option<u64> {
    if radix < 2 || radix > 36 || start >= s.len() {
        return None;
    }
    let r = radix as u64;
    let mut acc: u64 = 0;
    let mut i = start;
    while i < s.len() {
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
            // Would overflow u64.
            return None;
        }
        acc = acc * r + dv;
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
            // A continuation byte or 5+ byte leader: not a valid start.
            return Some(0xFFFD);
        }
        if n > self.s.len() - self.i {
            // Truncated sequence at the end of the view.
            self.i = self.i + 1;
            return Some(0xFFFD);
        }
        let mut k: usize = 1;
        while k < n
            invariant 1 <= k && k <= n && n <= self.s.len() - self.i
        {
            let cb = self.s.byte_at(self.i + k);
            if (cb & 0xC0) != 0x80 {
                // A non-continuation byte where one is required: malformed.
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

// `{}` formats a str natively; the INTERFACE fact exists for `V: Format` bounds (reflection).
extend str as Format {
    pub fn fmt(self: &str) String {
        return format("{}", *self);
    }
}
