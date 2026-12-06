// `str::is_valid_utf8` against Unicode Table 3-7: the boundary scalars of every byte-length class,
// the excluded overlong, surrogate and above-U+10FFFF forms, truncation and bad continuations, plus a
// decode-and-range reference proved equal to `is_valid_utf8` for every byte sequence of every length.

import std::str as str_mod;

const fn ok(s: []u8) bool {
    return (unsafe str::from_raw(s.ptr, s.len)).is_valid_utf8();
}

// Reference: decode each sequence by its bit pattern, then reject what Table 3-7 excludes.
const fn reference(s: []u8) bool
    ensures |r| r == str_mod::utf8_valid_from(s.view(), 0)
    panics if false
    decreases 0
{
    let mut i: usize = 0;
    while i < s.len
        invariant i <= s.len
        invariant str_mod::utf8_valid_from(s.view(), 0) == str_mod::utf8_valid_from(s.view(), i as int)
        decreases s.len - i
    {
        let b = s[i];
        if b < 0x80 {
            assert str_mod::utf8_seq_len(s.view(), i as int) == 1 by {};
            i += 1;
            continue;
        }
        if (b & 0xE0) == 0xC0 {
            if s.len - i < 2 {
                assert str_mod::utf8_seq_len(s.view(), i as int) == 0 by {};
                return false;
            }
            let c1 = s[i + 1];
            if (c1 & 0xC0) != 0x80 {
                assert str_mod::utf8_seq_len(s.view(), i as int) == 0 by {};
                return false;
            }
            let cp = (b & 0x1F) as u32 << 6 | (c1 & 0x3F) as u32;
            if cp < 0x80 {
                assert str_mod::utf8_seq_len(s.view(), i as int) == 0 by {};
                return false;
            }
            assert str_mod::utf8_seq_len(s.view(), i as int) == 2 by {};
            i += 2;
        } else if (b & 0xF0) == 0xE0 {
            if s.len - i < 3 {
                assert str_mod::utf8_seq_len(s.view(), i as int) == 0 by {};
                return false;
            }
            let c1 = s[i + 1];
            let c2 = s[i + 2];
            if (c1 & 0xC0) != 0x80 || (c2 & 0xC0) != 0x80 {
                assert str_mod::utf8_seq_len(s.view(), i as int) == 0 by {};
                return false;
            }
            let cp = (b & 0x0F) as u32 << 12 | (c1 & 0x3F) as u32 << 6 | (c2 & 0x3F) as u32;
            if cp < 0x800 || cp >= 0xD800 && cp <= 0xDFFF {
                assert str_mod::utf8_seq_len(s.view(), i as int) == 0 by {};
                return false;
            }
            assert str_mod::utf8_seq_len(s.view(), i as int) == 3 by {};
            i += 3;
        } else if (b & 0xF8) == 0xF0 {
            if s.len - i < 4 {
                assert str_mod::utf8_seq_len(s.view(), i as int) == 0 by {};
                return false;
            }
            let c1 = s[i + 1];
            let c2 = s[i + 2];
            let c3 = s[i + 3];
            if (c1 & 0xC0) != 0x80 || (c2 & 0xC0) != 0x80 || (c3 & 0xC0) != 0x80 {
                assert str_mod::utf8_seq_len(s.view(), i as int) == 0 by {};
                return false;
            }
            let cp = (b & 0x07) as u32 << 18 | (c1 & 0x3F) as u32 << 12 | (c2 & 0x3F) as u32 << 6 | (c3 & 0x3F) as u32;
            if cp < 0x10000 || cp > 0x10FFFF {
                assert str_mod::utf8_seq_len(s.view(), i as int) == 0 by {};
                return false;
            }
            assert str_mod::utf8_seq_len(s.view(), i as int) == 4 by {};
            i += 4;
        } else {
            assert str_mod::utf8_seq_len(s.view(), i as int) == 0 by {};
            return false;
        }
    }
    return true;
}

// The build proves `str::is_valid_utf8` equal to the decode-and-range reference on every `str` of every
// length (both satisfy `utf8_valid_from(view, 0)`).
lemma matches_reference_for_every_str(s: str)
    ensures s.is_valid_utf8() == str_mod::utf8_valid_from(s.view(), 0)
{}

lemma reference_matches_spec_for_every_slice(b: []u8)
    ensures reference(b) == str_mod::utf8_valid_from(b.view(), 0)
{}

@test
fn accepts_boundary_scalars() {
    assert(ok(b""), "empty");
    assert(ok(b"plain ASCII \x00\x7F"), "ASCII with NUL and DEL");
    assert(ok(b"\xC2\x80"), "U+0080");
    assert(ok(b"\xDF\xBF"), "U+07FF");
    assert(ok(b"\xE0\xA0\x80"), "U+0800");
    assert(ok(b"\xED\x9F\xBF"), "U+D7FF");
    assert(ok(b"\xEE\x80\x80"), "U+E000");
    assert(ok(b"\xEF\xBF\xBF"), "U+FFFF");
    assert(ok(b"\xF0\x90\x80\x80"), "U+10000");
    assert(ok(b"\xF4\x8F\xBF\xBF"), "U+10FFFF");
    assert("a\u{E9}\u{20AC}\u{1F600}z".is_valid_utf8(), "mixed 1 to 4 byte literal");
}

@test
fn rejects_excluded_forms() {
    assert(!ok(b"\xC0\x80"), "overlong NUL");
    assert(!ok(b"\xC1\xBF"), "overlong U+007F");
    assert(!ok(b"\xE0\x80\x80"), "overlong 3-byte U+0000");
    assert(!ok(b"\xE0\x9F\xBF"), "overlong U+07FF");
    assert(!ok(b"\xF0\x80\x80\x80"), "overlong 4-byte U+0000");
    assert(!ok(b"\xF0\x8F\xBF\xBF"), "overlong U+FFFF");
    assert(!ok(b"\xED\xA0\x80"), "surrogate U+D800");
    assert(!ok(b"\xED\xBF\xBF"), "surrogate U+DFFF");
    assert(!ok(b"\xF4\x90\x80\x80"), "U+110000");
    assert(!ok(b"\xF5\x80\x80\x80"), "lead F5");
    assert(!ok(b"\xFF"), "lead FF");
    assert(!ok(b"\x80"), "lone continuation");
    assert(!ok(b"a\xC2"), "truncated 2-byte");
    assert(!ok(b"\xE2\x82"), "truncated 3-byte");
    assert(!ok(b"\xF0\x9F\x98"), "truncated 4-byte");
    assert(!ok(b"\xC2\x41"), "ASCII as second byte");
    assert(!ok(b"\xE2\x82\x28"), "ASCII as third byte");
    assert(!ok(b"\xF0\x9F\x98\x28"), "ASCII as fourth byte");
}
