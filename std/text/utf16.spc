// UTF-8 to UTF-16 and back. `encode` and `encode_into` take well-formed UTF-8 (Unicode Table 3-7) and
// write UTF-16 code units; `decode` takes UTF-16 and appends UTF-8 to a String. Ill-formed input stops the
// conversion with the offset of the first bad sequence, and the output keeps what it held before the call.
// No operating-system access; the result is the same on every target.

import std::spec::seq as *;

/// Why `encode` or `encode_into` stopped.
@derive(Eq, Format)
pub enum EncodeError {
    /// The bytes that start at this byte offset are not well-formed UTF-8.
    InvalidUtf8(usize),
    /// The caller's buffer holds fewer code units than the text needs.
    BufferTooSmall,
}

/// Why `decode` stopped: the code unit at `offset` is a surrogate without its pair.
@derive(Eq, Format)
pub struct DecodeError {
    pub offset: usize,
}

/// Append the UTF-16 code units of `s` to `out`. At most one allocation: `out` reserves `s.len()` units,
/// the most the text can need. On error `out` keeps its previous contents.
pub fn encode<A: Allocator>(s: str, out: &mut Vector<u16, A>) Result<Unit, EncodeError>
    panics if out.view().len() + s.len() as int > Vector::<u16, A>::max_len()
    ensures |r| r.is_err() ==> out.view() == old(out.view())
    ensures |r| r.is_ok() ==> out.view().len() >= old(out.view()).len() && out.view().len() <= old(out.view()).len() + s.len() as int && out.view().take(
        old(out.view()).len(),
    ) == old(out.view())
    ensures |r| switch r {
        Err(InvalidUtf8(off)) => off < s.len(),
        _ => true,
    }
{
    ghost let v0 = out.view();
    let start = out.len();
    out.reserve(s.len());
    let mut i: usize = 0;
    // Each pass consumes at least one byte.
    while i < s.len()
        invariant i <= s.len()
        invariant out.view().len() >= start as int && out.view().len() <= start as int + i as int
        invariant out.view().take(start as int) == v0
        decreases s.len() - i
    {
        let (c, n) = scalar_at(s, i);
        if n == 0 {
            out.truncate(start);
            return Err(InvalidUtf8(i));
        }
        ghost let vp = out.view();
        if c < 0x10000 {
            out.push(c as u16);
            take_push(vp, start as int, c as u16);
        } else {
            let hi = high_surrogate(c);
            let lo = low_surrogate(c);
            out.push(hi);
            take_push(vp, start as int, hi);
            ghost let vm = out.view();
            out.push(lo);
            take_push(vm, start as int, lo);
        }
        i += n;
    }
    return Ok(Unit {});
}

/// Write the UTF-16 code units of `s` to the start of `out`: the count written. `out.len() >= s.len()`
/// always suffices. On error the units of `out` past the valid prefix are unspecified.
pub const fn encode_into(s: str, out: []mut u16) Result<usize, EncodeError>
    ensures |r| switch r {
        Ok(k) => k <= out.len() && k <= s.len(),
        Err(InvalidUtf8(off)) => off < s.len(),
        Err(BufferTooSmall) => true,
    }
    panics if false
{
    let mut i: usize = 0;
    let mut k: usize = 0;
    // Each pass consumes at least one byte.
    while i < s.len()
        invariant i <= s.len() && k <= out.len() && k <= i
        decreases s.len() - i
    {
        let (c, n) = scalar_at(s, i);
        if n == 0 {
            return Err(InvalidUtf8(i));
        }
        if c < 0x10000 {
            if k == out.len() {
                return Err(BufferTooSmall);
            }
            out[k] = c as u16;
            k += 1;
        } else {
            if out.len() - k < 2 {
                return Err(BufferTooSmall);
            }
            out[k] = high_surrogate(c);
            out[k + 1] = low_surrogate(c);
            k += 2;
        }
        i += n;
    }
    return Ok(k);
}

/// Append the UTF-8 form of the UTF-16 code units `units` to `out`. On error `out` keeps its previous
/// contents.
pub fn decode<A: Allocator>(units: []u16, out: &mut String<A>) Result<Unit, DecodeError>
    panics if out.view().len() + 3 * units.len() as int + 4 >= (1usize << sizeof(usize) * 8 - 1) as int
    ensures |r| r.is_err() ==> out.view() == old(out.view())
    ensures |r| r.is_ok() ==> out.view().len() >= old(out.view()).len() && out.view().len() <= old(out.view()).len() + 3 * units.len() as int && out.view().take(
        old(out.view()).len(),
    ) == old(out.view())
    ensures |r| switch r {
        Err(e) => e.offset < units.len(),
        Ok(_) => true,
    }
{
    ghost let v0 = out.view();
    let start = out.len();
    out.reserve(units.len());
    let mut i: usize = 0;
    // Each pass consumes one or two units.
    while i < units.len()
        invariant i <= units.len()
        invariant out.view().len() >= start as int && out.view().len() <= start as int + 3 * i as int
        invariant out.view().take(start as int) == v0
        decreases units.len() - i
    {
        let u = units[i] as u32;
        ghost let vp = out.view();
        if u < 0x80 {
            out.push_byte(u as u8);
            take_push(vp, start as int, u as u8);
            i += 1;
            continue;
        }
        if u < 0xD800 || u > 0xDFFF {
            out.push(u);
            take_concat(vp, utf8(u), start as int);
            i += 1;
            continue;
        }
        let paired = u <= 0xDBFF && i + 1 < units.len() && units[i + 1] >= 0xDC00 && units[i + 1] <= 0xDFFF;
        if !paired {
            out.truncate(start);
            return Err(DecodeError { offset: i });
        }
        let cp = 0x10000 + (u - 0xD800 << 10 | units[i + 1] as u32 - 0xDC00);
        out.push(cp);
        take_concat(vp, utf8(cp), start as int);
        i += 2;
    }
    return Ok(Unit {});
}

// The scalar value whose UTF-8 sequence starts at byte `i` of `s`, and the sequence's length: 0 when the
// bytes at `i` are not well-formed (an overlong form, a surrogate, a value above U+10FFFF, a stray
// continuation byte or a truncated sequence). The second byte's range carries the overlong, surrogate and
// U+10FFFF limits; every later byte is a plain continuation.
const fn scalar_at(s: str, i: usize) (u32, usize)
    requires i < s.len()
    ensures |r| r.1 <= s.len() - i
    ensures |r| r.1 == 0 || r.1 >= 1 && r.1 <= 4
    ensures |r| r.1 >= 1 && r.1 <= 3 ==> r.0 < 0x10000 && (r.0 < 0xD800 || r.0 > 0xDFFF)
    ensures |r| r.1 == 4 ==> 0x10000 <= r.0 && r.0 <= 0x10FFFF
    panics if false
{
    let b = s.byte_at(i) as u32;
    if b < 0x80 {
        return (b, 1);
    }
    let mut n: usize = 0;
    let mut lo: u32 = 0x80;
    let mut hi: u32 = 0xBF;
    let mut c: u32 = 0;
    if b >= 0xC2 && b <= 0xDF {
        n = 2;
        c = b & 0x1F;
    } else if b >= 0xE0 && b <= 0xEF {
        n = 3;
        c = b & 0x0F;
        if b == 0xE0 {
            lo = 0xA0;
        } else if b == 0xED {
            hi = 0x9F;
        }
    } else if b >= 0xF0 && b <= 0xF4 {
        n = 4;
        c = b & 0x07;
        if b == 0xF0 {
            lo = 0x90;
        } else if b == 0xF4 {
            hi = 0x8F;
        }
    } else {
        return (0, 0);
    }
    if n > s.len() - i {
        return (0, 0);
    }
    let b1 = s.byte_at(i + 1) as u32;
    if b1 < lo || b1 > hi {
        return (0, 0);
    }
    c = c << 6 | b1 & 0x3F;
    for k in 2..n
        invariant n == 2 ==> c <= 0x7FF
        invariant n == 3 && k == 2 ==> c <= 0x3FF && (c < 0x360 || c >= 0x380)
        invariant n == 3 && k == 3 ==> c <= 0xFFFF && (c < 0xD800 || c > 0xDFFF)
        invariant n == 4 && k == 2 ==> 0x10 <= c && c <= 0x10F
        invariant n == 4 && k == 3 ==> 0x400 <= c && c <= 0x43FF
        invariant n == 4 && k == 4 ==> 0x10000 <= c && c <= 0x10FFFF
    {
        let bk = s.byte_at(i + k) as u32;
        if (bk & 0xC0) != 0x80 {
            return (0, 0);
        }
        c = c << 6 | bk & 0x3F;
    }
    return (c, n);
}

const fn high_surrogate(c: u32) u16
    requires 0x10000 <= c && c <= 0x10FFFF
    ensures |r| r == (0xD800 | c - 0x10000 >> 10) as u16 && 0xD800 <= r && r <= 0xDBFF
    panics if false
{
    return (0xD800 | c - 0x10000 >> 10) as u16;
}

const fn low_surrogate(c: u32) u16
    requires 0x10000 <= c && c <= 0x10FFFF
    ensures |r| r == (0xDC00 | c - 0x10000 & 0x3FF) as u16 && 0xDC00 <= r && r <= 0xDFFF
    panics if false
{
    return (0xDC00 | c - 0x10000 & 0x3FF) as u16;
}

// Appending an element past `k` keeps the first `k` elements unchanged.
lemma take_push<T>(s: Seq<T>, k: int, v: T)
    requires 0 <= k && k <= s.len()
    ensures s.push(v).take(k) == s.take(k)
{}

// Concatenating a suffix past `k` keeps the first `k` elements unchanged.
lemma take_concat<T>(a: Seq<T>, b: Seq<T>, k: int)
    requires 0 <= k && k <= a.len()
    ensures a.concat(b).take(k) == a.take(k)
{}

// The pair `encode` writes for a supplementary scalar value is a high and a low surrogate, from which
// `decode` computes that value back.
lemma surrogates_round_trip(c: u32)
    requires 0x10000 <= c && c <= 0x10FFFF
    ensures 0xD800 <= high_surrogate(c) && high_surrogate(c) <= 0xDBFF
    ensures 0xDC00 <= low_surrogate(c) && low_surrogate(c) <= 0xDFFF
    ensures 0x10000 + (high_surrogate(c) as u32 - 0xD800 << 10 | low_surrogate(c) as u32 - 0xDC00) == c
{}
