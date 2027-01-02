// Owned, growable UTF-8 string (`String<A = Global>`) with small-string optimization (SSO).
// Stores up to `sizeof(StringLarge) - 1` bytes inline and transitions to allocator `A` beyond
// that threshold, using the high bit of the trailing discriminant byte to distinguish heap vs
// inline storage. Also declares the `format`/`print`/`println`/`eprint`/`eprintln` builtins.

import std::spec::seq as *;

extern "C" {
    fn memcpy(dst: *mut void, src: *const void, n: usize) *mut void;
    fn memmove(dst: *mut void, src: *const void, n: usize) *mut void;
    fn memcmp(a: *const void, b: *const void, n: usize) i32;
    fn memset(dst: *mut void, c: i32, n: usize) *mut void;
    fn strlen(s: *const char) usize;
    fn putchar(c: i32) i32;
    fn puts(s: *const char) i32;
    fn snprintf(buf: *mut char, n: usize, fmt: *const char, ...) i32;
    type FILE;
    fn fputc(c: i32, f: *mut FILE) i32;
    fn fwrite(p: *const void, size: usize, n: usize, f: *mut FILE) usize;
}

@platform(macos | ios)
extern "C" "stdio.h" {
    @import("__stdoutp")
    static mut c_stdout: *mut FILE;
    @import("__stderrp")
    static mut c_stderr: *mut FILE;
}
@platform(linux | android)
extern "C" "stdio.h" {
    @import("stdout")
    static mut c_stdout: *mut FILE;
    @import("stderr")
    static mut c_stderr: *mut FILE;
}
@platform(wasm)
extern "C" {
    fn sc_stdio_stream(fd: i32) *mut FILE;
}
@platform(windows)
extern "C" "stdio.h" {
    fn __acrt_iob_func(i: u32) *mut FILE;
}

@platform(macos | ios | linux | android)
fn std_out() *mut FILE {
    return unsafe c_stdout;
}
@platform(macos | ios | linux | android)
fn std_err() *mut FILE {
    return unsafe c_stderr;
}
@platform(wasm)
fn std_out() *mut FILE {
    return unsafe sc_stdio_stream(1);
}
@platform(wasm)
fn std_err() *mut FILE {
    return unsafe sc_stdio_stream(2);
}
@platform(windows)
fn std_out() *mut FILE {
    return unsafe __acrt_iob_func(1);
}
@platform(windows)
fn std_err() *mut FILE {
    return unsafe __acrt_iob_func(2);
}

// Heap-backed representation of `String<A>` when length exceeds `SSO_CAP`.
// `cap` has `LARGE_BIT` (MSB) set; that MSB overlaps `StringSmall.len`'s high bit (`>= 0x80`) as tag.
struct StringLarge {
    @owned
    pub ptr: *mut u8, // heap UTF-8 buffer allocated via `A`
    pub len: usize, // live byte length (`<= cap - LARGE_BIT`)
    pub cap: usize, // `LARGE_BIT | actual_capacity` (MSB distinguishes heap from SSO)
}

// Derived from pointer width so 32-bit targets (wasm32) keep the discriminant byte aligned with `cap` MSB.
const SSO_CAP: usize = sizeof(StringLarge) - 1;
const LARGE_BIT: usize = 1 << sizeof(usize) * 8 - 1;

// `data` uses `sizeof(StringLarge) - 1` instead of `SSO_CAP` so cross-module const lowering folds without resolving consts.
struct StringSmall {
    pub data: [u8; sizeof(StringLarge) - 1],
    pub len: u8,
}

// Tagged union selecting inline SSO (`small.len < 0x80`) vs heap (`small.len >= 0x80`, i.e., `large.cap` MSB set).
union StringRepr {
    pub large: StringLarge,
    pub small: StringSmall,
}

/// Owned, growable UTF-8 string with inline small-string optimization.
///
/// Short strings live inline without allocation; longer strings allocate through `A`.
/// Not NUL-terminated (use [`String::cstr`] when passing to C APIs).
///
/// Examples:
///
/// ```superc
/// let mut s = String::from_str("hello");
/// s.push_str(", world");
/// assert(s.eq_str("hello, world"));
/// assert(s.len() == 12);
/// ```
pub struct String<A: Allocator = Global>
    invariant self.repr.small.len < 0x80 ==> self.repr.small.len as usize <= SSO_CAP
    invariant self.repr.small.len >= 0x80 ==> self.repr.large.cap >= LARGE_BIT && self.repr.large.len <= self.repr.large.cap - LARGE_BIT && A::owns(
        self.repr.large.ptr,
        self.repr.large.cap - LARGE_BIT,
        1,
    )
    invariant self.repr.small.len >= 0x80 ==> block(self.repr.large.ptr).len() == (self.repr.large.cap - LARGE_BIT) as int
{
    repr: StringRepr,
    alloc: A,
}

unsafe extend<A: Allocator> String<A> as Zeroable {}
unsafe extend<A: Allocator + Send> String<A> as Send {}

unsafe extend<A: Allocator + Sync> String<A> as Sync {}

const DEC_PAIRS: str<'static> = "00010203040506070809101112131415161718192021222324252627282930313233343536373839404142434445464748495051525354555657585960616263646566676869707172737475767778798081828384858687888990919293949596979899";

const POW10_U64: [u64; 20] = [
    1,
    10,
    100,
    1000,
    10000,
    100000,
    1000000,
    10000000,
    100000000,
    1000000000,
    10000000000,
    100000000000,
    1000000000000,
    10000000000000,
    100000000000000,
    1000000000000000,
    10000000000000000,
    100000000000000000,
    1000000000000000000,
    10000000000000000000,
];

spec fn pow10_u64(k: int) int {
    return if k < 10 {
        if k < 5 {
            if k <= 0 {
                1
            } else if k == 1 {
                10
            } else if k == 2 {
                100
            } else if k == 3 {
                1000
            } else {
                10000
            }
        } else if k == 5 {
            100000
        } else if k == 6 {
            1000000
        } else if k == 7 {
            10000000
        } else if k == 8 {
            100000000
        } else {
            1000000000
        }
    } else if k < 15 {
        if k == 10 {
            10000000000
        } else if k == 11 {
            100000000000
        } else if k == 12 {
            1000000000000
        } else if k == 13 {
            10000000000000
        } else {
            100000000000000
        }
    } else if k == 15 {
        1000000000000000
    } else if k == 16 {
        10000000000000000
    } else if k == 17 {
        100000000000000000
    } else if k == 18 {
        1000000000000000000
    } else if k == 19 {
        10000000000 as int * 1000000000
    } else {
        10000000000 as int * 10000000000
    };
}

@always_inline
@trusted
const fn pow10_table_get(i: usize) u64
    requires i < 20
    ensures |r| r as int == pow10_u64(i as int)
{
    return POW10_U64[i];
}

lemma pow10_mono(a: int, b: int)
    requires 0 <= a && a <= b && b <= 19
    ensures pow10_u64(a) <= pow10_u64(b)
    decreases b - a
{
    if a < b {
        pow10_mono(a, b - 1);
        assert pow10_u64(b - 1) <= pow10_u64(b) by {};
    }
}

lemma shl1_mono(a: u64, b: u64)
    requires a <= b && b < 64
    ensures 1u64 << a <= 1u64 << b
    decreases b - a
{
    if a < b {
        shl1_mono(a, b - 1);
    }
}

lemma pow10_bits_bound(bits: usize)
    requires bits <= 63
    ensures bits * 1233 >> 12 <= 18
    ensures bits * 1233 >> 12 == 0 || bits > 0 && pow10_u64((bits * 1233 >> 12) as int) <= (1u64 << bits as u64) as int
    ensures bits * 1233 >> 12 == 18 || bits < 63 && (1u64 << (bits + 1) as u64) as int <= pow10_u64(
        (bits * 1233 >> 12) as int + 2,
    )
{
    let t = bits * 1233 >> 12;
    let b = bits as u64;
    if t == 0 {
        shl1_mono(b + 1, 4);
    } else if t == 1 {
        shl1_mono(4, b);
        shl1_mono(b + 1, 7);
    } else if t == 2 {
        shl1_mono(7, b);
        shl1_mono(b + 1, 10);
    } else if t == 3 {
        shl1_mono(10, b);
        shl1_mono(b + 1, 14);
    } else if t == 4 {
        shl1_mono(14, b);
        shl1_mono(b + 1, 17);
    } else if t == 5 {
        shl1_mono(17, b);
        shl1_mono(b + 1, 20);
    } else if t == 6 {
        shl1_mono(20, b);
        shl1_mono(b + 1, 24);
    } else if t == 7 {
        shl1_mono(24, b);
        shl1_mono(b + 1, 27);
    } else if t == 8 {
        shl1_mono(27, b);
        shl1_mono(b + 1, 30);
    } else if t == 9 {
        shl1_mono(30, b);
        shl1_mono(b + 1, 34);
    } else if t == 10 {
        shl1_mono(34, b);
        shl1_mono(b + 1, 37);
    } else if t == 11 {
        shl1_mono(37, b);
        shl1_mono(b + 1, 40);
    } else if t == 12 {
        shl1_mono(40, b);
        shl1_mono(b + 1, 44);
    } else if t == 13 {
        shl1_mono(44, b);
        shl1_mono(b + 1, 47);
    } else if t == 14 {
        shl1_mono(47, b);
        shl1_mono(b + 1, 50);
    } else if t == 15 {
        shl1_mono(50, b);
        shl1_mono(b + 1, 54);
    } else if t == 16 {
        shl1_mono(54, b);
        shl1_mono(b + 1, 57);
    } else if t == 17 {
        shl1_mono(57, b);
        shl1_mono(b + 1, 60);
    } else {
        shl1_mono(60, b);
    }
}

lemma dec_len_unique(value: u64, r: int)
    requires 1 <= r && r <= 20
    requires r == 1 || pow10_u64(r - 1) <= value as int
    requires r == 20 || value as int < pow10_u64(r)
    ensures r == dec_len(value)
{
    dec_len_exact(value);
    let k = dec_len(value);
    if k < r {
        pow10_mono(k, r - 1);
    } else if k > r {
        pow10_mono(r, k - 1);
    }
}

lemma dec_digits_eq(value: u64, bits: usize, t: usize, th: u64, r: usize)
    requires bits <= 63 && t == bits * 1233 >> 12 && th as int == pow10_u64(t as int + 1)
    requires r == t + 1 + (value >= th) as usize
    requires (bits == 0 || value >= 1u64 << bits as u64) && (bits == 63 || (value | 1) < 1u64 << (bits + 1) as u64)
    ensures r as int == dec_len(value) && 1 <= r && r <= 20
{
    pow10_bits_bound(bits);
    assert value <= (value | 1) by {};
    if value >= th {
        assert r == t + 2 by {};
        dec_len_unique(value, t as int + 2);
    } else {
        assert r == t + 1 by {};
        dec_len_unique(value, t as int + 1);
    }
}

@always_inline
const fn dec_digits_u64(value: u64) usize
    ensures |r| r as int == dec_len(value) && 1 <= r && r <= 20
{
    let v1 = value | 1;
    let lz = v1.leading_zeros();
    let bits = 63usize - lz;
    let t = bits * 1233 >> 12;
    let th = pow10_table_get(t + 1);
    let r = t + 1 + (value >= th) as usize;
    dec_digits_eq(value, bits, t, th, r);
    return r;
}

@always_inline
unsafe const fn dec_write_pair(p: *mut u8, n: u32)
    requires n < 100
{
    let r = (n * 2) as usize;
    memcpy(p, DEC_PAIRS.ptr() + r, 2);
}

@always_inline
unsafe const fn dec_write_4(p: *mut u8, n: u32)
    requires n < 10000
{
    let hi = n / 100;
    let lo = n - hi * 100;
    dec_write_pair(p, hi);
    dec_write_pair(p + 2, lo);
}

@always_inline
unsafe const fn dec_write_8(p: *mut u8, n: u32)
    requires n < 100000000
{
    let hi = n / 10000;
    let lo = n - hi * 10000;
    dec_write_4(p, hi);
    dec_write_4(p + 4, lo);
}

@always_inline
unsafe const fn dec_write_u64_end(end: *mut u8, value: u64)
    ensures true
{
    let mut p = end;
    let mut v = value;
    if v >= 100000000 {
        let q = v / 100000000;
        let r = (v - q * 100000000) as u32;
        p = p - 8;
        dec_write_8(p, r);
        v = q;
        if v >= 100000000 {
            let q2 = v / 100000000;
            let r2 = (v - q2 * 100000000) as u32;
            p = p - 8;
            dec_write_8(p, r2);
            v = q2;
        }
    }
    let mut u = v as u32;
    if u >= 10000 {
        let q = u / 10000;
        let r = u - q * 10000;
        p = p - 4;
        dec_write_4(p, r);
        u = q;
    }
    if u >= 100 {
        let q = u / 100;
        let r = u - q * 100;
        p = p - 2;
        dec_write_pair(p, r);
        u = q;
    }
    if u >= 10 {
        dec_write_pair(p - 2, u);
    } else {
        *(p - 1) = b'0' + u as u8;
    }
}

spec fn inline_view(data: []u8) Seq<u8> {
    return data.view();
}

spec fn hex_len(v: u64) int
    decreases v
{
    return if v < 16 {
        1
    } else {
        1 + hex_len(v / 16)
    };
}

spec fn bin_len(v: u64) int
    decreases v
{
    return if v < 2 {
        1
    } else {
        1 + bin_len(v / 2)
    };
}

lemma hex_len_le4(v: u64)
    requires v < 65536u64
    ensures 1 <= hex_len(v) && hex_len(v) <= 4
{
    if v >= 16 {
        let v1 = v / 16;
        assert hex_len(v) == 1 + hex_len(v1) by {};
        if v1 >= 16 {
            let v2 = v1 / 16;
            assert hex_len(v1) == 1 + hex_len(v2) by {};
            if v2 >= 16 {
                let v3 = v2 / 16;
                assert v3 < 16 && hex_len(v2) == 1 + hex_len(v3) && hex_len(v3) == 1 by {};
            }
        }
    }
}

lemma hex_len_step4(v: u64)
    requires v >= 65536u64
    ensures hex_len(v) == 4 + hex_len(v / 65536u64)
{
    let v1 = v / 16;
    let v2 = v1 / 16;
    let v3 = v2 / 16;
    assert hex_len(v) == 1 + hex_len(v1) by {};
    assert v1 >= 4096 && hex_len(v1) == 1 + hex_len(v2) by {};
    assert v2 >= 256 && hex_len(v2) == 1 + hex_len(v3) by {};
    assert v3 >= 16 && v3 / 16 == v / 65536u64 && hex_len(v3) == 1 + hex_len(v / 65536u64) by {};
}

lemma hex_len_bounds(v: u64)
    ensures 1 <= hex_len(v) && hex_len(v) <= 16
{
    if v < 65536u64 {
        hex_len_le4(v);
    } else {
        hex_len_step4(v);
        let q1 = v / 65536u64;
        if q1 < 65536u64 {
            hex_len_le4(q1);
        } else {
            hex_len_step4(q1);
            let q2 = q1 / 65536u64;
            if q2 < 65536u64 {
                hex_len_le4(q2);
            } else {
                hex_len_step4(q2);
                hex_len_le4(q2 / 65536u64);
            }
        }
    }
}

spec fn dec_len(v: u64) int
    decreases v
{
    return if v < 10 {
        1
    } else {
        1 + dec_len(v / 10)
    };
}

lemma dec_len_le5(v: u64)
    requires v < 100000u64
    ensures 1 <= dec_len(v) && dec_len(v) <= 5
    ensures dec_len(v) == 1 && v < 10 || dec_len(v) == 2 && 10 <= v && v < 100 || dec_len(v) == 3 && 100 <= v && v < 1000 || dec_len(
        v,
    ) == 4 && 1000 <= v && v < 10000 || dec_len(v) == 5 && 10000 <= v
{
    if v >= 10 {
        let v1 = v / 10;
        assert dec_len(v) == 1 + dec_len(v1) by {};
        if v1 >= 10 {
            let v2 = v1 / 10;
            assert dec_len(v1) == 1 + dec_len(v2) by {};
            if v2 >= 10 {
                let v3 = v2 / 10;
                assert dec_len(v2) == 1 + dec_len(v3) by {};
                if v3 >= 10 {
                    let v4 = v3 / 10;
                    assert v4 < 10 && dec_len(v3) == 1 + dec_len(v4) && dec_len(v4) == 1 by {};
                }
            }
        }
    }
}

lemma dec_len_exact(v: u64)
    ensures 1 <= dec_len(v) && dec_len(v) <= 20
    ensures (dec_len(v) == 1 || pow10_u64(dec_len(v) - 1) <= v as int) && (dec_len(v) == 20 || v as int < pow10_u64(
        dec_len(v),
    ))
{
    if v < 100000u64 {
        dec_len_le5(v);
    } else {
        dec_len_step5(v);
        let q1 = v / 100000u64;
        if q1 < 100000u64 {
            dec_len_le5(q1);
        } else {
            dec_len_step5(q1);
            let q2 = q1 / 100000u64;
            if q2 < 100000u64 {
                dec_len_le5(q2);
            } else {
                dec_len_step5(q2);
                dec_len_le5(q2 / 100000u64);
            }
        }
    }
}

lemma dec_len_step5(v: u64)
    requires v >= 100000u64
    ensures dec_len(v) == 5 + dec_len(v / 100000u64)
{
    let v1 = v / 10;
    let v2 = v1 / 10;
    let v3 = v2 / 10;
    let v4 = v3 / 10;
    assert dec_len(v) == 1 + dec_len(v1) by {};
    assert v1 >= 10000 && dec_len(v1) == 1 + dec_len(v2) by {};
    assert v2 >= 1000 && dec_len(v2) == 1 + dec_len(v3) by {};
    assert v3 >= 100 && dec_len(v3) == 1 + dec_len(v4) by {};
    assert v4 >= 10 && v4 / 10 == v / 100000u64 && dec_len(v4) == 1 + dec_len(v / 100000u64) by {};
}

lemma dec_len_bounds(v: u64)
    ensures 1 <= dec_len(v) && dec_len(v) <= 20
{
    dec_len_exact(v);
}

lemma bin_len_le8(v: u64)
    requires v < 256u64
    ensures 1 <= bin_len(v) && bin_len(v) <= 8
{
    if v >= 2 {
        let v1 = v / 2;
        assert bin_len(v) == 1 + bin_len(v1) by {};
        if v1 >= 2 {
            let v2 = v1 / 2;
            assert bin_len(v1) == 1 + bin_len(v2) by {};
            if v2 >= 2 {
                let v3 = v2 / 2;
                assert bin_len(v2) == 1 + bin_len(v3) by {};
                if v3 >= 2 {
                    let v4 = v3 / 2;
                    assert bin_len(v3) == 1 + bin_len(v4) by {};
                    if v4 >= 2 {
                        let v5 = v4 / 2;
                        assert bin_len(v4) == 1 + bin_len(v5) by {};
                        if v5 >= 2 {
                            let v6 = v5 / 2;
                            assert bin_len(v5) == 1 + bin_len(v6) by {};
                            if v6 >= 2 {
                                let v7 = v6 / 2;
                                assert v7 < 2 && bin_len(v6) == 1 + bin_len(v7) && bin_len(v7) == 1 by {};
                            }
                        }
                    }
                }
            }
        }
    }
}

lemma bin_len_step8(v: u64)
    requires v >= 256u64
    ensures bin_len(v) == 8 + bin_len(v / 256u64)
{
    let v1 = v / 2;
    let v2 = v1 / 2;
    let v3 = v2 / 2;
    let v4 = v3 / 2;
    let v5 = v4 / 2;
    let v6 = v5 / 2;
    let v7 = v6 / 2;
    assert bin_len(v) == 1 + bin_len(v1) by {};
    assert v1 >= 128 && bin_len(v1) == 1 + bin_len(v2) by {};
    assert v2 >= 64 && bin_len(v2) == 1 + bin_len(v3) by {};
    assert v3 >= 32 && bin_len(v3) == 1 + bin_len(v4) by {};
    assert v4 >= 16 && bin_len(v4) == 1 + bin_len(v5) by {};
    assert v5 >= 8 && bin_len(v5) == 1 + bin_len(v6) by {};
    assert v6 >= 4 && bin_len(v6) == 1 + bin_len(v7) by {};
    assert v7 >= 2 && v7 / 2 == v / 256u64 && bin_len(v7) == 1 + bin_len(v / 256u64) by {};
}

lemma bin_len_bounds(v: u64)
    ensures 1 <= bin_len(v) && bin_len(v) <= 64
{
    if v < 256u64 {
        bin_len_le8(v);
    } else {
        bin_len_step8(v);
        let q1 = v / 256u64;
        if q1 < 256u64 {
            bin_len_le8(q1);
        } else {
            bin_len_step8(q1);
            let q2 = q1 / 256u64;
            if q2 < 256u64 {
                bin_len_le8(q2);
            } else {
                bin_len_step8(q2);
                let q3 = q2 / 256u64;
                if q3 < 256u64 {
                    bin_len_le8(q3);
                } else {
                    bin_len_step8(q3);
                    let q4 = q3 / 256u64;
                    if q4 < 256u64 {
                        bin_len_le8(q4);
                    } else {
                        bin_len_step8(q4);
                        let q5 = q4 / 256u64;
                        if q5 < 256u64 {
                            bin_len_le8(q5);
                        } else {
                            bin_len_step8(q5);
                            let q6 = q5 / 256u64;
                            if q6 < 256u64 {
                                bin_len_le8(q6);
                            } else {
                                bin_len_step8(q6);
                                bin_len_le8(q6 / 256u64);
                            }
                        }
                    }
                }
            }
        }
    }
}

lemma mul_step_bound(a: int, k: int, n: int)
    requires 0 <= a && 0 <= k && k < n
    ensures a * k + a == a * (k + 1) && a * (k + 1) <= a * n
{}

lemma div_mul_overflow(a: usize, n: usize, lim: usize)
    requires n > 0 && lim > 0
    ensures a > (lim - 1) / n == a as int * n as int >= lim as int
{
    let q = ((lim - 1) / n) as int;
    assert q * n as int <= lim as int - 1 && (q + 1) * n as int >= lim as int by {};
    if a as int > q {
        assert a as int >= q + 1 && a as int * n as int >= (q + 1) * n as int by {};
    } else {
        assert a as int * n as int <= q * n as int by {};
    }
}

lemma utf8_valid_pad_join(v0: Seq<u8>, s1: Seq<u8>, from: int, n: int, width: int, lead: int, sign: int, fill: u8)
    requires 0 <= from && 0 <= sign && sign <= n && 0 <= lead && n + lead <= width
    requires from + n == v0.len() && from + width <= s1.len()
    requires utf8_valid_from(v0, 0) && is_utf8_boundary(v0, from) && fill < 0x80
    requires sign == 0 || sign == 1 && v0[from] == 45
    requires s1.take(from + sign) == v0.take(from + sign)
    requires s1.subrange(from + sign + lead, from + lead + n) == v0.subrange(from + sign, from + n)
    requires utf8_valid_from(s1.subrange(from + sign, from + sign + lead), 0)
    requires utf8_valid_from(s1.subrange(from + lead + n, from + width), 0)
    ensures utf8_valid_from(s1.take(from + width), 0)
{
    let p0 = v0.take(from + sign);
    let mid = v0.subrange(from + sign, from + n);
    if sign == 1 {
        utf8_valid_split_at(v0, 0, from);
        assert utf8_seq_len(v0, from) == 1 && utf8_valid_from(v0, from + 1) by {};
        if from + 1 < v0.len() {
            utf8_seq_len_cont(v0, from + 1, 0);
        }
        utf8_valid_split_at(v0, 0, from + 1);
        assert p0 == v0.subrange(0, from + 1) by {};
        assert mid.skip(0) == v0.skip(from + 1) by {};
        utf8_valid_shift(v0, mid, from + 1, 0);
    } else {
        utf8_valid_split_at(v0, 0, from);
        assert p0 == v0.subrange(0, from) by {};
        assert mid == v0.skip(from) by {};
    }
    let f1 = s1.subrange(from + sign, from + sign + lead);
    let f2 = s1.subrange(from + lead + n, from + width);
    utf8_valid_concat(p0, f1);
    utf8_valid_concat(p0.concat(f1), mid);
    utf8_valid_concat(p0.concat(f1).concat(mid), f2);
    take_cat(s1, from + sign, from + sign + lead);
    take_cat(s1, from + sign + lead, from + lead + n);
    take_cat(s1, from + lead + n, from + width);
    assert s1.take(from + width) == p0.concat(f1).concat(mid).concat(f2) by {};
}

@inline
const fn pad_layout(n: usize, pad: usize, fill: u8, align: u8, first_is_minus: bool) (usize, usize)
    ensures |r| r.0 <= pad && r.1 <= n && (r.1 == 0 || r.1 == 1 && first_is_minus)
{
    let lead = if align == 1 {
        pad
    } else if align == 2 {
        pad / 2
    } else {
        0
    };
    let sign: usize = if align == 1 && fill == 48 && n > 0 && first_is_minus {
        1
    } else {
        0
    };
    return (lead, sign);
}

extend<A: Allocator> String<A> {
    /// Specification model of the string bytes as `Seq<u8>`.
    pub spec fn view(self: &String<A>) Seq<u8> {
        return self.storage().take(self.length());
    }

    spec fn storage(self: &String<A>) Seq<u8> {
        return if self.repr.small.len >= 0x80 {
            block(self.repr.large.ptr)
        } else {
            inline_view(self.repr.small.data)
        };
    }

    spec fn length(self: &String<A>) int {
        return if self.repr.small.len >= 0x80 {
            self.repr.large.len as int
        } else {
            self.repr.small.len as int
        };
    }

    const fn is_large(self: &String<A>) bool
        ensures |r| r == self.repr.small.len >= 0x80
    {
        return self.repr.small.len >= 0x80;
    }

    const fn set_len(self: &mut String<A>, n: usize)
        requires n <= self.capacity()
        ensures self.len() == n && self.capacity() == old(self.capacity()) && self.is_large() == old(self.is_large())
        ensures self.view() == old(self.storage()).take(n as int) && self.repr.small.len >= 0x80 == old(self.repr.small.len >= 0x80)
    {
        if self.is_large() {
            self.repr.large.len = n;
            assert self.repr.small.len >= 0x80 by {};
        } else {
            self.repr.small.len = n as u8;
            assert self.repr.small.len < 0x80 by {};
        }
    }

    fn grow_to(self: &mut String<A>, new_cap: usize)
        requires new_cap < LARGE_BIT && new_cap > self.capacity()
        ensures self.is_large() && self.capacity() == new_cap && self.len() == old(self.len()) && self.view() == old(self.view())
    {
        if self.is_large() {
            let cap = self.repr.large.cap - LARGE_BIT;
            let p = (unsafe self.alloc.realloc(self.repr.large.ptr, cap, new_cap, 1)) as *mut u8;
            self.repr.large.ptr = p;
            self.repr.large.cap = new_cap + LARGE_BIT;
            assert self.repr.small.len >= 0x80 by {};
            return;
        }
        let cur = self.repr.small.len as usize;
        let p = (unsafe self.alloc.alloc(new_cap, 1)) as *mut u8;
        if cur > 0 {
            unsafe memcpy(p, &self.repr.small.data[0], cur);
        }
        self.repr.large.ptr = p;
        self.repr.large.len = cur;
        self.repr.large.cap = new_cap + LARGE_BIT;
        assert self.repr.small.len >= 0x80 by {};
    }

    /// Creates an empty inline string using explicit allocator `alloc` without heap allocation.
    pub const fn new_in(alloc: A) String<A>
        ensures |r| r.view() == Seq::<u8>::empty()
    {
        return String::<A> { repr: StringRepr { small: StringSmall { len: 0 } }, alloc: alloc };
    }

    /// Creates an empty string backed by `alloc` with room for at least `cap` bytes (stays inline if `cap <= SSO_CAP`).
    pub fn with_capacity_in(mut alloc: A, cap: usize) String<A>
        panics if cap > SSO_CAP && cap >= LARGE_BIT
        ensures |r| r.len() == 0 && r.capacity() >= cap && r.view() == Seq::<u8>::empty()
    {
        if cap <= SSO_CAP {
            return String::<A> { repr: StringRepr { small: StringSmall { len: 0 } }, alloc: alloc };
        }
        if cap >= LARGE_BIT {
            panic("String: capacity overflow");
        }
        let p = (unsafe alloc.alloc(cap, 1)) as *mut u8;
        let r = String::<A> {
            repr: StringRepr { large: StringLarge { ptr: p, len: 0, cap: cap + LARGE_BIT } },
            alloc: alloc,
        };
        assert r.repr.small.len >= 0x80 by {};
        return r;
    }

    /// Creates a string backed by `alloc` containing a copy of `text`.
    pub fn from_str_in(alloc: A, text: str) String<A>
        panics if text.len() > SSO_CAP && text.len() >= LARGE_BIT
        ensures |r| r.view() == text.view()
    {
        let mut s = String::<A>::with_capacity_in(alloc, text.len());
        s.push_str(text);
        return s;
    }

    /// Returns the byte capacity available before reallocation (heap capacity or inline SSO capacity).
    pub const fn capacity(self: &String<A>) usize
        ensures |r| self.repr.small.len >= 0x80 && r == self.repr.large.cap - LARGE_BIT || self.repr.small.len < 0x80 && r == SSO_CAP
    {
        if self.is_large() {
            return self.repr.large.cap - LARGE_BIT;
        }
        return SSO_CAP;
    }

    /// Returns `true` if `self` contains zero bytes.
    pub const fn is_empty(self: &String<A>) bool
        ensures |r| r == (self.view().len() == 0)
    {
        return self.len() == 0;
    }

    /// Reserves capacity for at least `additional` more bytes with geometric growth (amortized O(1) append).
    pub fn reserve(self: &mut String<A>, additional: usize)
        panics if additional as int > self.capacity() as int - self.len() as int && additional as int + self.len() as int >= LARGE_BIT as int
        ensures self.len() == old(self.len()) && self.len() as int + additional as int <= self.capacity() as int
        ensures self.view() == old(self.view())
    {
        if unlikely(additional > self.capacity() - self.len()) {
            self.grow_for(additional);
        }
    }

    @noinline
    fn grow_for(self: &mut String<A>, additional: usize)
        requires additional as int > self.capacity() as int - self.len() as int
        panics if additional as int + self.len() as int >= LARGE_BIT as int
        ensures self.len() == old(self.len()) && self.len() as int + additional as int <= self.capacity() as int
        ensures self.view() == old(self.view())
    {
        let needed = self.checked_needed(additional);
        let mut new_cap = self.capacity() * 2;
        if new_cap >= LARGE_BIT {
            new_cap = LARGE_BIT - 1;
        }
        if new_cap < needed {
            new_cap = needed;
        }
        self.grow_to(new_cap);
    }

    /// Reserves capacity for at least `additional` more bytes without extra doubling slack.
    pub fn reserve_exact(self: &mut String<A>, additional: usize)
        panics if additional as int > self.capacity() as int - self.len() as int && additional as int + self.len() as int >= LARGE_BIT as int
        ensures self.len() == old(self.len()) && self.len() as int + additional as int <= self.capacity() as int
        ensures self.view() == old(self.view())
    {
        if unlikely(additional > self.capacity() - self.len()) {
            self.grow_to(self.checked_needed(additional));
        }
    }

    const fn checked_needed(self: &String<A>, additional: usize) usize
        panics if additional as int + self.len() as int >= LARGE_BIT as int
        ensures |r| r < LARGE_BIT && r as int == self.len() as int + additional as int
    {
        if additional >= LARGE_BIT - self.len() {
            panic("String: capacity overflow");
        }
        return self.len() + additional;
    }

    /// Ensures at least `n` zero bytes exist immediately past `self.len()` without changing length.
    ///
    /// Enables safe read-ahead sentinel scans (for example lexers reading trailing NULs or word chunks).
    pub fn pad_nul(self: &mut String<A>, n: usize)
        panics if n as int > self.capacity() as int - self.len() as int && n as int + self.len() as int >= LARGE_BIT as int
        ensures self.len() == old(self.len()) && self.view() == old(self.view()) && self.len() as int + n as int <= self.capacity() as int
    {
        self.reserve_exact(n);
        let l = self.len();
        ghost let v0 = self.view();
        let p = if self.is_large() {
            self.repr.large.ptr
        } else {
            (&mut self.repr.small.data[0]) as *mut u8
        };
        let mut i: usize = 0;
        while i < n
            invariant i <= n && l == self.len() && l as int + n as int <= self.capacity() as int
            invariant self.view() == v0
        {
            ghost let s0 = self.storage();
            unsafe p[l + i] = 0;
            assert self.storage() == s0.update(l as int + i as int, 0) by {};
            upd_take_out(s0, l as int, l as int + i as int, 0);
            i = i + 1;
        }
    }

    /// Reserves room for `additional` bytes and returns a writable pointer to the spare region at `self.len()`.
    ///
    /// Commit written bytes with [`String::advance_len`]. Invalidated by any later reallocation.
    pub fn spare_mut(self: &mut String<A>, additional: usize) *mut u8
        panics if additional as int > self.capacity() as int - self.len() as int && additional as int + self.len() as int >= LARGE_BIT as int
        ensures self.len() == old(self.len()) && self.len() as int + additional as int <= self.capacity() as int
        ensures self.view() == old(self.view())
        ensures |r| self.repr.small.len >= 0x80 ==> r == unsafe (self.repr.large.ptr + self.len())
        ensures |r| self.repr.small.len < 0x80 ==> r as *const u8 == unsafe ((&self.repr.small.data[0]) as *const u8 + self.len())
    {
        self.reserve(additional);
        let p = if self.is_large() {
            self.repr.large.ptr
        } else {
            (&mut self.repr.small.data[0]) as *mut u8
        };
        return unsafe (p + self.len());
    }

    /// Increases length by `n` bytes previously initialized through [`String::spare_mut`].
    ///
    /// Callers must ensure `self.len() + n <= self.capacity()` and that all `n` bytes are initialized.
    pub const fn advance_len(self: &mut String<A>, n: usize)
        requires self.len() as int + n as int <= self.capacity() as int
        ensures self.len() == old(self.len()) + n && self.capacity() == old(self.capacity())
    {
        self.set_len(self.len() + n);
    }

    /// Releases excess heap capacity, moving back to inline storage when length fits in SSO.
    pub fn shrink_to_fit(self: &mut String<A>)
        ensures self.view() == old(self.view())
    {
        if !self.is_large() {
            return;
        }
        ghost let v0 = self.view();
        let n = self.repr.large.len;
        let p = self.repr.large.ptr;
        let cap = self.capacity();
        if n <= SSO_CAP {
            if n > 0 {
                unsafe memcpy(&mut self.repr.small.data[0], p, n);
            }
            self.repr.small.len = n as u8;
            assert self.repr.small.len < 0x80 && self.view() == v0 by {};
            unsafe self.alloc.dealloc(p, cap, 1);
            return;
        }
        if cap != n {
            let nc = n + LARGE_BIT;
            let np = (unsafe self.alloc.realloc(p, cap, n, 1)) as *mut u8;
            self.repr.large.ptr = np;
            self.repr.large.cap = nc;
            assert self.repr.small.len >= 0x80 && self.view() == v0 by {};
        }
    }

    /// Sets length to `0` while keeping any allocated heap buffer for reuse.
    pub const fn clear(self: &mut String<A>)
        ensures self.view() == Seq::<u8>::empty()
    {
        self.set_len(0);
    }

    /// Shortens `self` to at most `new_len` bytes (no-op if `new_len >= self.len()`).
    ///
    /// Callers are responsible for truncating on a UTF-8 character boundary.
    pub const fn truncate(self: &mut String<A>, new_len: usize)
        ensures new_len as int >= old(self.view()).len() ==> self.view() == old(self.view())
        ensures new_len as int < old(self.view()).len() ==> self.view() == old(self.view()).take(new_len as int)
        ensures utf8_valid_from(old(self.view()), 0) && (new_len as int >= old(self.view()).len() || (old(self.view())[new_len as int] & 0xC0) != 0x80) ==> utf8_valid_from(
            self.view(),
            0,
        )
    {
        if new_len < self.len() {
            ghost let v0 = self.view();
            take_take(self.storage(), self.length(), new_len as int);
            self.set_len(new_len);
            assert utf8_valid_from(v0, 0) && (v0[new_len as int] & 0xC0) != 0x80 ==> utf8_valid_from(self.view(), 0) by {
                if utf8_valid_from(v0, 0) && (v0[new_len as int] & 0xC0) != 0x80 {
                    utf8_valid_split_at(v0, 0, new_len as int);
                }
            };
        }
    }

    /// Appends all bytes of `src` to the end of `self`.
    pub fn push_bytes(self: &mut String<A>, src: Slice<u8>)
        panics if self.view().len() + src.view().len() >= LARGE_BIT as int
        ensures self.view() == old(self.view()).concat(src.view())
    {
        let n = src.len;
        if n == 0 {
            return;
        }
        self.reserve(n);
        if self.is_large() {
            self.append_large(src);
        } else {
            self.append_small(src);
        }
    }

    fn append_large(self: &mut String<A>, src: Slice<u8>)
        requires self.repr.small.len >= 0x80 && self.len() as int + src.len as int <= self.capacity() as int
        ensures self.view() == old(self.view()).concat(src.view())
    {
        let len = self.len();
        let n = src.len;
        ghost let v1 = self.view();
        let p = self.repr.large.ptr;
        unsafe memcpy(p + len, src.ptr, n);
        assert block(self.repr.large.ptr).take(len as int + n as int) == v1.concat(src.view()) by {};
        assert self.storage().take(len as int + n as int) == v1.concat(src.view()) by {};
        self.set_len(len + n);
    }

    fn append_small(self: &mut String<A>, src: Slice<u8>)
        requires self.repr.small.len < 0x80 && self.len() as int + src.len as int <= self.capacity() as int
        ensures self.view() == old(self.view()).concat(src.view())
    {
        let len = self.len();
        let n = src.len;
        ghost let v1 = self.view();
        let p = (&mut self.repr.small.data[0]) as *mut u8;
        unsafe memcpy(p + len, src.ptr, n);
        assert self.storage().take(len as int + n as int) == v1.concat(src.view()) by {};
        self.set_len(len + n);
    }

    /// Appends a single raw byte `b`.
    pub fn push_byte(self: &mut String<A>, b: u8)
        panics if self.view().len() + 1 >= LARGE_BIT as int
        ensures self.view() == old(self.view()).push(b)
        ensures self.view().len() == old(self.view()).len() + 1
        ensures utf8_valid_from(old(self.view()), 0) && b < 0x80 ==> utf8_valid_from(self.view(), 0)
    {
        let len = self.len();
        self.reserve(1);
        ghost let v0 = self.view();
        ghost let s1 = self.storage();
        push_view(self.view(), s1, len as int, len as int + 1, b);
        let p = if self.is_large() {
            self.repr.large.ptr
        } else {
            (&mut self.repr.small.data[0]) as *mut u8
        };
        unsafe p[len] = b;
        assert self.storage() == s1.update(len as int, b) by {};
        self.set_len(len + 1);
        assert utf8_valid_from(v0, 0) && b < 0x80 ==> utf8_valid_from(self.view(), 0) by {
            if utf8_valid_from(v0, 0) && b < 0x80 {
                utf8_valid_push_ascii(v0, b);
            }
        };
    }

    /// Appends Unicode scalar value `ch` encoded as 1–4 UTF-8 bytes.
    pub fn push(self: &mut String<A>, ch: u32)
        panics if self.view().len() + 4 >= LARGE_BIT as int
        ensures self.view() == old(self.view()).concat(utf8(ch))
        ensures utf8_valid_from(old(self.view()), 0) && ch <= 0x10FFFF && (ch < 0xD800 || ch > 0xDFFF) ==> utf8_valid_from(
            self.view(),
            0,
        )
    {
        ghost let v0 = self.view();
        if ch < 0x80 {
            concat_one(self.view(), ch as u8);
            self.push_byte(ch as u8);
            return;
        }
        let mut b: [u8; 4] = [0; 4];
        let mut n: usize = 4;
        if ch < 0x800 {
            b[0] = (0xC0 | ch >> 6) as u8;
            b[1] = (0x80 | ch & 0x3F) as u8;
            n = 2;
        } else if ch < 0x10000 {
            b[0] = (0xE0 | ch >> 12) as u8;
            b[1] = (0x80 | ch >> 6 & 0x3F) as u8;
            b[2] = (0x80 | ch & 0x3F) as u8;
            n = 3;
        } else {
            b[0] = (0xF0 | ch >> 18) as u8;
            b[1] = (0x80 | ch >> 12 & 0x3F) as u8;
            b[2] = (0x80 | ch >> 6 & 0x3F) as u8;
            b[3] = (0x80 | ch & 0x3F) as u8;
        }
        let e = b[0..n];
        assert e.view() == utf8(ch) by {};
        self.push_bytes(e);

        assert utf8_valid_from(v0, 0) && ch <= 0x10FFFF && (ch < 0xD800 || ch > 0xDFFF) ==> utf8_valid_from(
            self.view(),
            0,
        ) by {
            if utf8_valid_from(v0, 0) && ch <= 0x10FFFF && (ch < 0xD800 || ch > 0xDFFF) {
                utf8_valid_char(ch);
                utf8_valid_concat(v0, utf8(ch));
            }
        };
    }

    /// Appends the bytes of `text`.
    @always_inline
    pub fn push_str(self: &mut String<A>, text: str)
        panics if self.view().len() + text.view().len() >= LARGE_BIT as int
        ensures self.view() == old(self.view()).concat(text.view())
        ensures utf8_valid_from(old(self.view()), 0) && utf8_valid_from(text.view(), 0) ==> utf8_valid_from(
            self.view(),
            0,
        )
    {
        ghost let v0 = self.view();
        let b = unsafe Slice::<u8> { ptr: text.ptr(), len: text.len() };
        assert b.view() == text.view() by {};
        self.push_bytes(b);
        assert utf8_valid_from(v0, 0) && utf8_valid_from(text.view(), 0) ==> utf8_valid_from(self.view(), 0) by {
            if utf8_valid_from(v0, 0) && utf8_valid_from(text.view(), 0) {
                utf8_valid_concat(v0, text.view());
            }
        };
    }

    /// Appends the bytes of `other`.
    pub fn push_string(self: &mut String<A>, other: &String<A>)
        panics if self.view().len() + other.view().len() >= LARGE_BIT as int
        ensures self.view() == old(self.view()).concat(other.view())
        ensures utf8_valid_from(old(self.view()), 0) && utf8_valid_from(other.view(), 0) ==> utf8_valid_from(
            self.view(),
            0,
        )
    {
        self.push_str(other.as_str());
    }

    @always_inline
    @trusted
    const fn append_dec_u64(self: &mut String<A>, value: u64, n: usize, neg: bool)
        requires n as int == dec_len(value) && 1 <= n && n <= 20
        requires self.len() as int + n as int + if neg {
            1
        } else {
            0
        } <= self.capacity() as int
        ensures self.view().len() == old(self.view()).len() + n as int + if neg {
            1
        } else {
            0
        }
        ensures self.view().take(old(self.view()).len()) == old(self.view())
        ensures utf8_valid_from(old(self.view()), 0) ==> utf8_valid_from(self.view(), 0)
    {
        let len = self.len();
        let total = n + neg as usize;
        let p = self.as_mut_ptr();
        if neg {
            unsafe p[len] = b'-';
        }
        unsafe dec_write_u64_end(p + (len + total), value);
        self.set_len(len + total);
    }

    /// Appends the base-10 decimal representation of `value`.
    @noinline
    pub fn push_u64(self: &mut String<A>, value: u64)
        panics if self.view().len() + dec_len(value) >= LARGE_BIT as int
        ensures self.view().len() == old(self.view()).len() + dec_len(value)
        ensures self.view().len() > old(self.view()).len() && self.view().len() <= old(self.view()).len() + 20
        ensures self.view().take(old(self.view()).len()) == old(self.view())
        ensures utf8_valid_from(old(self.view()), 0) ==> utf8_valid_from(self.view(), 0)
    {
        dec_len_bounds(value);
        let n = dec_digits_u64(value);
        self.reserve(n);
        self.append_dec_u64(value, n, false);
    }

    /// Appends the base-10 decimal representation of `value` with leading `-` for negatives.
    @noinline
    pub fn push_i64(self: &mut String<A>, value: i64)
        panics if self.view().len() + 21 >= LARGE_BIT as int
        ensures self.view().len() > old(self.view()).len() && self.view().len() <= old(self.view()).len() + 21
        ensures utf8_valid_from(old(self.view()), 0) ==> utf8_valid_from(self.view(), 0)
    {
        let neg = value < 0;
        let mag = if neg {
            (value as u64).wrapping_neg()
        } else {
            value as u64
        };
        dec_len_bounds(mag);
        let n = dec_digits_u64(mag);
        self.reserve(n + neg as usize);
        self.append_dec_u64(mag, n, neg);
    }

    /// Appends base-16 digits of `value` without a `0x` prefix (`upper` selects `A-F` vs `a-f`).
    @noinline
    pub fn push_hex(self: &mut String<A>, value: u64, upper: bool)
        panics if self.view().len() + hex_len(value) >= LARGE_BIT as int
        ensures self.view().len() == old(self.view()).len() + hex_len(value)
        ensures utf8_valid_from(old(self.view()), 0) ==> utf8_valid_from(self.view(), 0)
        decreases value
    {
        if value >= 16 {
            self.push_hex(value / 16, upper);
        }
        let d = value % 16;
        if d < 10 {
            self.push_byte((48 + d) as u8);
        } else {
            let mut base: u64 = 87;
            if upper {
                base = 55;
            }
            self.push_byte((base + d) as u8);
        }
    }

    /// Appends a signed integer in base-16 with leading `-` for negatives (no `0x` prefix).
    @noinline
    pub fn push_hex_i64(self: &mut String<A>, value: i64, upper: bool)
        panics if self.view().len() + 17 >= LARGE_BIT as int
        ensures self.view().len() > old(self.view()).len() && self.view().len() <= old(self.view()).len() + 17
        ensures utf8_valid_from(old(self.view()), 0) ==> utf8_valid_from(self.view(), 0)
    {
        if value < 0 {
            let mag = (value as u64).wrapping_neg();
            hex_len_bounds(mag);
            self.push_byte(45);
            self.push_hex(mag, upper);
        } else {
            hex_len_bounds(value as u64);
            self.push_hex(value as u64, upper);
        }
    }

    /// Appends base-2 digits of `value` without a `0b` prefix.
    @noinline
    pub fn push_bin(self: &mut String<A>, value: u64)
        panics if self.view().len() + bin_len(value) >= LARGE_BIT as int
        ensures self.view().len() == old(self.view()).len() + bin_len(value)
        ensures utf8_valid_from(old(self.view()), 0) ==> utf8_valid_from(self.view(), 0)
        decreases value
    {
        if value >= 2 {
            self.push_bin(value / 2);
        }
        self.push_byte((48 + value % 2) as u8);
    }

    /// Appends `value` formatted with `prec` digits after the decimal point.
    @noinline
    pub fn push_f64_prec(self: &mut String<A>, value: f64, prec: u32)
        panics if true
        ensures self.len() >= old(self.len())
    {
        if value != value {
            self.push_str("nan");
            return;
        }
        let len = self.len();
        let room = self.capacity() - len;
        let p = if self.is_large() {
            self.repr.large.ptr
        } else {
            (&mut self.repr.small.data[0]) as *mut u8
        };
        let n = unsafe snprintf((p + len) as *mut char, room, "%.*f", prec as i32, value);
        if n <= 0 {
            return;
        }
        if n as usize >= room {
            self.reserve(n as usize + 1);
            let q = if self.is_large() {
                self.repr.large.ptr
            } else {
                (&mut self.repr.small.data[0]) as *mut u8
            };
            let _ = unsafe snprintf((q + len) as *mut char, n as usize + 1, "%.*f", prec as i32, value);
        }
        self.advance_len(n as usize);
    }

    /// Appends `s` padded with `fill` to at least `width` bytes (`align`: `0` left, `1` right, `2` center).
    ///
    /// Right-aligned zero padding (`fill == b'0'`) keeps a leading `-` before the zeros.
    @noinline
    pub fn push_padded(self: &mut String<A>, s: str, width: usize, fill: u8, align: u8)
        panics if self.view().len() + if width > s.len() {
            width as nat
        } else {
            s.view().len()
        } >= LARGE_BIT as int
        ensures self.view().len() == old(self.view()).len() + if width > s.len() {
            width as nat
        } else {
            s.view().len()
        }
        ensures utf8_valid_from(old(self.view()), 0) && utf8_valid_from(s.view(), 0) && fill < 0x80 ==> utf8_valid_from(
            self.view(),
            0,
        )
    {
        let n = s.len();
        if width <= n {
            self.push_str(s);
            return;
        }
        let pad = width - n;
        ghost let len0 = self.view().len();
        if align == 1 && fill == 48 && n > 0 && s.byte_at(0) == 45 {
            self.push_byte(45);
            for k in 0..pad
                invariant self.view().len() == len0 + 1 + k as int
                invariant utf8_valid_from(old(self.view()), 0) ==> utf8_valid_from(self.view(), 0)
            {
                self.push_byte(48);
            }
            let tail = s.slice(1, n);
            assert utf8_valid_from(s.view(), 0) ==> utf8_valid_from(tail.view(), 0) by {
                if utf8_valid_from(s.view(), 0) {
                    assert utf8_seq_len(s.view(), 0) == 1 by {};
                    assert tail.view().skip(0) == s.view().skip(1) by {};
                    utf8_valid_shift(s.view(), tail.view(), 1, 0);
                }
            };
            self.push_str(tail);
            return;
        }
        let mut lead: usize = 0;
        if align == 1 {
            lead = pad;
        } else if align == 2 {
            lead = pad / 2;
        }
        let mut i: usize = 0;
        while i < lead
            invariant i <= lead && lead <= pad && self.view().len() == len0 + i as int
            invariant utf8_valid_from(old(self.view()), 0) && fill < 0x80 ==> utf8_valid_from(self.view(), 0)
        {
            self.push_byte(fill);
            i += 1;
        }
        self.push_str(s);
        while i < pad
            invariant i <= pad && self.view().len() == len0 + n as int + i as int
            invariant utf8_valid_from(old(self.view()), 0) && utf8_valid_from(s.view(), 0) && fill < 0x80 ==> utf8_valid_from(
                self.view(),
                0,
            )
        {
            self.push_byte(fill);
            i += 1;
        }
    }

    /// Pads the suffix appended since byte offset `from` in place to at least `width` bytes.
    ///
    /// Uses the same `align` (`0` left, `1` right, `2` center) and numeric zero-fill rules as [`String::push_padded`].
    pub fn pad_at(self: &mut String<A>, from: usize, width: usize, fill: u8, align: u8)
        panics if from > self.len() || width > self.len() - from && from as int + width as int >= LARGE_BIT as int
        ensures self.len() == if width > old(self.len()) - from {
            from + width
        } else {
            old(self.len())
        }
        ensures utf8_valid_from(old(self.view()), 0) && is_utf8_boundary(old(self.view()), from as int) && fill < 0x80 ==> utf8_valid_from(
            self.view(),
            0,
        )
    {
        if from > self.len() {
            panic("String::pad_at: start past the end");
        }
        let n = self.len() - from;
        if width <= n {
            return;
        }
        let pad = width - n;
        self.reserve(pad);
        let (lead, sign) = pad_layout(n, pad, fill, align, n > 0 && self.byte(from) == 45);
        ghost let v0 = self.view();
        self.pad_field(from, n, width, lead, sign, fill);
        ghost let s1 = self.storage();
        self.set_len(from + width);

        assert utf8_valid_from(v0, 0) && is_utf8_boundary(v0, from as int) && fill < 0x80 ==> utf8_valid_from(
            self.view(),
            0,
        ) by {
            if utf8_valid_from(v0, 0) && is_utf8_boundary(v0, from as int) && fill < 0x80 {
                utf8_valid_pad_join(v0, s1, from as int, n as int, width as int, lead as int, sign as int, fill);
            }
        };
    }

    const fn pad_field(self: &mut String<A>, from: usize, n: usize, width: usize, lead: usize, sign: usize, fill: u8)
        requires sign <= n && n as int + lead as int <= width as int && from as int + n as int == self.len() as int
        requires from as int + width as int <= self.capacity() as int
        ensures self.len() == old(self.len()) && self.capacity() == old(self.capacity())
        ensures self.storage().take(from as int + sign as int) == old(self.view()).take(from as int + sign as int)
        ensures self.storage().subrange(from as int + sign as int + lead as int, from as int + lead as int + n as int) == old(self.view()).subrange(
            from as int + sign as int,
            from as int + n as int,
        )
        ensures fill < 0x80 ==> utf8_valid_from(
            self.storage().subrange(from as int + sign as int, from as int + sign as int + lead as int),
            0,
        )
        ensures fill < 0x80 ==> utf8_valid_from(
            self.storage().subrange(from as int + lead as int + n as int, from as int + width as int),
            0,
        )
    {
        self.pad_move(from, n, width, lead, sign);
        ghost let s1 = self.storage();
        self.pad_fill(from + sign, lead, fill);
        ghost let s2 = self.storage();
        sub_sub(s1, from as int + sign as int + lead as int, s1.len(), 0, n as int - sign as int);
        sub_sub(s2, from as int + sign as int + lead as int, s2.len(), 0, n as int - sign as int);
        self.pad_fill(from + lead + n, width - lead - n, fill);
        ghost let s3 = self.storage();
        take_take(s2, from as int + lead as int + n as int, from as int + sign as int);
        take_take(s3, from as int + lead as int + n as int, from as int + sign as int);
        take_sub(
            s2,
            from as int + lead as int + n as int,
            from as int + sign as int,
            from as int + sign as int + lead as int,
        );
        take_sub(
            s3,
            from as int + lead as int + n as int,
            from as int + sign as int,
            from as int + sign as int + lead as int,
        );
        take_sub(
            s2,
            from as int + lead as int + n as int,
            from as int + sign as int + lead as int,
            from as int + lead as int + n as int,
        );
        take_sub(
            s3,
            from as int + lead as int + n as int,
            from as int + sign as int + lead as int,
            from as int + lead as int + n as int,
        );
    }

    const fn pad_move(self: &mut String<A>, from: usize, n: usize, width: usize, lead: usize, sign: usize)
        requires sign <= n && n as int + lead as int <= width as int && from as int + n as int == self.len() as int
        requires from as int + width as int <= self.capacity() as int
        ensures self.len() == old(self.len()) && self.capacity() == old(self.capacity())
        ensures self.storage().take(from as int + sign as int) == old(self.view()).take(from as int + sign as int)
        ensures self.storage().subrange(from as int + sign as int + lead as int, from as int + lead as int + n as int) == old(self.view()).subrange(
            from as int + sign as int,
            from as int + n as int,
        )
    {
        ghost let s0 = self.storage();
        if lead > 0 {
            let p0 = if self.is_large() {
                self.repr.large.ptr
            } else {
                (&mut self.repr.small.data[0]) as *mut u8
            };
            let p = unsafe (p0 + from);
            unsafe memmove(p + sign + lead, p + sign, n - sign);
        }
        take_take(s0, from as int + n as int, from as int + sign as int);
        take_sub(s0, from as int + n as int, from as int + sign as int, from as int + n as int);
    }

    const fn pad_fill(self: &mut String<A>, off: usize, count: usize, fill: u8)
        requires off as int + count as int <= self.capacity() as int
        ensures self.len() == old(self.len()) && self.capacity() == old(self.capacity())
        ensures self.storage().len() == old(self.storage()).len()
        ensures self.storage().take(off as int) == old(self.storage()).take(off as int)
        ensures self.storage().skip(off as int + count as int) == old(self.storage()).skip(off as int + count as int)
        ensures fill < 0x80 ==> utf8_valid_from(self.storage().subrange(off as int, off as int + count as int), 0)
    {
        let p = if self.is_large() {
            self.repr.large.ptr
        } else {
            (&mut self.repr.small.data[0]) as *mut u8
        };
        let mut i: usize = 0;
        while i < count
            invariant i <= count && self.len() == old(self.len()) && self.capacity() == old(self.capacity())
            invariant self.storage().len() == old(self.storage()).len()
            invariant self.storage().take(off as int) == old(self.storage()).take(off as int)
            invariant self.storage().skip(off as int + count as int) == old(self.storage()).skip(
                off as int + count as int,
            )
            invariant fill < 0x80 ==> utf8_valid_from(self.storage().subrange(off as int, off as int + i as int), 0)
        {
            ghost let s0 = self.storage();
            unsafe p[off + i] = fill;
            assert self.storage() == s0.update(off as int + i as int, fill) by {};
            upd_take_out(s0, off as int, off as int + i as int, fill);
            upd_sub_out(s0, off as int + i as int, off as int + count as int, s0.len(), fill);

            assert fill < 0x80 ==> utf8_valid_from(self.storage().subrange(off as int, off as int + i as int + 1), 0) by {
                if fill < 0x80 {
                    upd_sub_out(s0, off as int + i as int, off as int, off as int + i as int, fill);
                    sub_tail(self.storage(), off as int, off as int + i as int);
                    let prev = s0.subrange(off as int, off as int + i as int);
                    utf8_valid_push_ascii(prev, fill);
                }
            };
            i = i + 1;
        }
    }

    /// Appends `value` formatted compactly using C `%g`.
    @noinline
    pub fn push_f64(self: &mut String<A>, value: f64)
        panics if true
        ensures self.len() >= old(self.len())
    {
        if value != value {
            self.push_str("nan");
            return;
        }
        self.reserve(16);
        let len = self.len();
        let p = if self.is_large() {
            self.repr.large.ptr
        } else {
            (&mut self.repr.small.data[0]) as *mut u8
        };
        let n = unsafe snprintf((p + len) as *mut char, 16, "%g", value);
        if n <= 0 {
            return;
        }
        if n as usize >= 16 {
            self.reserve(n as usize + 1);
            let q = if self.is_large() {
                self.repr.large.ptr
            } else {
                (&mut self.repr.small.data[0]) as *mut u8
            };
            let _ = unsafe snprintf((q + len) as *mut char, n as usize + 1, "%g", value);
        }
        self.advance_len(n as usize);
    }

    /// Inserts byte `b` at byte index `i`, shifting subsequent bytes right.
    ///
    /// Panics: if `i > self.len()`.
    pub fn insert_byte(self: &mut String<A>, i: usize, b: u8)
        panics if i as int > self.view().len() || self.view().len() + 1 >= LARGE_BIT as int
        ensures self.view() == old(self.view()).take(i as int).push(b).concat(old(self.view()).skip(i as int))
        ensures utf8_valid_from(old(self.view()), 0) && is_utf8_boundary(old(self.view()), i as int) && b < 0x80 ==> utf8_valid_from(
            self.view(),
            0,
        )
    {
        if i > self.len() {
            panic("String::insert_byte: index out of bounds");
        }
        self.reserve(1);
        let len = self.len();
        ghost let v1 = self.view();
        self.shift_right(i, len);
        ghost let s2 = self.storage();
        let p = if self.is_large() {
            self.repr.large.ptr
        } else {
            (&mut self.repr.small.data[0]) as *mut u8
        };
        unsafe p[i] = b;
        assert self.storage() == s2.update(i as int, b) && len < self.capacity() by {};
        upd_take_out(s2, i as int, i as int, b);
        upd_sub_out(s2, i as int, i as int + 1, len as int + 1, b);
        take_split(self.storage(), i as int, len as int);
        assert self.storage().take(len as int + 1) == v1.take(i as int).push(b).concat(v1.skip(i as int)) by {};
        self.set_len(len + 1);

        assert utf8_valid_from(v1, 0) && is_utf8_boundary(v1, i as int) && b < 0x80 ==> utf8_valid_from(self.view(), 0) by {
            if utf8_valid_from(v1, 0) && is_utf8_boundary(v1, i as int) && b < 0x80 {
                utf8_valid_split_at(v1, 0, i as int);
                assert v1.subrange(0, i as int) == v1.take(i as int) by {};
                utf8_valid_push_ascii(v1.take(i as int), b);
                utf8_valid_concat(v1.take(i as int).push(b), v1.skip(i as int));
            }
        };
    }

    const fn shift_right(self: &mut String<A>, i: usize, len: usize)
        requires i <= len && len == self.len() && len < self.capacity()
        ensures self.len() == len && self.capacity() == old(self.capacity()) && len as int < self.storage().len()
        ensures self.storage().take(i as int) == old(self.view()).take(i as int)
        ensures self.storage().subrange(i as int + 1, len as int + 1) == old(self.view()).skip(i as int)
    {
        if self.is_large() {
            self.shift_right_large(i, len);
        } else {
            self.shift_right_small(i, len);
        }
    }

    const fn shift_right_large(self: &mut String<A>, i: usize, len: usize)
        requires i <= len && len == self.len() && len < self.capacity() && self.repr.small.len >= 0x80
        ensures self.storage().subrange(i as int + 1, len as int + 1) == old(self.view()).skip(i as int)
        ensures self.storage().take(i as int) == old(self.view()).take(i as int)
        ensures self.len() == len && self.capacity() == old(self.capacity()) && len as int < self.storage().len()
    {
        let p = self.repr.large.ptr;
        unsafe memmove(p + i + 1, p + i, len - i);
    }

    const fn shift_right_small(self: &mut String<A>, i: usize, len: usize)
        requires i <= len && len == self.len() && len < self.capacity() && self.repr.small.len < 0x80
        ensures self.len() == len && self.capacity() == old(self.capacity()) && len as int < self.storage().len()
        ensures self.storage().take(i as int) == old(self.view()).take(i as int)
        ensures self.storage().subrange(i as int + 1, len as int + 1) == old(self.view()).skip(i as int)
    {
        let p = (&mut self.repr.small.data[0]) as *mut u8;
        unsafe memmove(p + i + 1, p + i, len - i);
    }

    /// Inserts `text` at byte index `i`, shifting subsequent bytes right.
    ///
    /// Panics: if `i > self.len()`.
    pub fn insert_str(self: &mut String<A>, i: usize, text: str)
        panics if i as int > self.view().len() || self.view().len() + text.view().len() >= LARGE_BIT as int
        ensures self.view() == old(self.view()).take(i as int).concat(text.view()).concat(
            old(self.view()).skip(i as int),
        )
        ensures utf8_valid_from(old(self.view()), 0) && utf8_valid_from(text.view(), 0) && is_utf8_boundary(
            old(self.view()),
            i as int,
        ) ==> utf8_valid_from(self.view(), 0)
    {
        if i > self.len() {
            panic("String::insert_str: index out of bounds");
        }
        if text.len() == 0 {
            assert self.view().take(i as int).concat(text.view()).concat(self.view().skip(i as int)) == self.view() by {};
            return;
        }
        self.reserve(text.len());
        let len = self.len();
        ghost let v1 = self.view();
        if self.is_large() {
            self.insert_str_large(i, len, text);
        } else {
            self.insert_str_small(i, len, text);
        }

        assert utf8_valid_from(v1, 0) && utf8_valid_from(text.view(), 0) && is_utf8_boundary(v1, i as int) ==> utf8_valid_from(
            self.view(),
            0,
        ) by {
            if utf8_valid_from(v1, 0) && utf8_valid_from(text.view(), 0) && is_utf8_boundary(v1, i as int) {
                utf8_valid_split_at(v1, 0, i as int);
                assert v1.subrange(0, i as int) == v1.take(i as int) by {};
                utf8_valid_concat(v1.take(i as int), text.view());
                utf8_valid_concat(v1.take(i as int).concat(text.view()), v1.skip(i as int));
            }
        };
    }

    const fn insert_str_large(self: &mut String<A>, i: usize, len: usize, text: str)
        requires self.repr.small.len >= 0x80 && i <= len && len == self.len() && text.len() > 0 && len as int + text.len() as int <= self.capacity() as int
        ensures self.view() == old(self.view()).take(i as int).concat(text.view()).concat(
            old(self.view()).skip(i as int),
        )
    {
        ghost let v1 = self.view();
        ghost let s0 = self.storage();
        let p = self.repr.large.ptr;
        unsafe memmove(p + i + text.len(), p + i, len - i);
        unsafe memcpy(p + i, text.ptr(), text.len());
        take_take(s0, len as int, i as int);
        take_sub(s0, len as int, i as int, len as int);

        assert self.storage().take(len as int + text.len() as int) == v1.take(i as int).concat(text.view()).concat(
            v1.skip(i as int),
        ) by {};
        self.set_len(len + text.len());
    }

    const fn insert_str_small(self: &mut String<A>, i: usize, len: usize, text: str)
        requires self.repr.small.len < 0x80 && i <= len && len == self.len() && text.len() > 0 && len as int + text.len() as int <= self.capacity() as int
        ensures self.view() == old(self.view()).take(i as int).concat(text.view()).concat(
            old(self.view()).skip(i as int),
        )
    {
        ghost let v1 = self.view();
        ghost let s0 = self.storage();
        let p = (&mut self.repr.small.data[0]) as *mut u8;
        unsafe memmove(p + i + text.len(), p + i, len - i);
        unsafe memcpy(p + i, text.ptr(), text.len());
        take_take(s0, len as int, i as int);
        take_sub(s0, len as int, i as int, len as int);

        assert self.storage().take(len as int + text.len() as int) == v1.take(i as int).concat(text.view()).concat(
            v1.skip(i as int),
        ) by {};
        self.set_len(len + text.len());
    }

    /// Removes and returns the final byte, or `0` if empty.
    pub const fn pop_byte(self: &mut String<A>) u8
        ensures |r| old(self.view()).len() == 0 ==> r == 0 && self.view() == old(self.view())
        ensures |r| old(self.view()).len() > 0 ==> r == old(self.view())[old(self.view()).len() - 1] && self.view() == old(self.view()).take(
            old(self.view()).len() - 1,
        )
    {
        let len = self.len();
        if len == 0 {
            return 0;
        }
        let b = self.bytes_slice()[len - 1];
        take_take(self.storage(), len as int, len as int - 1);
        take_at(self.storage(), len as int, len as int - 1);
        self.set_len(len - 1);
        return b;
    }

    @inline
    const fn decode_utf8_at(b: []u8, start: usize, n: usize) u32
        requires n >= 1 && start as int + n as int <= b.len as int
    {
        let b0 = b[start] as u32;
        if n == 2 {
            return (b0 & 0x1F) << 6 | b[start + 1] as u32 & 0x3F;
        }
        if n == 3 {
            return (b0 & 0x0F) << 12 | (b[start + 1] as u32 & 0x3F) << 6 | b[start + 2] as u32 & 0x3F;
        }
        if n == 4 {
            return (b0 & 0x07) << 18 | (b[start + 1] as u32 & 0x3F) << 12 | (b[start + 2] as u32 & 0x3F) << 6 | b[start + 3] as u32 & 0x3F;
        }
        return b0;
    }

    /// Removes and returns the final UTF-8 scalar value, or `0` if empty.
    pub const fn pop(self: &mut String<A>) u32
        ensures |r| old(self.view()).len() == 0 ==> r == 0 && self.view() == old(self.view())
        ensures old(self.view()).len() > 0 ==> self.view().len() < old(self.view()).len() && self.view() == old(self.view()).take(
            self.view().len(),
        )
        ensures utf8_valid_from(old(self.view()), 0) ==> utf8_valid_from(self.view(), 0)
    {
        let len = self.len();
        if len == 0 {
            return 0;
        }
        ghost let v0 = self.view();
        ghost let s0 = self.storage();
        let bs = self.bytes_slice();
        let mut start = len - 1;
        while start > 0 && (bs[start] & 0xC0) == 0x80
            invariant start < len && len == bs.len && len == self.len() && len <= self.capacity()
        {
            start = start - 1;
        }
        let ch = String::<A>::decode_utf8_at(bs, start, len - start);
        take_take(s0, len as int, start as int);
        take_at(s0, len as int, start as int);
        self.set_len(start);
        assert utf8_valid_from(v0, 0) ==> utf8_valid_from(self.view(), 0) by {
            if utf8_valid_from(v0, 0) && start > 0 {
                utf8_valid_split_at(v0, 0, start as int);
            }
        };
        return ch;
    }

    /// Removes and returns the byte at index `i`, shifting subsequent bytes left.
    ///
    /// Panics: if `i >= self.len()`.
    pub const fn remove_byte(self: &mut String<A>, i: usize) u8
        panics if i as int >= self.view().len()
        ensures |r| r == old(self.view())[i as int]
        ensures self.view() == old(self.view()).take(i as int).concat(old(self.view()).skip(i as int + 1))
        ensures utf8_valid_from(old(self.view()), 0) && old(self.view())[i as int] < 0x80 ==> utf8_valid_from(
            self.view(),
            0,
        )
    {
        let len = self.len();
        if i >= len {
            panic("String::remove_byte: index out of bounds");
        }
        ghost let v0 = self.view();
        let b = self.bytes_slice()[i];
        assert b == self.view()[i as int] by {};
        self.shift_left(i, len);
        take_cat(self.storage(), i as int, len as int - 1);
        self.set_len(len - 1);
        assert utf8_valid_from(v0, 0) && b < 0x80 ==> utf8_valid_from(self.view(), 0) by {
            if utf8_valid_from(v0, 0) && b < 0x80 {
                assert (v0[i as int] & 0xC0) != 0x80 by {};
                utf8_valid_split_at(v0, 0, i as int);
                assert utf8_seq_len(v0, i as int) == 1 by {};
                assert v0.skip(i as int + 1).skip(0) == v0.skip(i as int + 1) by {};
                utf8_valid_shift(v0, v0.skip(i as int + 1), i as int + 1, 0);
                utf8_valid_concat(v0.take(i as int), v0.skip(i as int + 1));
            }
        };
        return b;
    }

    const fn shift_left(self: &mut String<A>, i: usize, len: usize)
        requires i < len && len == self.len()
        ensures self.len() == len && self.capacity() == old(self.capacity()) && len as int <= self.storage().len()
        ensures self.storage().take(i as int) == old(self.view()).take(i as int)
        ensures self.storage().subrange(i as int, len as int - 1) == old(self.view()).skip(i as int + 1)
    {
        let p = if self.is_large() {
            self.repr.large.ptr
        } else {
            (&mut self.repr.small.data[0]) as *mut u8
        };
        ghost let s0 = self.storage();
        assert self.view() == s0.take(len as int) by {};
        unsafe memmove(p + i, p + i + 1, len - i - 1);
        assert self.storage().take(i as int) == s0.take(i as int) by {};
        assert self.storage().subrange(i as int, len as int - 1) == s0.subrange(i as int + 1, len as int) by {};
        take_sub(s0, len as int, i as int + 1, len as int);
        take_take(s0, len as int, i as int);
    }

    /// Returns the byte at index `i`.
    ///
    /// Panics: if `i >= self.len()`.
    pub const fn byte(self: &String<A>, i: usize) u8
        panics if i as int >= self.view().len()
        ensures |r| r == self.view()[i as int]
    {
        if i >= self.len() {
            panic("String::byte: index out of bounds");
        }
        let s = self.bytes_slice();
        return s[i];
    }

    /// Overwrites the byte at index `i` with `b`.
    ///
    /// Panics: if `i >= self.len()`.
    pub const fn set_byte(self: &mut String<A>, i: usize, b: u8)
        panics if i as int >= self.view().len()
        ensures self.view() == old(self.view()).update(i as int, b)
    {
        if i >= self.len() {
            panic("String::set_byte: index out of bounds");
        }
        let p = if self.is_large() {
            self.repr.large.ptr
        } else {
            (&mut self.repr.small.data[0]) as *mut u8
        };
        unsafe p[i] = b;
    }

    /// Returns a read-only pointer to the string bytes (inline or heap).
    ///
    /// Invalidated by reallocating mutations and, for inline SSO strings, by moving `self`.
    pub const fn as_ptr(self: &String<A>) *const u8
        ensures |r| self.repr.small.len >= 0x80 ==> r == self.repr.large.ptr as *const u8
    {
        if self.is_large() {
            return self.repr.large.ptr;
        }
        return &self.repr.small.data[0];
    }

    const fn bytes_slice(self: &String<A>) []u8
        ensures |r| r.view() == self.view()
    {
        if self.is_large() {
            return unsafe Slice::<u8> { ptr: self.repr.large.ptr, len: self.repr.large.len };
        }
        return unsafe Slice::<u8> { ptr: &self.repr.small.data[0], len: self.repr.small.len as usize };
    }

    /// Returns a writable pointer to the string bytes (inline or heap).
    ///
    /// Invalidated by reallocating mutations and, for inline SSO strings, by moving `self`.
    pub const fn as_mut_ptr(self: &mut String<A>) *mut u8
        ensures self.view() == old(self.view()) && self.len() == old(self.len()) && self.capacity() == old(self.capacity())
        ensures self.repr.small.len >= 0x80 == old(self.repr.small.len >= 0x80)
        ensures |r| self.repr.small.len >= 0x80 ==> r == self.repr.large.ptr
        ensures |r| self.repr.small.len < 0x80 ==> r == (&mut self.repr.small.data[0]) as *mut u8
    {
        if self.is_large() {
            return self.repr.large.ptr;
        }
        return &mut self.repr.small.data[0];
    }

    /// Returns a borrowing iterator over the bytes of `self`.
    pub const fn bytes(self: &String<A>) Bytes
        ensures |r| r.s.view() == self.view() && r.i == 0
    {
        return self.as_str().bytes();
    }

    /// Returns a borrowing iterator decoding the UTF-8 scalar values of `self`.
    pub const fn chars(self: &String<A>) Chars
        ensures |r| r.s.view() == self.view() && r.i == 0
    {
        return self.as_str().chars();
    }

    /// Returns a borrowing iterator over sub-views separated by `sep`.
    pub const fn split<'a>(self: &'a String<A>, sep: str<'a>) Split<'a>
        ensures |r| r.s.view() == self.view() && r.i == 0 && r.sep.view() == sep.view()
    {
        return self.as_str().split(sep);
    }

    /// Returns a borrowing iterator over lines delimited by `\n` or `\r\n`.
    pub const fn lines(self: &String<A>) Lines
        ensures |r| r.s.view() == self.view() && r.i == 0
    {
        return self.as_str().lines();
    }

    /// Ensures a trailing NUL byte past `self.len()` and returns a C string pointer.
    ///
    /// Does not change `self.len()`. Pointer is invalidated by mutations or moving an inline string.
    pub fn cstr(self: &mut String<A>) *const char
        panics if self.view().len() + 1 >= LARGE_BIT as int
        ensures self.view() == old(self.view()) && self.len() == old(self.len()) && self.len() < self.capacity()
        ensures |r| self.repr.small.len >= 0x80 ==> r as *const u8 == self.repr.large.ptr as *const u8
        ensures |r| self.repr.small.len < 0x80 ==> r as *const u8 == (&self.repr.small.data[0]) as *const u8
    {
        self.reserve(1);
        let len = self.len();
        ghost let s1 = self.storage();
        let p = if self.is_large() {
            self.repr.large.ptr
        } else {
            (&mut self.repr.small.data[0]) as *mut u8
        };
        unsafe p[len] = 0;
        assert self.storage() == s1.update(len as int, 0) by {};
        upd_take_out(s1, len as int, len as int, 0);
        return p as *const char;
    }

    /// Ensures a trailing NUL byte past `self.len()` and returns a mutable C string pointer for in-place FFI writes.
    pub fn cstr_mut(self: &mut String<A>) *mut char
        panics if self.view().len() + 1 >= LARGE_BIT as int
        ensures self.view() == old(self.view()) && self.len() == old(self.len()) && self.len() < self.capacity()
        ensures |r| self.repr.small.len >= 0x80 ==> r as *mut u8 == self.repr.large.ptr
        ensures |r| self.repr.small.len < 0x80 ==> r as *mut u8 == (&mut self.repr.small.data[0]) as *mut u8
    {
        let _ = self.cstr();
        return self.as_mut_ptr() as *mut char;
    }

    /// Returns the number of UTF-8 code points in `self`.
    pub const fn char_count(self: &String<A>) usize
        ensures |r| r <= self.len()
    {
        let bs = self.bytes_slice();
        let mut count: usize = 0;
        for i in 0..bs.len
            invariant count <= i
        {
            if (bs[i] & 0xC0) != 0x80 {
                count = count + 1;
            }
        }
        return count;
    }

    /// Allocates a new `String` (using a copy of `self`'s allocator) containing bytes `[start, end)`.
    ///
    /// Panics: if `start > end` or `end > self.len()`.
    pub fn substring(self: &String<A>, start: usize, end: usize) String<A>
        panics if start > end || end > self.len()
        ensures |r| r.view() == self.view().subrange(start as int, end as int)
        ensures |r| utf8_valid_from(self.view(), 0) && is_utf8_boundary(self.view(), start as int) && is_utf8_boundary(
            self.view(),
            end as int,
        ) ==> utf8_valid_from(r.view(), 0)
    {
        if start > end || end > self.len() {
            panic("String::substring: range out of bounds");
        }
        let sub = self.as_str().slice(start, end);
        let r = String::<A>::from_str_in(self.alloc, sub);

        assert utf8_valid_from(self.view(), 0) && is_utf8_boundary(self.view(), start as int) && is_utf8_boundary(
            self.view(),
            end as int,
        ) ==> utf8_valid_from(r.view(), 0) by {
            if utf8_valid_from(self.view(), 0) && is_utf8_boundary(self.view(), start as int) && is_utf8_boundary(
                self.view(),
                end as int,
            ) {
                utf8_valid_split_at(self.view(), 0, start as int);
                utf8_valid_split_at(self.view(), start as int, end as int);
            }
        };
        return r;
    }

    /// Returns a new `String` containing `self` repeated `n` times.
    pub fn repeat(self: &String<A>, n: usize) String<A>
        panics if n != 0 && self.view().len() * n as int >= LARGE_BIT as int
        ensures |r| r.view().len() == self.view().len() * n as int
        ensures |r| utf8_valid_from(self.view(), 0) ==> utf8_valid_from(r.view(), 0)
    {
        let len = self.len();
        if n != 0 {
            div_mul_overflow(len, n, LARGE_BIT);
        }
        if n != 0 && len > (LARGE_BIT - 1) / n {
            panic("String::repeat: capacity overflow");
        }
        let mut out = String::<A>::with_capacity_in(self.alloc, len * n);
        if len > 0 {
            let view_str = self.as_str();
            for k in 0..n
                invariant out.view().len() == len as int * k as int
                invariant utf8_valid_from(self.view(), 0) ==> utf8_valid_from(out.view(), 0)
            {
                mul_step_bound(len as int, k as int, n as int);
                out.push_str(view_str);
            }
        }
        return out;
    }

    /// Returns `true` if `self` and `other` have identical bytes.
    pub const fn equals(self: &String<A>, other: &String<A>) bool
        ensures |r| r == (self.view() == other.view())
    {
        return self.bytes_slice() == other.bytes_slice();
    }

    /// Returns `true` if `self` has identical bytes to `text`.
    pub const fn eq_str(self: &String<A>, text: str) bool
        ensures |r| r == (self.view() == text.view())
    {
        let a = self.as_str();
        return a.eq(&text);
    }

    /// Returns `true` if `self` and `other` match ignoring ASCII letter case.
    pub const fn eq_ignore_ascii_case(self: &String<A>, other: &String<A>) bool
        ensures |r| r ==> self.len() == other.len()
    {
        let a = self.bytes_slice();
        let b = other.bytes_slice();
        if a.len != b.len {
            return false;
        }
        for i in 0..a.len {
            let mut x = a[i];
            let mut y = b[i];
            if x >= 65 && x <= 90 {
                x = x + 32;
            }
            if y >= 65 && y <= 90 {
                y = y + 32;
            }
            if x != y {
                return false;
            }
        }
        return true;
    }

    /// Returns `true` if every byte in `self` is ASCII (`< 0x80`).
    pub const fn is_ascii(self: &String<A>) bool
        ensures |r| r ==> utf8_valid_from(self.view(), 0)
    {
        let s = self.bytes_slice();
        let n = s.len;
        let mut i = n;
        while i > 0
            invariant i <= n
            invariant utf8_valid_from(s.view(), i as int)
        {
            i = i - 1;
            if s[i] >= 0x80 {
                return false;
            }
            assert utf8_seq_len(s.view(), i as int) == 1 by {};
        }
        return true;
    }

    /// Returns `true` if `self` begins with `prefix`.
    pub const fn starts_with(self: &String<A>, prefix: str) bool
        ensures |r| !r || prefix.len() <= self.len()
    {
        if prefix.len() > self.len() {
            return false;
        }
        if prefix.len() == 0 {
            return true;
        }
        return unsafe memcmp(self.as_ptr(), prefix.ptr(), prefix.len()) == 0;
    }

    /// Returns `true` if `self` ends with `suffix`.
    pub const fn ends_with(self: &String<A>, suffix: str) bool
        ensures |r| !r || suffix.len() <= self.len()
    {
        let n = self.len();
        if suffix.len() > n {
            return false;
        }
        if suffix.len() == 0 {
            return true;
        }
        return unsafe memcmp(self.as_ptr() + (n - suffix.len()), suffix.ptr(), suffix.len()) == 0;
    }

    /// Returns the first byte index of `b`, or `self.len()` if absent.
    pub const fn index_of_byte(self: &String<A>, b: u8) usize
        ensures |r| r <= self.len()
    {
        let bs = self.bytes_slice();
        for i in 0..bs.len {
            if bs[i] == b {
                return i;
            }
        }
        return bs.len;
    }

    /// Returns the last byte index of `b`, or `self.len()` if absent.
    pub const fn last_index_of_byte(self: &String<A>, b: u8) usize
        ensures |r| r <= self.len()
    {
        let bs = self.bytes_slice();
        let n = bs.len;
        let mut i = n;
        while i > 0
            invariant i <= n
        {
            i = i - 1;
            if bs[i] == b {
                return i;
            }
        }
        return n;
    }

    /// Returns `true` if `b` occurs in `self`.
    pub const fn contains_byte(self: &String<A>, b: u8) bool
        ensures |r| !r || self.len() > 0
    {
        return self.index_of_byte(b) < self.len();
    }

    /// Returns the number of occurrences of byte `b` in `self`.
    pub const fn count_byte(self: &String<A>, b: u8) usize
        ensures |r| r <= self.len()
    {
        let bs = self.bytes_slice();
        let mut n: usize = 0;
        for i in 0..bs.len
            invariant n <= i
        {
            if bs[i] == b {
                n = n + 1;
            }
        }
        return n;
    }

    /// Returns the first byte index where `needle` occurs, or `self.len()` if absent.
    pub const fn find(self: &String<A>, needle: str) usize
        ensures |r| r == self.len() || r + needle.len() <= self.len()
    {
        let n = self.len();
        if needle.len() == 0 {
            return 0;
        }
        if needle.len() > n {
            return n;
        }
        let p = self.as_ptr();
        let last = n - needle.len();
        for i in 0..=last {
            if unsafe memcmp(p + i, needle.ptr(), needle.len()) == 0 {
                return i;
            }
        }
        return n;
    }

    /// Returns the last byte index where `needle` occurs, or `self.len()` if absent.
    pub const fn rfind(self: &String<A>, needle: str) usize
        ensures |r| r == self.len() || r + needle.len() <= self.len()
    {
        let n = self.len();
        if needle.len() == 0 {
            return n;
        }
        if needle.len() > n {
            return n;
        }
        let p = self.as_ptr();
        let mut i = n - needle.len() + 1;
        while i > 0
            invariant i <= n - needle.len() + 1
        {
            i = i - 1;
            if unsafe memcmp(p + i, needle.ptr(), needle.len()) == 0 {
                return i;
            }
        }
        return n;
    }

    /// Returns `true` if `needle` occurs as a substring of `self`.
    pub const fn contains(self: &String<A>, needle: str) bool
        ensures |r| !r || needle.len() <= self.len()
    {
        return self.find(needle) != self.len();
    }

    /// Converts ASCII lowercase letters (`a..=z`) to uppercase in place.
    pub const fn to_ascii_upper(self: &mut String<A>)
        ensures self.view().len() == old(self.view()).len()
        ensures utf8_valid_from(old(self.view()), 0) ==> utf8_valid_from(self.view(), 0)
    {
        let n = self.len();
        for i in 0..n
            invariant n == self.len()
            invariant utf8_valid_from(old(self.view()), 0) ==> utf8_valid_from(self.view(), 0)
        {
            let b = self.byte(i);
            if b >= 97 && b <= 122 {
                ghost let v0 = self.view();
                self.set_byte(i, b - 32);
                assert utf8_valid_from(v0, 0) ==> utf8_valid_from(self.view(), 0) by {
                    if utf8_valid_from(v0, 0) {
                        utf8_valid_update_ascii(v0, i as int, b - 32);
                    }
                };
            }
        }
    }

    /// Converts ASCII uppercase letters (`A..=Z`) to lowercase in place.
    pub const fn to_ascii_lower(self: &mut String<A>)
        ensures self.view().len() == old(self.view()).len()
        ensures utf8_valid_from(old(self.view()), 0) ==> utf8_valid_from(self.view(), 0)
    {
        let n = self.len();
        for i in 0..n
            invariant n == self.len()
            invariant utf8_valid_from(old(self.view()), 0) ==> utf8_valid_from(self.view(), 0)
        {
            let b = self.byte(i);
            if b >= 65 && b <= 90 {
                ghost let v0 = self.view();
                self.set_byte(i, b + 32);
                assert utf8_valid_from(v0, 0) ==> utf8_valid_from(self.view(), 0) by {
                    if utf8_valid_from(v0, 0) {
                        utf8_valid_update_ascii(v0, i as int, b + 32);
                    }
                };
            }
        }
    }

    /// Replaces every occurrence of byte `from` with `to` in place.
    pub const fn replace_byte(self: &mut String<A>, from: u8, to: u8)
        ensures self.view().len() == old(self.view()).len()
        ensures utf8_valid_from(old(self.view()), 0) && from < 0x80 && to < 0x80 ==> utf8_valid_from(self.view(), 0)
    {
        let n = self.len();
        for i in 0..n
            invariant n == self.len()
            invariant utf8_valid_from(old(self.view()), 0) && from < 0x80 && to < 0x80 ==> utf8_valid_from(
                self.view(),
                0,
            )
        {
            if self.byte(i) == from {
                ghost let v0 = self.view();
                self.set_byte(i, to);
                assert utf8_valid_from(v0, 0) && from < 0x80 && to < 0x80 ==> utf8_valid_from(self.view(), 0) by {
                    if utf8_valid_from(v0, 0) && from < 0x80 && to < 0x80 {
                        utf8_valid_update_ascii(v0, i as int, to);
                    }
                };
            }
        }
    }

    /// Returns a new `String` with every non-overlapping occurrence of `from` replaced by `to`.
    pub fn replace(self: &String<A>, from: str, to: str) String<A>
        panics if true
        ensures |r| from.len() == 0 || from.len() > self.len() ==> r.view() == self.view()
        ensures |r| utf8_valid_from(self.view(), 0) && utf8_valid_from(from.view(), 0) && utf8_valid_from(to.view(), 0) ==> utf8_valid_from(
            r.view(),
            0,
        )
    {
        let n = self.len();
        if from.len() == 0 || from.len() > n {
            return String::<A>::from_str_in(self.alloc, self.as_str());
        }
        let s = self.as_str();
        let mut out = String::<A>::new_in(self.alloc);
        let last = n - from.len();
        let mut i: usize = 0;
        let mut run: usize = 0;
        while i <= last
            invariant run <= i && i <= n && last == n - from.len()
            invariant utf8_valid_from(self.view(), 0) && utf8_valid_from(from.view(), 0) && utf8_valid_from(
                to.view(),
                0,
            ) ==> utf8_valid_from(out.view(), 0) && utf8_valid_from(self.view(), run as int)
        {
            let win = s.slice(i, i + from.len());
            if win.eq(&from) {
                let seg = s.slice(run, i);

                assert utf8_valid_from(self.view(), 0) && utf8_valid_from(from.view(), 0) && utf8_valid_from(
                    self.view(),
                    run as int,
                ) ==> utf8_valid_from(seg.view(), 0) && utf8_valid_from(self.view(), i as int + from.len() as int) by {
                    if utf8_valid_from(self.view(), 0) && utf8_valid_from(from.view(), 0) && utf8_valid_from(
                        self.view(),
                        run as int,
                    ) {
                        utf8_valid_match_end(self.view(), from.view(), i as int);
                        utf8_seq_len_cont(from.view(), 0, 0);
                        assert self.view()[i as int] == from.view()[0] by {
                            assert self.view().subrange(i as int, i as int + from.view().len())[0] == from.view()[0] by {};
                        };
                        utf8_valid_split_at(self.view(), run as int, i as int);
                    }
                };
                out.push_str(seg);
                out.push_str(to);
                i = i + from.len();
                run = i;
            } else {
                i = i + 1;
            }
        }
        let tail = s.slice(run, n);
        assert utf8_valid_from(self.view(), run as int) ==> utf8_valid_from(tail.view(), 0) by {
            if utf8_valid_from(self.view(), run as int) {
                assert tail.view().skip(0) == self.view().skip(run as int) by {};
                utf8_valid_shift(self.view(), tail.view(), run as int, 0);
            }
        };
        out.push_str(tail);
        return out;
    }

    /// Removes leading ASCII whitespace (` `, `\t`, `\r`, `\n`) in place.
    pub const fn trim_start(self: &mut String<A>)
        ensures self.view().len() <= old(self.view()).len()
        ensures utf8_valid_from(old(self.view()), 0) ==> utf8_valid_from(self.view(), 0)
    {
        let len = self.len();
        ghost let v0 = self.view();
        let mut start: usize = 0;
        while start < len
            invariant start <= len && len == self.len() && self.view() == v0
            invariant utf8_valid_from(v0, 0) ==> utf8_valid_from(v0, start as int)
        {
            let b = self.byte(start);
            if b != 32 && b != 9 && b != 10 && b != 13 {
                break;
            }
            assert utf8_seq_len(v0, start as int) == 1 by {};
            start = start + 1;
        }
        if start > 0 {
            self.shift_head(start, len);
            assert utf8_valid_from(v0, 0) ==> utf8_valid_from(self.view(), 0) by {
                if utf8_valid_from(v0, 0) {
                    assert self.view().skip(0) == v0.skip(start as int) by {};
                    utf8_valid_shift(v0, self.view(), start as int, 0);
                }
            };
        }
    }

    const fn shift_head(self: &mut String<A>, start: usize, len: usize)
        requires 0 < start && start <= len && len == self.len()
        ensures self.view() == old(self.view()).skip(start as int)
    {
        ghost let s0 = self.storage();
        let p = if self.is_large() {
            self.repr.large.ptr
        } else {
            (&mut self.repr.small.data[0]) as *mut u8
        };
        unsafe memmove(p, p + start, len - start);
        take_sub(s0, len as int, start as int, len as int);
        self.set_len(len - start);
    }

    /// Removes trailing ASCII whitespace (` `, `\t`, `\r`, `\n`) in place.
    pub const fn trim_end(self: &mut String<A>)
        ensures self.view().len() <= old(self.view()).len()
        ensures utf8_valid_from(old(self.view()), 0) ==> utf8_valid_from(self.view(), 0)
    {
        ghost let v0 = self.view();
        let mut len = self.len();
        while len > 0
            invariant len <= self.len() && self.view() == v0
            invariant len == self.len() || v0[len as int] < 0x80
        {
            let b = self.byte(len - 1);
            if b != 32 && b != 9 && b != 10 && b != 13 {
                break;
            }
            len = len - 1;
        }
        assert len == self.len() || (v0[len as int] & 0xC0) != 0x80 by {
            if len < self.len() {
                assert v0[len as int] < 0x80 by {};
            }
        };
        self.truncate(len);
    }

    /// Removes leading and trailing ASCII whitespace in place.
    pub const fn trim(self: &mut String<A>)
        ensures self.view().len() <= old(self.view()).len()
        ensures utf8_valid_from(old(self.view()), 0) ==> utf8_valid_from(self.view(), 0)
    {
        self.trim_end();
        self.trim_start();
    }

    /// Writes the bytes of `self` to stdout without a trailing newline.
    pub fn print(self: &String<A>)
        ensures true
    {
        unsafe fwrite(self.as_ptr(), 1, self.len(), std_out());
    }

    /// Writes the bytes of `self` followed by `\n` to stdout.
    pub fn println(self: &String<A>)
        ensures true
    {
        self.print();
        unsafe putchar(10);
    }

    /// Writes the bytes of `self` to stderr without a trailing newline.
    pub fn eprint(self: &String<A>)
        ensures true
    {
        unsafe fwrite(self.as_ptr(), 1, self.len(), std_err());
    }

    /// Writes the bytes of `self` followed by `\n` to stderr.
    pub fn eprintln(self: &String<A>)
        ensures true
    {
        self.eprint();
        unsafe fputc(10, std_err());
    }
}

extend<A: Allocator + Default> String<A> {
    /// Creates an empty inline string using the default allocator without heap allocation.
    pub fn new() String<A>
        ensures |r| r.view() == Seq::<u8>::empty()
    {
        return String::<A>::new_in(A::default());
    }

    /// Creates an empty string with room for at least `cap` bytes (stays inline if `cap <= SSO_CAP`).
    pub fn with_capacity(cap: usize) String<A>
        panics if cap > SSO_CAP && cap >= LARGE_BIT
        ensures |r| r.len() == 0 && r.capacity() >= cap && r.view() == Seq::<u8>::empty()
    {
        return String::<A>::with_capacity_in(A::default(), cap);
    }

    /// Creates an owned string holding a copy of `text`.
    pub fn from_str(text: str) String<A>
        panics if text.len() > SSO_CAP && text.len() >= LARGE_BIT
        ensures |r| r.view() == text.view()
    {
        return String::<A>::from_str_in(A::default(), text);
    }

    /// Creates an owned string by copying bytes up to the first NUL byte from C string `s`.
    ///
    /// Safety: `s` must point to a readable NUL-terminated byte sequence.
    pub unsafe fn from_cstr(s: *const char) String<A>
        panics if true
        ensures true
    {
        let n = strlen(s);
        let mut out = String::<A>::with_capacity(n);
        out.push_bytes(Slice::<u8> { ptr: s as *const u8, len: n });
        return out;
    }

    /// Creates a new string holding the base-10 representation of `value`.
    pub fn from_u64(value: u64) String<A>
        ensures |r| r.view().len() > 0 && r.view().len() <= 20 && utf8_valid_from(r.view(), 0)
    {
        dec_len_bounds(value);
        let mut s = String::<A>::new();
        s.push_u64(value);
        return s;
    }
    /// Creates a new string holding the base-10 representation of `value`.
    pub fn from_i64(value: i64) String<A>
        ensures |r| r.view().len() > 0 && r.view().len() <= 21 && utf8_valid_from(r.view(), 0)
    {
        let mut s = String::<A>::new();
        s.push_i64(value);
        return s;
    }
    /// Creates a new string holding the compact `%g` representation of `value`.
    pub fn from_f64(value: f64) String<A>
        panics if true
        ensures true
    {
        let mut s = String::<A>::new();
        s.push_f64(value);
        return s;
    }
    /// Creates a new string holding the base-16 representation of `value` without a `0x` prefix.
    pub fn from_hex(value: u64, upper: bool) String<A>
        ensures |r| r.view().len() == hex_len(value) && utf8_valid_from(r.view(), 0)
    {
        hex_len_bounds(value);
        let mut s = String::<A>::new();
        s.push_hex(value, upper);
        return s;
    }
}

extend<A: Allocator> String<A> {
    @cold
    @noinline
    fn free_large(self: &mut String<A>)
        requires self.is_large()
    {
        unsafe self.alloc.dealloc(self.repr.large.ptr, self.capacity(), 1);
        self.repr.small.len = 0;
    }
}

extend<A: Allocator> String<A> as Free {
    pub fn free(self: &mut String<A>) {
        if self.is_large() {
            self.free_large();
            return;
        }
        self.repr.small.len = 0;
    }
}

extend<A: Allocator> String<A> as Eq {
    spec fn equiv(self: &String<A>, other: &String<A>) bool {
        return self.view() == other.view();
    }

    pub fn eq(self: &String<A>, other: &String<A>) bool {
        return self.equals(other);
    }

    lemma equiv_refl(a: &String<A>) {}

    lemma equiv_sym(a: &String<A>, b: &String<A>) {}

    lemma equiv_trans(a: &String<A>, b: &String<A>, c: &String<A>) {}
}

extend<A: Allocator> String<A> as Hash {
    spec fn hash_chunks(self: &String<A>) Seq<Seq<u8>> {
        return Seq::<Seq<u8>>::empty().push(self.view()).push(Seq::<u8>::empty().push(0xFF));
    }

    lemma hash_equiv(a: &String<A>, b: &String<A>) {}

    pub fn hash_into<H: Hasher>(self: &String<A>, h: &mut H) {
        self.as_str().hash_into(h);
    }
}

extend<A: Allocator> str as Equivalent<String<A>> {
    pub const fn equivalent(self: &str, key: &String<A>) bool {
        return *self == key.as_str();
    }
}

extend<A: Allocator> String<A> as Ord {
    spec fn less(self: &String<A>, other: &String<A>) bool {
        return seq_less(self.view(), other.view());
    }

    pub fn cmp(self: &String<A>, other: &String<A>) i32 {
        let a = self.bytes_slice();
        let b = other.bytes_slice();
        let la = a.len;
        let lb = b.len;
        let mut n = la;
        if lb < la {
            n = lb;
        }
        bytes_prefix(self.view(), other.view(), n as int);
        if n > 0 {
            let c = unsafe memcmp(a.ptr, b.ptr, n);
            if c != 0 {
                return c;
            }
        }
        if la < lb {
            return -1;
        }
        if la > lb {
            return 1;
        }
        return 0;
    }

    lemma less_irrefl(a: &String<A>) {
        seq_less_irrefl(a.view());
    }

    lemma less_trans(a: &String<A>, b: &String<A>, c: &String<A>) {
        seq_less_trans(a.view(), b.view(), c.view());
    }

    lemma less_total(a: &String<A>, b: &String<A>) {
        seq_less_total(a.view(), b.view());
        if seq_equiv(a.view(), b.view()) {
            bytes_equiv(a.view(), b.view());
        }
    }

    lemma less_equiv(a: &String<A>, b: &String<A>, c: &String<A>) {
        seq_equiv_refl(a.view());
        seq_less_equiv(a.view(), b.view(), c.view());
    }
}

extend<A: Allocator + Default> String<A> as Default {
    pub fn default() String<A>
        ensures |r| r.view() == Seq::<u8>::empty()
    {
        return String::<A>::new();
    }
}

extend<A: Allocator + Default> String<A> as From<str> {
    pub fn from(value: str) String<A>
        panics if value.len() > SSO_CAP && value.len() >= LARGE_BIT
        ensures |r| r.view() == value.view()
    {
        return String::<A>::from_str(value);
    }
}

extend<A: Allocator> String<A> as Clone {
    pub fn clone(self: &String<A>) String<A> {
        let n = self.len();
        let mut s = String::<A>::with_capacity_in(self.alloc, n);
        if n > 0 {
            let p = if s.is_large() {
                s.repr.large.ptr
            } else {
                (&mut s.repr.small.data[0]) as *mut u8
            };
            unsafe memcpy(p, self.as_ptr(), n);
            s.set_len(n);
        }
        return s;
    }
}

extend<A: Allocator> String<A> as Format {
    pub fn fmt(self: &String<A>) String<Global>
        ensures |r| r.view() == self.view()
    {
        return String::<Global>::from_str(self.as_str());
    }

    pub fn fmt_into(self: &String<A>, out: &mut String<Global>) {
        out.push_str(self.as_str());
    }
}

extend<A: Allocator> String<A> as Writer {
    pub fn write(self: &mut String<A>, bytes: []u8) Result<usize, IoError>
        ensures |r| old(self.view()).len() + bytes.view().len() < LARGE_BIT as int ==> r == Ok(bytes.len()) && self.view() == old(self.view()).concat(
            bytes.view(),
        )
        ensures |r| old(self.view()).len() + bytes.view().len() >= LARGE_BIT as int ==> r.is_err() && self.view() == old(self.view())
    {
        if bytes.len() >= LARGE_BIT - self.len() {
            return Err(IoError::new(IoErrorKind::LimitExceeded, IoOp::Write));
        }
        self.push_bytes(bytes);
        return Ok(bytes.len());
    }
}

extend<A: Allocator> String<A> as Len {
    pub const fn len(self: &String<A>) usize
        ensures |r| self.repr.small.len >= 0x80 && r == self.repr.large.len || self.repr.small.len < 0x80 && r == self.repr.small.len as usize
        ensures |r| r as int == self.view().len()
    {
        if self.is_large() {
            return self.repr.large.len;
        }
        return self.repr.small.len as usize;
    }
}

extend<A: Allocator> String<A> as Index<u8, str> {
    pub fn index(self: &String<A>, i: usize) &u8 {
        if i >= self.len() {
            panic_parts(type_info::<Self>().qualified_name, "[i]: index out of bounds");
        }
        return &self.bytes_slice()[i];
    }
    pub fn index_range(self: &String<A>, r: Range<usize>) str {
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
        return self.as_str().slice(r.start, hi);
    }
}

/// Formats arguments into a new [`String`] using `{}` placeholders (`{{`/`}}` for literal braces).
///
/// Builtin rewritten by the compiler into `sugar_fmt_*` calls so constant arguments const-fold.
pub fn format(_fmt: str, ...) String {
    return String::<Global>::new();
}
/// Formats and writes to stdout without a trailing newline (compiler-lowered builtin).
pub fn print(_fmt: str, ...) {}
/// Formats and writes to stdout followed by a newline (compiler-lowered builtin).
pub fn println(_fmt: str, ...) {}
/// Formats and writes to stderr without a trailing newline (compiler-lowered builtin).
pub fn eprint(_fmt: str, ...) {}
/// Formats and writes to stderr followed by a newline (compiler-lowered builtin).
pub fn eprintln(_fmt: str, ...) {}

/// Compiler desugaring shim for `print`: writes `f` to stdout and consumes it.
pub fn sugar_print(f: String) {
    f.print();
}
/// Compiler desugaring shim for `println`: writes `f` plus newline to stdout and consumes it.
pub fn sugar_println(f: String) {
    f.println();
}
/// Compiler desugaring shim for `eprint`: writes `f` to stderr and consumes it.
pub fn sugar_eprint(f: String) {
    f.eprint();
}
/// Compiler desugaring shim for `eprintln`: writes `f` plus newline to stderr and consumes it.
pub fn sugar_eprintln(f: String) {
    f.eprintln();
}
/// Compiler desugaring shim for literal `print`: writes `s` directly to stdout without allocating a `String`.
pub fn sugar_print_str(s: str)
    ensures true
{
    if s.len() != 0 {
        unsafe fwrite(s.ptr(), 1, s.len(), std_out());
    }
}
/// Compiler desugaring shim for literal `println` without interior NUL bytes: writes `s` plus newline via `puts`.
pub fn sugar_println_cstr(s: str)
    ensures true
{
    unsafe puts(s.ptr() as *const char);
}
/// Compiler desugaring shim for literal `println`: writes `s` plus newline directly to stdout without allocating a `String`.
pub fn sugar_println_str(s: str)
    ensures true
{
    if s.len() != 0 {
        unsafe fwrite(s.ptr(), 1, s.len(), std_out());
    }
    unsafe putchar(10);
}
/// Compiler desugaring shim for literal `eprint`: writes `s` directly to stderr without allocating a `String`.
pub fn sugar_eprint_str(s: str)
    ensures true
{
    if s.len() != 0 {
        unsafe fwrite(s.ptr(), 1, s.len(), std_err());
    }
}
/// Compiler desugaring shim for literal `eprintln`: writes `s` plus newline directly to stderr without allocating a `String`.
pub fn sugar_eprintln_str(s: str)
    ensures true
{
    if s.len() != 0 {
        unsafe fwrite(s.ptr(), 1, s.len(), std_err());
    }
    unsafe fputc(10, std_err());
}
/// Compiler desugaring shim for `format_into`: appends `f` into `dst` and consumes `f`.
pub fn sugar_format_into(dst: &mut String, f: String)
    panics if dst.view().len() + f.view().len() >= LARGE_BIT as int
    ensures dst.view() == old(dst.view()).concat(f.view())
{
    dst.push_string(&f);
}

extend<A: Allocator> String<A> {
    /// Compiler-lowered formatted append directly into `self` using `{}` placeholders.
    ///
    /// The stub body is never executed; calls are rewritten by the compiler.
    pub fn format_into(self: &mut String<A>, _fmt: str, ...) {}
}

/// Compiler desugaring shim: starts a `format` accumulator string.
pub fn sugar_fmt_new() String
    ensures |r| r.view() == Seq::<u8>::empty()
{
    return String::<Global>::new();
}
/// Compiler desugaring shim for matchertext interpolation: appends `piece` after verifying balanced ASCII `()`, `[]`, `{}`.
///
/// Panics: if `piece` has unmatched or mismatched delimiters.
pub fn sugar_mt_splice(mut s: String, piece: String) String
    panics if true
    ensures |r| r.view() == old(s.view()).concat(old(piece.view()))
    ensures |r| utf8_valid_from(old(s.view()), 0) && utf8_valid_from(old(piece.view()), 0) ==> utf8_valid_from(
        r.view(),
        0,
    )
{
    let v = piece.as_str();
    let mut st = Vector::<u8>::new();
    let mut ok = true;
    for i in 0..v.len() {
        let b = v[i];
        if b == b'(' || b == b'[' || b == b'{' {
            st.push(b);
        } else if b == b')' || b == b']' || b == b'}' {
            let need = if b == b')' {
                b'('
            } else if b == b']' {
                b'['
            } else {
                b'{'
            };
            if st.len() == 0 || st.pop().unwrap() != need {
                ok = false;
                break;
            }
        }
    }
    if !ok || st.len() != 0 {
        panic("matchertext interpolation: value is not matchertext (unmatched ASCII matcher)");
    }
    s.push_string(&piece);
    return s;
}
/// Compiler `format` shim: appends `str` `v` to `s`.
pub fn sugar_fmt_str(mut s: String, v: str) String
    panics if s.view().len() + v.view().len() >= LARGE_BIT as int
    ensures |r| r.view() == old(s.view()).concat(v.view())
    ensures |r| utf8_valid_from(old(s.view()), 0) && utf8_valid_from(v.view(), 0) ==> utf8_valid_from(r.view(), 0)
{
    s.push_str(v);
    return s;
}
/// Compiler `format` shim: appends borrowed `&String` `v` to `s`.
pub fn sugar_fmt_string(mut s: String, v: &String) String
    panics if s.view().len() + v.view().len() >= LARGE_BIT as int
    ensures |r| r.view() == old(s.view()).concat(v.view())
    ensures |r| utf8_valid_from(old(s.view()), 0) && utf8_valid_from(v.view(), 0) ==> utf8_valid_from(r.view(), 0)
{
    s.push_string(v);
    return s;
}
/// Compiler `format` shim: appends owned `String` `v` to `s` and consumes it.
pub fn sugar_fmt_owned(mut s: String, v: String) String
    panics if s.view().len() + v.view().len() >= LARGE_BIT as int
    ensures |r| r.view() == old(s.view()).concat(old(v.view()))
    ensures |r| utf8_valid_from(old(s.view()), 0) && utf8_valid_from(old(v.view()), 0) ==> utf8_valid_from(r.view(), 0)
{
    s.push_string(&v);
    return s;
}
/// Compiler `format` shim: appends signed integer `v` in decimal to `s`.
pub fn sugar_fmt_i64(mut s: String, v: i64) String
    panics if s.view().len() + 21 >= LARGE_BIT as int
    ensures |r| utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(r.view(), 0)
{
    s.push_i64(v);
    return s;
}
/// Compiler `format` shim: appends unsigned integer `v` in decimal to `s`.
pub fn sugar_fmt_u64(mut s: String, v: u64) String
    panics if s.view().len() + 20 >= LARGE_BIT as int
    ensures |r| utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(r.view(), 0)
{
    dec_len_bounds(v);
    s.push_u64(v);
    return s;
}
/// Compiler `format` shim: appends `isize` `v` in decimal to `s`.
pub fn sugar_fmt_isize(mut s: String, v: isize) String
    panics if s.view().len() + 21 >= LARGE_BIT as int
    ensures |r| utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(r.view(), 0)
{
    s.push_i64(v as i64);
    return s;
}
/// Compiler `format` shim: appends `usize` `v` in decimal to `s`.
pub fn sugar_fmt_usize(mut s: String, v: usize) String
    panics if s.view().len() + 20 >= LARGE_BIT as int
    ensures |r| utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(r.view(), 0)
{
    dec_len_bounds(v as u64);
    s.push_u64(v as u64);
    return s;
}
/// Compiler `format` shim: appends `f64` `v` with default precision to `s`.
pub fn sugar_fmt_f64(mut s: String, v: f64) String
    panics if true
    ensures |r| r.len() >= old(s.len())
{
    s.push_f64(v);
    return s;
}
/// Compiler `format` shim: appends `f64` `v` with `prec` fractional digits to `s`.
pub fn sugar_fmt_f64_prec(mut s: String, v: f64, prec: u32) String
    panics if true
    ensures |r| r.len() >= old(s.len())
{
    s.push_f64_prec(v, prec);
    return s;
}
/// Compiler `format` shim: appends `"true"` or `"false"` to `s`.
pub fn sugar_fmt_bool(mut s: String, v: bool) String
    panics if s.view().len() + 5 >= LARGE_BIT as int
    ensures |r| utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(r.view(), 0)
{
    if v {
        s.push_byte(b't');
        s.push_byte(b'r');
        s.push_byte(b'u');
        s.push_byte(b'e');
    } else {
        s.push_byte(b'f');
        s.push_byte(b'a');
        s.push_byte(b'l');
        s.push_byte(b's');
        s.push_byte(b'e');
    }
    return s;
}
/// Compiler `format` shim: appends `char` `v` as one byte to `s`.
pub fn sugar_fmt_char(mut s: String, v: char) String
    panics if s.view().len() + 1 >= LARGE_BIT as int
    ensures |r| r.view() == old(s.view()).push(v as u8)
{
    s.push_byte(v as u8);
    return s;
}
/// Compiler `format` shim: appends `i64` `v` in lowercase hexadecimal to `s`.
pub fn sugar_fmt_hex_i(mut s: String, v: i64) String
    panics if s.view().len() + 17 >= LARGE_BIT as int
    ensures |r| utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(r.view(), 0)
{
    s.push_hex_i64(v, false);
    return s;
}
/// Compiler `format` shim: appends `i64` `v` in uppercase hexadecimal to `s`.
pub fn sugar_fmt_hex_i_up(mut s: String, v: i64) String
    panics if s.view().len() + 17 >= LARGE_BIT as int
    ensures |r| utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(r.view(), 0)
{
    s.push_hex_i64(v, true);
    return s;
}
/// Compiler `format` shim: appends `u64` `v` in lowercase hexadecimal to `s`.
pub fn sugar_fmt_hex_u(mut s: String, v: u64) String
    panics if s.view().len() + 16 >= LARGE_BIT as int
    ensures |r| utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(r.view(), 0)
{
    hex_len_bounds(v);
    s.push_hex(v, false);
    return s;
}
/// Compiler `format` shim: appends `u64` `v` in uppercase hexadecimal to `s`.
pub fn sugar_fmt_hex_u_up(mut s: String, v: u64) String
    panics if s.view().len() + 16 >= LARGE_BIT as int
    ensures |r| utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(r.view(), 0)
{
    hex_len_bounds(v);
    s.push_hex(v, true);
    return s;
}
/// Compiler `format` shim: appends `char` `v` in lowercase hexadecimal to `s`.
pub fn sugar_fmt_hex_c(mut s: String, v: char) String
    panics if s.view().len() + 16 >= LARGE_BIT as int
    ensures |r| utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(r.view(), 0)
{
    hex_len_bounds(v as u64);
    s.push_hex(v as u64, false);
    return s;
}
/// Compiler `format` shim: appends `char` `v` in uppercase hexadecimal to `s`.
pub fn sugar_fmt_hex_c_up(mut s: String, v: char) String
    panics if s.view().len() + 16 >= LARGE_BIT as int
    ensures |r| utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(r.view(), 0)
{
    hex_len_bounds(v as u64);
    s.push_hex(v as u64, true);
    return s;
}
/// Compiler `format` shim: appends `isize` `v` in lowercase hexadecimal to `s`.
pub fn sugar_fmt_hex_is(mut s: String, v: isize) String
    panics if s.view().len() + 17 >= LARGE_BIT as int
    ensures |r| utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(r.view(), 0)
{
    s.push_hex_i64(v as i64, false);
    return s;
}
/// Compiler `format` shim: appends `isize` `v` in uppercase hexadecimal to `s`.
pub fn sugar_fmt_hex_is_up(mut s: String, v: isize) String
    panics if s.view().len() + 17 >= LARGE_BIT as int
    ensures |r| utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(r.view(), 0)
{
    s.push_hex_i64(v as i64, true);
    return s;
}
/// Compiler `format` shim: appends `usize` `v` in lowercase hexadecimal to `s`.
pub fn sugar_fmt_hex_us(mut s: String, v: usize) String
    panics if s.view().len() + 16 >= LARGE_BIT as int
    ensures |r| utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(r.view(), 0)
{
    hex_len_bounds(v as u64);
    s.push_hex(v as u64, false);
    return s;
}
/// Compiler `format` shim: appends `usize` `v` in uppercase hexadecimal to `s`.
pub fn sugar_fmt_hex_us_up(mut s: String, v: usize) String
    panics if s.view().len() + 16 >= LARGE_BIT as int
    ensures |r| utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(r.view(), 0)
{
    hex_len_bounds(v as u64);
    s.push_hex(v as u64, true);
    return s;
}
/// Compiler `format` shim: appends low 8 bits of `v` in binary to `s`.
pub fn sugar_fmt_bin8(mut s: String, v: i64) String
    panics if s.view().len() + 64 >= LARGE_BIT as int
    ensures |r| utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(r.view(), 0)
{
    let x = (v & 0xFF) as u64;
    bin_len_bounds(x);
    s.push_bin(x);
    return s;
}
/// Compiler `format` shim: appends low 16 bits of `v` in binary to `s`.
pub fn sugar_fmt_bin16(mut s: String, v: i64) String
    panics if s.view().len() + 64 >= LARGE_BIT as int
    ensures |r| utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(r.view(), 0)
{
    let x = (v & 0xFFFF) as u64;
    bin_len_bounds(x);
    s.push_bin(x);
    return s;
}
/// Compiler `format` shim: appends low 32 bits of `v` in binary to `s`.
pub fn sugar_fmt_bin32(mut s: String, v: i64) String
    panics if s.view().len() + 64 >= LARGE_BIT as int
    ensures |r| utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(r.view(), 0)
{
    let x = (v & 0xFFFFFFFF) as u64;
    bin_len_bounds(x);
    s.push_bin(x);
    return s;
}
/// Compiler `format` shim: appends signed 64-bit `v` in binary to `s`.
pub fn sugar_fmt_bin64i(mut s: String, v: i64) String
    panics if s.view().len() + 64 >= LARGE_BIT as int
    ensures |r| utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(r.view(), 0)
{
    bin_len_bounds(v as u64);
    s.push_bin(v as u64);
    return s;
}
/// Compiler `format` shim: appends unsigned 64-bit `v` in binary to `s`.
pub fn sugar_fmt_bin64u(mut s: String, v: u64) String
    panics if s.view().len() + 64 >= LARGE_BIT as int
    ensures |r| utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(r.view(), 0)
{
    bin_len_bounds(v);
    s.push_bin(v);
    return s;
}
/// Compiler `format` shim: appends `char` `v` in binary to `s`.
pub fn sugar_fmt_bin_c(mut s: String, v: char) String
    panics if s.view().len() + 64 >= LARGE_BIT as int
    ensures |r| utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(r.view(), 0)
{
    bin_len_bounds(v as u64);
    s.push_bin(v as u64);
    return s;
}
/// Compiler `format` shim: appends `isize` `v` in binary to `s`.
pub fn sugar_fmt_bin_is(mut s: String, v: isize) String
    panics if s.view().len() + 64 >= LARGE_BIT as int
    ensures |r| utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(r.view(), 0)
{
    let x = (v as i64) as u64;
    bin_len_bounds(x);
    s.push_bin(x);
    return s;
}
/// Compiler `format` shim: appends `usize` `v` in binary to `s`.
pub fn sugar_fmt_bin_us(mut s: String, v: usize) String
    panics if s.view().len() + 64 >= LARGE_BIT as int
    ensures |r| utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(r.view(), 0)
{
    bin_len_bounds(v as u64);
    s.push_bin(v as u64);
    return s;
}
/// Compiler `format` shim: appends a borrowed `Format` value to `s`.
pub fn sugar_fmt_val<T: Format>(mut s: String, v: &T) String
    panics if true
    ensures true
{
    v.fmt_into(&mut s);
    return s;
}
/// Compiler `format` shim: appends an owned `Format` value to `s` and consumes it.
pub fn sugar_fmt_val_owned<T: Format>(mut s: String, v: T) String
    panics if true
    ensures true
{
    v.fmt_into(&mut s);
    return s;
}
/// Compiler `format` shim: appends `piece` left-aligned in `width` bytes padded with `fill`.
pub fn sugar_fmt_pad_l(mut s: String, piece: String, width: usize, fill: str) String
    panics if true
    ensures |r| r.len() >= old(s.len())
{
    let from = s.len();
    s.push_string(&piece);
    s.pad_at(from, width, sugar_fill_byte(fill), 0u8);
    return s;
}
/// Compiler `format` shim: appends `piece` right-aligned in `width` bytes padded with `fill`.
pub fn sugar_fmt_pad_r(mut s: String, piece: String, width: usize, fill: str) String
    panics if true
    ensures |r| r.len() >= old(s.len())
{
    let from = s.len();
    s.push_string(&piece);
    s.pad_at(from, width, sugar_fill_byte(fill), 1u8);
    return s;
}
/// Compiler `format` shim: appends `piece` centered in `width` bytes padded with `fill`.
pub fn sugar_fmt_pad_c(mut s: String, piece: String, width: usize, fill: str) String
    panics if true
    ensures |r| r.len() >= old(s.len())
{
    let from = s.len();
    s.push_string(&piece);
    s.pad_at(from, width, sugar_fill_byte(fill), 2u8);
    return s;
}
const fn sugar_fill_byte(fill: str) u8
    ensures |r| fill.len() == 0 ==> r == b' '
    ensures |r| fill.len() > 0 ==> r == fill.view()[0]
{
    if fill.len() == 0 {
        return b' ';
    }
    return fill.byte_at(0);
}

/// Compiler `format`/`format_into` shim: appends a single raw byte `b` directly into `s`.
@noinline
pub fn sugar_fmt_byte_in(s: &mut String, b: u8)
    panics if s.view().len() + 1 >= LARGE_BIT as int
    ensures s.view() == old(s.view()).push(b)
    ensures utf8_valid_from(old(s.view()), 0) && b < 0x80 ==> utf8_valid_from(s.view(), 0)
{
    s.push_byte(b);
}
/// Compiler `format`/`format_into` shim: appends literal segment `v` directly into `s`.
/// Uses `sugar_fmt_byte_in` for 1-byte segments so call sites need no `.rodata` slice.
pub fn sugar_fmt_lit_in(s: &mut String, v: str)
    panics if s.view().len() + v.view().len() >= LARGE_BIT as int
    ensures s.view() == old(s.view()).concat(v.view())
    ensures utf8_valid_from(old(s.view()), 0) && utf8_valid_from(v.view(), 0) ==> utf8_valid_from(s.view(), 0)
{
    if v.len() == 1 {
        let b = v.byte_at(0);
        ghost let v0 = s.view();
        sugar_fmt_byte_in(s, b);
        assert v.view() == Seq::<u8>::empty().push(b) by {
            assert v.view().len() == 1 by {};
            assert v.view()[0] == b by {};
        };
        assert v0.push(b) == v0.concat(v.view()) by {};
        assert utf8_valid_from(v0, 0) && utf8_valid_from(v.view(), 0) ==> utf8_valid_from(s.view(), 0) by {
            if utf8_valid_from(v0, 0) && utf8_valid_from(v.view(), 0) {
                utf8_valid_concat(v0, v.view());
            }
        };
    } else {
        s.push_str(v);
    }
}
/// Compiler `format`/`format_into` shim: appends `str` `v` directly into `s`.
pub fn sugar_fmt_str_in(s: &mut String, v: str)
    panics if s.view().len() + v.view().len() >= LARGE_BIT as int
    ensures s.view() == old(s.view()).concat(v.view())
    ensures utf8_valid_from(old(s.view()), 0) && utf8_valid_from(v.view(), 0) ==> utf8_valid_from(s.view(), 0)
{
    s.push_str(v);
}
/// Compiler `format`/`format_into` shim: appends borrowed `&String` `v` directly into `s`.
pub fn sugar_fmt_string_in(s: &mut String, v: &String)
    panics if s.view().len() + v.view().len() >= LARGE_BIT as int
    ensures s.view() == old(s.view()).concat(v.view())
    ensures utf8_valid_from(old(s.view()), 0) && utf8_valid_from(v.view(), 0) ==> utf8_valid_from(s.view(), 0)
{
    s.push_string(v);
}
/// Compiler `format`/`format_into` shim: appends owned `String` `v` directly into `s` and consumes it.
pub fn sugar_fmt_owned_in(s: &mut String, v: String)
    panics if s.view().len() + v.view().len() >= LARGE_BIT as int
    ensures s.view() == old(s.view()).concat(old(v.view()))
    ensures utf8_valid_from(old(s.view()), 0) && utf8_valid_from(old(v.view()), 0) ==> utf8_valid_from(s.view(), 0)
{
    s.push_string(&v);
}
/// Compiler `format`/`format_into` shim: appends signed integer `v` in decimal directly into `s`.
pub fn sugar_fmt_i64_in(s: &mut String, v: i64)
    panics if s.view().len() + 21 >= LARGE_BIT as int
    ensures utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(s.view(), 0)
{
    s.push_i64(v);
}
/// Compiler `format`/`format_into` shim: appends unsigned integer `v` in decimal directly into `s`.
pub fn sugar_fmt_u64_in(s: &mut String, v: u64)
    panics if s.view().len() + 20 >= LARGE_BIT as int
    ensures utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(s.view(), 0)
{
    dec_len_bounds(v);
    s.push_u64(v);
}
/// Compiler `format`/`format_into` shim: appends `isize` `v` in decimal directly into `s`.
pub fn sugar_fmt_isize_in(s: &mut String, v: isize)
    panics if s.view().len() + 21 >= LARGE_BIT as int
    ensures utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(s.view(), 0)
{
    s.push_i64(v as i64);
}
/// Compiler `format`/`format_into` shim: appends `usize` `v` in decimal directly into `s`.
pub fn sugar_fmt_usize_in(s: &mut String, v: usize)
    panics if s.view().len() + 20 >= LARGE_BIT as int
    ensures utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(s.view(), 0)
{
    dec_len_bounds(v as u64);
    s.push_u64(v as u64);
}
/// Compiler `format`/`format_into` shim: appends `f64` `v` with default precision directly into `s`.
pub fn sugar_fmt_f64_in(s: &mut String, v: f64)
    panics if true
    ensures s.len() >= old(s.len())
{
    s.push_f64(v);
}
/// Compiler `format`/`format_into` shim: appends `f64` `v` with `prec` fractional digits directly into `s`.
pub fn sugar_fmt_f64_prec_in(s: &mut String, v: f64, prec: u32)
    panics if true
    ensures s.len() >= old(s.len())
{
    s.push_f64_prec(v, prec);
}
/// Compiler `format`/`format_into` shim: appends `"true"` or `"false"` directly into `s`.
pub fn sugar_fmt_bool_in(s: &mut String, v: bool)
    panics if s.view().len() + 5 >= LARGE_BIT as int
    ensures utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(s.view(), 0)
{
    if v {
        s.push_byte(b't');
        s.push_byte(b'r');
        s.push_byte(b'u');
        s.push_byte(b'e');
    } else {
        s.push_byte(b'f');
        s.push_byte(b'a');
        s.push_byte(b'l');
        s.push_byte(b's');
        s.push_byte(b'e');
    }
}
/// Compiler `format`/`format_into` shim: appends `char` `v` as one byte directly into `s`.
pub fn sugar_fmt_char_in(s: &mut String, v: char)
    panics if s.view().len() + 1 >= LARGE_BIT as int
    ensures s.view() == old(s.view()).push(v as u8)
{
    s.push_byte(v as u8);
}
/// Compiler `format`/`format_into` shim: appends `i64` `v` in lowercase hexadecimal directly into `s`.
pub fn sugar_fmt_hex_i_in(s: &mut String, v: i64)
    panics if s.view().len() + 17 >= LARGE_BIT as int
    ensures utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(s.view(), 0)
{
    s.push_hex_i64(v, false);
}
/// Compiler `format`/`format_into` shim: appends `i64` `v` in uppercase hexadecimal directly into `s`.
pub fn sugar_fmt_hex_i_up_in(s: &mut String, v: i64)
    panics if s.view().len() + 17 >= LARGE_BIT as int
    ensures utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(s.view(), 0)
{
    s.push_hex_i64(v, true);
}
/// Compiler `format`/`format_into` shim: appends `u64` `v` in lowercase hexadecimal directly into `s`.
pub fn sugar_fmt_hex_u_in(s: &mut String, v: u64)
    panics if s.view().len() + 16 >= LARGE_BIT as int
    ensures utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(s.view(), 0)
{
    hex_len_bounds(v);
    s.push_hex(v, false);
}
/// Compiler `format`/`format_into` shim: appends `u64` `v` in uppercase hexadecimal directly into `s`.
pub fn sugar_fmt_hex_u_up_in(s: &mut String, v: u64)
    panics if s.view().len() + 16 >= LARGE_BIT as int
    ensures utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(s.view(), 0)
{
    hex_len_bounds(v);
    s.push_hex(v, true);
}
/// Compiler `format`/`format_into` shim: appends `char` `v` in lowercase hexadecimal directly into `s`.
pub fn sugar_fmt_hex_c_in(s: &mut String, v: char)
    panics if s.view().len() + 16 >= LARGE_BIT as int
    ensures utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(s.view(), 0)
{
    hex_len_bounds(v as u64);
    s.push_hex(v as u64, false);
}
/// Compiler `format`/`format_into` shim: appends `char` `v` in uppercase hexadecimal directly into `s`.
pub fn sugar_fmt_hex_c_up_in(s: &mut String, v: char)
    panics if s.view().len() + 16 >= LARGE_BIT as int
    ensures utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(s.view(), 0)
{
    hex_len_bounds(v as u64);
    s.push_hex(v as u64, true);
}
/// Compiler `format`/`format_into` shim: appends `isize` `v` in lowercase hexadecimal directly into `s`.
pub fn sugar_fmt_hex_is_in(s: &mut String, v: isize)
    panics if s.view().len() + 17 >= LARGE_BIT as int
    ensures utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(s.view(), 0)
{
    s.push_hex_i64(v as i64, false);
}
/// Compiler `format`/`format_into` shim: appends `isize` `v` in uppercase hexadecimal directly into `s`.
pub fn sugar_fmt_hex_is_up_in(s: &mut String, v: isize)
    panics if s.view().len() + 17 >= LARGE_BIT as int
    ensures utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(s.view(), 0)
{
    s.push_hex_i64(v as i64, true);
}
/// Compiler `format`/`format_into` shim: appends `usize` `v` in lowercase hexadecimal directly into `s`.
pub fn sugar_fmt_hex_us_in(s: &mut String, v: usize)
    panics if s.view().len() + 16 >= LARGE_BIT as int
    ensures utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(s.view(), 0)
{
    hex_len_bounds(v as u64);
    s.push_hex(v as u64, false);
}
/// Compiler `format`/`format_into` shim: appends `usize` `v` in uppercase hexadecimal directly into `s`.
pub fn sugar_fmt_hex_us_up_in(s: &mut String, v: usize)
    panics if s.view().len() + 16 >= LARGE_BIT as int
    ensures utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(s.view(), 0)
{
    hex_len_bounds(v as u64);
    s.push_hex(v as u64, true);
}
/// Compiler `format`/`format_into` shim: appends low 8 bits of `v` in binary directly into `s`.
pub fn sugar_fmt_bin8_in(s: &mut String, v: i64)
    panics if s.view().len() + 64 >= LARGE_BIT as int
    ensures utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(s.view(), 0)
{
    let x = (v & 0xFF) as u64;
    bin_len_bounds(x);
    s.push_bin(x);
}
/// Compiler `format`/`format_into` shim: appends low 16 bits of `v` in binary directly into `s`.
pub fn sugar_fmt_bin16_in(s: &mut String, v: i64)
    panics if s.view().len() + 64 >= LARGE_BIT as int
    ensures utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(s.view(), 0)
{
    let x = (v & 0xFFFF) as u64;
    bin_len_bounds(x);
    s.push_bin(x);
}
/// Compiler `format`/`format_into` shim: appends low 32 bits of `v` in binary directly into `s`.
pub fn sugar_fmt_bin32_in(s: &mut String, v: i64)
    panics if s.view().len() + 64 >= LARGE_BIT as int
    ensures utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(s.view(), 0)
{
    let x = (v & 0xFFFFFFFF) as u64;
    bin_len_bounds(x);
    s.push_bin(x);
}
/// Compiler `format`/`format_into` shim: appends signed 64-bit `v` in binary directly into `s`.
pub fn sugar_fmt_bin64i_in(s: &mut String, v: i64)
    panics if s.view().len() + 64 >= LARGE_BIT as int
    ensures utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(s.view(), 0)
{
    bin_len_bounds(v as u64);
    s.push_bin(v as u64);
}
/// Compiler `format`/`format_into` shim: appends unsigned 64-bit `v` in binary directly into `s`.
pub fn sugar_fmt_bin64u_in(s: &mut String, v: u64)
    panics if s.view().len() + 64 >= LARGE_BIT as int
    ensures utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(s.view(), 0)
{
    bin_len_bounds(v);
    s.push_bin(v);
}
/// Compiler `format`/`format_into` shim: appends `char` `v` in binary directly into `s`.
pub fn sugar_fmt_bin_c_in(s: &mut String, v: char)
    panics if s.view().len() + 64 >= LARGE_BIT as int
    ensures utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(s.view(), 0)
{
    bin_len_bounds(v as u64);
    s.push_bin(v as u64);
}
/// Compiler `format`/`format_into` shim: appends `isize` `v` in binary directly into `s`.
pub fn sugar_fmt_bin_is_in(s: &mut String, v: isize)
    panics if s.view().len() + 64 >= LARGE_BIT as int
    ensures utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(s.view(), 0)
{
    let x = (v as i64) as u64;
    bin_len_bounds(x);
    s.push_bin(x);
}
/// Compiler `format`/`format_into` shim: appends `usize` `v` in binary directly into `s`.
pub fn sugar_fmt_bin_us_in(s: &mut String, v: usize)
    panics if s.view().len() + 64 >= LARGE_BIT as int
    ensures utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(s.view(), 0)
{
    bin_len_bounds(v as u64);
    s.push_bin(v as u64);
}
/// Compiler `format`/`format_into` shim: appends a borrowed `Format` value directly into `s`.
pub fn sugar_fmt_val_in<T: Format>(s: &mut String, v: &T)
    panics if true
    ensures true
{
    v.fmt_into(s);
}
/// Compiler `format`/`format_into` shim: appends an owned `Format` value directly into `s` and consumes it.
pub fn sugar_fmt_val_owned_in<T: Format>(s: &mut String, v: T)
    panics if true
    ensures true
{
    v.fmt_into(s);
}
/// Compiler `format`/`format_into` shim: records the current byte offset of `s` before a padded field.
@always_inline
pub const fn sugar_fmt_mark(s: &mut String) usize
    ensures |r| r == s.len()
{
    return s.len();
}
/// Compiler `format`/`format_into` shim: pads the suffix of `s` starting at `from` left-aligned to `width`.
pub fn sugar_fmt_pad_l_at(s: &mut String, from: usize, width: usize, fill: str)
    panics if true
    ensures true
{
    s.pad_at(from, width, sugar_fill_byte(fill), 0u8);
}
/// Compiler `format`/`format_into` shim: pads the suffix of `s` starting at `from` right-aligned to `width`.
pub fn sugar_fmt_pad_r_at(s: &mut String, from: usize, width: usize, fill: str)
    panics if true
    ensures true
{
    s.pad_at(from, width, sugar_fill_byte(fill), 1u8);
}
/// Compiler `format`/`format_into` shim: pads the suffix of `s` starting at `from` centered to `width`.
pub fn sugar_fmt_pad_c_at(s: &mut String, from: usize, width: usize, fill: str)
    panics if true
    ensures true
{
    s.pad_at(from, width, sugar_fill_byte(fill), 2u8);
}
/// Compiler `format`/`format_into` shim: appends `v` left-aligned in `width` bytes padded with `fill`.
pub fn sugar_fmt_pad_str_l_in(s: &mut String, v: str, width: usize, fill: str)
    panics if true
    ensures true
{
    s.push_padded(v, width, sugar_fill_byte(fill), 0u8);
}
/// Compiler `format`/`format_into` shim: appends `v` right-aligned in `width` bytes padded with `fill`.
pub fn sugar_fmt_pad_str_r_in(s: &mut String, v: str, width: usize, fill: str)
    panics if true
    ensures true
{
    s.push_padded(v, width, sugar_fill_byte(fill), 1u8);
}
/// Compiler `format`/`format_into` shim: appends `v` centered in `width` bytes padded with `fill`.
pub fn sugar_fmt_pad_str_c_in(s: &mut String, v: str, width: usize, fill: str)
    panics if true
    ensures true
{
    s.push_padded(v, width, sugar_fill_byte(fill), 2u8);
}
/// Compiler `format`/`format_into` shim: appends `piece` left-aligned in `width` bytes padded with `fill`.
pub fn sugar_fmt_pad_l_in(s: &mut String, piece: String, width: usize, fill: str)
    panics if true
    ensures s.len() >= old(s.len())
{
    let from = s.len();
    s.push_string(&piece);
    s.pad_at(from, width, sugar_fill_byte(fill), 0u8);
}
/// Compiler `format`/`format_into` shim: appends `piece` right-aligned in `width` bytes padded with `fill`.
pub fn sugar_fmt_pad_r_in(s: &mut String, piece: String, width: usize, fill: str)
    panics if true
    ensures s.len() >= old(s.len())
{
    let from = s.len();
    s.push_string(&piece);
    s.pad_at(from, width, sugar_fill_byte(fill), 1u8);
}
/// Compiler `format`/`format_into` shim: appends `piece` centered in `width` bytes padded with `fill`.
pub fn sugar_fmt_pad_c_in(s: &mut String, piece: String, width: usize, fill: str)
    panics if true
    ensures s.len() >= old(s.len())
{
    let from = s.len();
    s.push_string(&piece);
    s.pad_at(from, width, sugar_fill_byte(fill), 2u8);
}
/// Compiler matchertext interpolation shim: appends `piece` into `s` after verifying balanced ASCII `()`, `[]`, `{}`.
pub fn sugar_mt_splice_in(s: &mut String, piece: String)
    panics if true
    ensures s.view() == old(s.view()).concat(old(piece.view()))
    ensures utf8_valid_from(old(s.view()), 0) && utf8_valid_from(old(piece.view()), 0) ==> utf8_valid_from(s.view(), 0)
{
    let v = piece.as_str();
    let mut st = Vector::<u8>::new();
    let mut ok = true;
    for i in 0..v.len() {
        let b = v[i];
        if b == b'(' || b == b'[' || b == b'{' {
            st.push(b);
        } else if b == b')' || b == b']' || b == b'}' {
            let need = if b == b')' {
                b'('
            } else if b == b']' {
                b'['
            } else {
                b'{'
            };
            if st.len() == 0 || st.pop().unwrap() != need {
                ok = false;
                break;
            }
        }
    }
    if !ok || st.len() != 0 {
        panic("matchertext interpolation: value is not matchertext (unmatched ASCII matcher)");
    }
    s.push_string(&piece);
}

const PW_CAP: usize = 256;

/// Stack-buffered formatted writer used by `print`/`println`/`eprint`/`eprintln`.
/// Accumulates up to `PW_CAP` bytes inline and flushes directly to stdout/stderr on overflow or
/// completion, avoiding heap allocation, SSO checks, and `String` drop paths.
pub struct SugarPrintBuf
    invariant self.len <= PW_CAP
{
    buf: Uninit<[u8; 256]>,
    len: usize,
    err: bool,
}

extend SugarPrintBuf {
    @always_inline
    const fn buf_ptr(self: &SugarPrintBuf) *const u8 {
        return ((&self.buf) as *const Uninit<[u8; 256]>) as *const u8;
    }

    @always_inline
    const fn buf_mut(self: &mut SugarPrintBuf) *mut u8 {
        return ((&mut self.buf) as *mut Uninit<[u8; 256]>) as *mut u8;
    }

    @noinline
    fn flush(self: &mut SugarPrintBuf)
        ensures self.len == 0
    {
        if self.len != 0 {
            if self.err {
                sugar_write_err(self.buf_ptr(), self.len);
            } else {
                sugar_write_out(self.buf_ptr(), self.len);
            }
            self.len = 0;
        }
    }

    @noinline
    fn push_bytes(self: &mut SugarPrintBuf, src: *const u8, n: usize)
        ensures true
    {
        if n == 0 {
            return;
        }
        let len = self.len;
        if len <= PW_CAP && n <= PW_CAP - len {
            unsafe memcpy(self.buf_mut() + len, src, n);
            self.len = len + n;
            return;
        }
        self.flush();
        if n >= PW_CAP {
            if self.err {
                sugar_write_err(src, n);
            } else {
                sugar_write_out(src, n);
            }
        } else {
            unsafe memcpy(self.buf_mut(), src, n);
            self.len = n;
        }
    }

    fn push_str(self: &mut SugarPrintBuf, s: str)
        ensures true
    {
        self.push_bytes(s.ptr(), s.len());
    }

    @noinline
    fn push_byte(self: &mut SugarPrintBuf, b: u8)
        ensures true
    {
        if self.len >= PW_CAP {
            self.flush();
        }
        let len = self.len;
        unsafe *(self.buf_mut() + len) = b;
        self.len = len + 1;
    }

    fn push_repeat(self: &mut SugarPrintBuf, b: u8, mut count: usize)
        ensures true
    {
        while count > 0 {
            if self.len >= PW_CAP {
                self.flush();
            }
            let len = self.len;
            let room = PW_CAP - len;
            let chunk = if count < room {
                count
            } else {
                room
            };
            let dst = unsafe (self.buf_mut() + len);
            unsafe memset(dst, b, chunk);
            self.len = len + chunk;
            count = count - chunk;
        }
    }

    @noinline
    fn push_u64(self: &mut SugarPrintBuf, value: u64)
        ensures true
    {
        dec_len_bounds(value);
        let n = dec_digits_u64(value);
        if self.len > PW_CAP - n {
            self.flush();
        }
        let len = self.len;
        unsafe dec_write_u64_end(self.buf_mut() + (len + n), value);
        self.len = len + n;
    }

    @noinline
    fn push_i64(self: &mut SugarPrintBuf, value: i64)
        ensures true
    {
        let neg = value < 0;
        let mag = if neg {
            (value as u64).wrapping_neg()
        } else {
            value as u64
        };
        dec_len_bounds(mag);
        let n = dec_digits_u64(mag);
        let total = n + neg as usize;
        if self.len > PW_CAP - total {
            self.flush();
        }
        let len = self.len;
        let p = unsafe (self.buf_mut() + len);
        if neg {
            unsafe p[0] = b'-';
        }
        unsafe dec_write_u64_end(p + total, mag);
        self.len = len + total;
    }

    @noinline
    fn push_hex(self: &mut SugarPrintBuf, value: u64, upper: bool)
        ensures true
    {
        let mut tmp: [u8; 16] = [0u8; 16];
        let mut i: usize = 15;
        let mut v = value;
        let base: u8 = if upper {
            55u8
        } else {
            87u8
        };
        for k in 0usize..16usize
            invariant i < 16
        {
            let idx = 15usize - k;
            i = idx;
            let d = (v & 15u64) as u8;
            tmp[idx] = if d < 10u8 {
                48u8 + d
            } else {
                base + d
            };
            v = v >> 4;
            if v == 0u64 {
                break;
            }
        }
        self.push_bytes(&tmp[i], 16 - i);
    }

    @noinline
    fn push_hex_i64(self: &mut SugarPrintBuf, value: i64, upper: bool)
        ensures true
    {
        if value < 0 {
            let mag = (value as u64).wrapping_neg();
            self.push_byte(45);
            self.push_hex(mag, upper);
        } else {
            self.push_hex(value as u64, upper);
        }
    }

    @noinline
    fn push_bin(self: &mut SugarPrintBuf, value: u64)
        ensures true
    {
        let mut tmp: [u8; 64] = [0u8; 64];
        let mut i: usize = 63;
        let mut v = value;
        for k in 0usize..64usize
            invariant i < 64
        {
            let idx = 63usize - k;
            i = idx;
            tmp[idx] = (48u64 + (v & 1u64)) as u8;
            v = v >> 1;
            if v == 0u64 {
                break;
            }
        }
        self.push_bytes(&tmp[i], 64 - i);
    }

    @noinline
    fn push_f64(self: &mut SugarPrintBuf, value: f64)
        panics if true
        ensures true
    {
        if value != value {
            self.push_str("nan");
            return;
        }
        if self.len > PW_CAP - 32 {
            self.flush();
        }
        let len = self.len;
        let room = PW_CAP - len;
        let n = unsafe snprintf((self.buf_mut() + len) as *mut char, room, "%g", value);
        if n <= 0 {
            self.len = len;
            return;
        }
        if n as usize >= room {
            self.len = len;
            self.flush();
            let n2 = unsafe snprintf(self.buf_mut() as *mut char, PW_CAP, "%g", value);
            if n2 > 0 && n2 as usize < PW_CAP {
                self.len = n2 as usize;
            } else if n2 > 0 {
                self.len = 0;
                let mut tmp = String::<Global>::new();
                tmp.push_f64(value);
                self.push_str(&tmp);
            } else {
                self.len = 0;
            }
            return;
        }
        self.len = len + n as usize;
    }

    @noinline
    fn push_f64_prec(self: &mut SugarPrintBuf, value: f64, prec: u32)
        panics if true
        ensures true
    {
        if value != value {
            self.push_str("nan");
            return;
        }
        if self.len > PW_CAP - 32 {
            self.flush();
        }
        let len = self.len;
        let room = PW_CAP - len;
        let n = unsafe snprintf((self.buf_mut() + len) as *mut char, room, "%.*f", prec as i32, value);
        if n <= 0 {
            self.len = len;
            return;
        }
        if n as usize >= room {
            self.len = len;
            if n as usize >= PW_CAP {
                let mut tmp = String::<Global>::new();
                tmp.push_f64_prec(value, prec);
                self.push_str(&tmp);
                return;
            }
            self.flush();
            let n2 = unsafe snprintf(self.buf_mut() as *mut char, PW_CAP, "%.*f", prec as i32, value);
            if n2 > 0 && n2 as usize < PW_CAP {
                self.len = n2 as usize;
            } else {
                self.len = 0;
            }
            return;
        }
        self.len = len + n as usize;
    }

    @noinline
    fn push_pad(self: &mut SugarPrintBuf, piece: str, width: usize, fill: u8, align: u8)
        ensures true
    {
        let n = piece.len();
        if width <= n {
            self.push_str(piece);
            return;
        }
        let pad = width - n;
        let (lead, sign) = pad_layout(n, pad, fill, align, n > 0 && piece.byte_at(0) == 45);
        if sign > 0 {
            self.push_bytes(piece.ptr(), sign);
        }
        if lead > 0 {
            self.push_repeat(fill, lead);
        }
        if n > sign {
            self.push_bytes(unsafe (piece.ptr() + sign), n - sign);
        }
        if pad > lead {
            self.push_repeat(fill, pad - lead);
        }
    }

    @noinline
    fn pad_mark(self: &mut SugarPrintBuf) usize
        ensures true
    {
        if self.len > PW_CAP - 64 {
            self.flush();
        }
        return self.len;
    }

    @noinline
    fn pad_at(self: &mut SugarPrintBuf, from: usize, width: usize, fill: u8, align: u8)
        ensures true
    {
        if from > self.len {
            return;
        }
        let n = self.len - from;
        if width <= n {
            return;
        }
        let pad = width - n;
        let (lead, sign) = pad_layout(n, pad, fill, align, n > 0 && unsafe *(self.buf_ptr() + from) == 45);
        if from <= PW_CAP && width <= PW_CAP - from {
            let p = self.buf_mut();
            if n > sign {
                unsafe memmove(p + from + sign + lead, p + from + sign, n - sign);
            }
            if lead > 0 {
                unsafe memset(p + from + sign, fill, lead);
            }
            if pad > lead {
                unsafe memset(p + from + lead + n, fill, pad - lead);
            }
            self.len = from + width;
            return;
        }
        let mut tmp: Uninit<[u8; 256]> = Uninit::<[u8; 256]> { none: 0 };
        let tp = ((&mut tmp) as *mut Uninit<[u8; 256]>) as *mut u8;
        if n > 0 {
            unsafe memcpy(tp, self.buf_ptr() + from, n);
        }
        self.len = from;
        let piece = unsafe str::from_raw(tp, n);
        self.push_pad(piece, width, fill, align);
    }

    @noinline
    fn push_f64_prec_pad(self: &mut SugarPrintBuf, value: f64, prec: u32, width: usize, fill: u8, align: u8)
        panics if true
        ensures true
    {
        if value != value {
            self.push_pad("nan", width, fill, align);
            return;
        }
        if self.len > PW_CAP - 32 {
            self.flush();
        }
        let from = self.len;
        let room = PW_CAP - from;
        let n = unsafe snprintf((self.buf_mut() + from) as *mut char, room, "%.*f", prec as i32, value);
        if n <= 0 {
            self.len = from;
            self.pad_at(from, width, fill, align);
            return;
        }
        if n as usize >= room {
            self.len = from;
            if n as usize >= PW_CAP {
                let mut tmp = String::<Global>::new();
                tmp.push_f64_prec(value, prec);
                self.push_pad(&tmp, width, fill, align);
                return;
            }
            self.flush();
            let n2 = unsafe snprintf(self.buf_mut() as *mut char, PW_CAP, "%.*f", prec as i32, value);
            if n2 > 0 && n2 as usize < PW_CAP {
                self.len = n2 as usize;
                self.pad_at(0, width, fill, align);
            } else {
                self.len = 0;
            }
            return;
        }
        self.len = from + n as usize;
        self.pad_at(from, width, fill, align);
    }
}

/// Compiler desugaring shim: starts a stack-buffered stdout writer for `print`/`println`.
pub const fn sugar_pw_new_out() SugarPrintBuf
    ensures true
{
    return SugarPrintBuf { buf: Uninit::<[u8; 256]> { none: 0 }, len: 0, err: false };
}
/// Compiler desugaring shim: starts a stack-buffered stderr writer for `eprint`/`eprintln`.
pub const fn sugar_pw_new_err() SugarPrintBuf
    ensures true
{
    return SugarPrintBuf { buf: Uninit::<[u8; 256]> { none: 0 }, len: 0, err: true };
}
/// Compiler desugaring shim: writes `n` bytes from `src` directly to stdout.
@noinline
pub fn sugar_write_out(src: *const u8, n: usize)
    ensures true
{
    if n != 0 {
        unsafe fwrite(src, 1, n, std_out());
    }
}
/// Compiler desugaring shim: writes `n` bytes from `src` directly to stderr.
@noinline
pub fn sugar_write_err(src: *const u8, n: usize)
    ensures true
{
    if n != 0 {
        unsafe fwrite(src, 1, n, std_err());
    }
}
/// Compiler desugaring shim: writes `n` bytes from `src` plus a trailing newline to stdout.
@noinline
pub fn sugar_write_out_ln(src: *const u8, n: usize)
    ensures true
{
    if n < PW_CAP {
        let mut buf = Uninit::<[u8; 256]> { none: 0 };
        let dst = ((&mut buf) as *mut Uninit<[u8; 256]>) as *mut u8;
        if n != 0 {
            unsafe memcpy(dst, src, n);
        }
        unsafe *(dst + n) = 10u8;
        unsafe fwrite(dst, 1, n + 1, std_out());
    } else {
        unsafe fwrite(src, 1, n, std_out());
        unsafe fputc(10, std_out());
    }
}
/// Compiler desugaring shim: writes `n` bytes from `src` plus a trailing newline to stderr.
@noinline
pub fn sugar_write_err_ln(src: *const u8, n: usize)
    ensures true
{
    if n < PW_CAP {
        let mut buf = Uninit::<[u8; 256]> { none: 0 };
        let dst = ((&mut buf) as *mut Uninit<[u8; 256]>) as *mut u8;
        if n != 0 {
            unsafe memcpy(dst, src, n);
        }
        unsafe *(dst + n) = 10u8;
        unsafe fwrite(dst, 1, n + 1, std_err());
    } else {
        unsafe fwrite(src, 1, n, std_err());
        unsafe fputc(10, std_err());
    }
}
/// Compiler desugaring shim: flushes a stack-buffered writer without a trailing newline.
@noinline
pub fn sugar_pw_finish(w: &mut SugarPrintBuf)
    ensures true
{
    w.flush();
}
/// Compiler desugaring shim: appends `\n` and flushes a stack-buffered writer in one `fwrite`.
@noinline
pub fn sugar_pw_finish_ln(w: &mut SugarPrintBuf)
    ensures true
{
    if w.len < PW_CAP {
        w.push_byte(10u8);
        sugar_pw_finish(w);
    } else {
        if w.err {
            sugar_write_err_ln(w.buf_ptr(), w.len);
        } else {
            sugar_write_out_ln(w.buf_ptr(), w.len);
        }
        w.len = 0;
    }
}
/// Compiler print shim: writes `str` `v` into `w`.
pub fn sugar_pw_str(w: &mut SugarPrintBuf, v: str)
    ensures true
{
    w.push_str(v);
}
/// Compiler print shim: writes `&String` `v` into `w`.
pub fn sugar_pw_string(w: &mut SugarPrintBuf, v: &String)
    ensures true
{
    w.push_str(v.as_str());
}
/// Compiler print shim: writes owned `String` `v` into `w` and consumes it.
pub fn sugar_pw_owned(w: &mut SugarPrintBuf, v: String)
    ensures true
{
    w.push_str(&v);
}
/// Compiler print shim: writes signed decimal `v` into `w`.
pub fn sugar_pw_i64(w: &mut SugarPrintBuf, v: i64)
    ensures true
{
    w.push_i64(v);
}
/// Compiler print shim: writes unsigned decimal `v` into `w`.
pub fn sugar_pw_u64(w: &mut SugarPrintBuf, v: u64)
    ensures true
{
    w.push_u64(v);
}
/// Compiler print shim: writes `isize` `v` in decimal into `w`.
pub fn sugar_pw_isize(w: &mut SugarPrintBuf, v: isize)
    ensures true
{
    w.push_i64(v as i64);
}
/// Compiler print shim: writes `usize` `v` in decimal into `w`.
pub fn sugar_pw_usize(w: &mut SugarPrintBuf, v: usize)
    ensures true
{
    w.push_u64(v as u64);
}
/// Compiler print shim: writes `f64` `v` with default precision into `w`.
pub fn sugar_pw_f64(w: &mut SugarPrintBuf, v: f64)
    panics if true
    ensures true
{
    w.push_f64(v);
}
/// Compiler print shim: writes `f64` `v` with `prec` fractional digits into `w`.
pub fn sugar_pw_f64_prec(w: &mut SugarPrintBuf, v: f64, prec: u32)
    panics if true
    ensures true
{
    w.push_f64_prec(v, prec);
}
/// Compiler print shim: writes `"true"` or `"false"` into `w`.
pub fn sugar_pw_bool(w: &mut SugarPrintBuf, v: bool)
    ensures true
{
    if v {
        w.push_str("true");
    } else {
        w.push_str("false");
    }
}
/// Compiler print shim: writes `char` `v` as one byte into `w`.
pub fn sugar_pw_char(w: &mut SugarPrintBuf, v: char)
    ensures true
{
    w.push_byte(v as u8);
}
/// Compiler print shim: writes `i64` `v` in lowercase hexadecimal into `w`.
pub fn sugar_pw_hex_i(w: &mut SugarPrintBuf, v: i64)
    ensures true
{
    w.push_hex_i64(v, false);
}
/// Compiler print shim: writes `i64` `v` in uppercase hexadecimal into `w`.
pub fn sugar_pw_hex_i_up(w: &mut SugarPrintBuf, v: i64)
    ensures true
{
    w.push_hex_i64(v, true);
}
/// Compiler print shim: writes `u64` `v` in lowercase hexadecimal into `w`.
pub fn sugar_pw_hex_u(w: &mut SugarPrintBuf, v: u64)
    ensures true
{
    w.push_hex(v, false);
}
/// Compiler print shim: writes `u64` `v` in uppercase hexadecimal into `w`.
pub fn sugar_pw_hex_u_up(w: &mut SugarPrintBuf, v: u64)
    ensures true
{
    w.push_hex(v, true);
}
/// Compiler print shim: writes `char` `v` in lowercase hexadecimal into `w`.
pub fn sugar_pw_hex_c(w: &mut SugarPrintBuf, v: char)
    ensures true
{
    w.push_hex(v as u64, false);
}
/// Compiler print shim: writes `char` `v` in uppercase hexadecimal into `w`.
pub fn sugar_pw_hex_c_up(w: &mut SugarPrintBuf, v: char)
    ensures true
{
    w.push_hex(v as u64, true);
}
/// Compiler print shim: writes `isize` `v` in lowercase hexadecimal into `w`.
pub fn sugar_pw_hex_is(w: &mut SugarPrintBuf, v: isize)
    ensures true
{
    w.push_hex_i64(v as i64, false);
}
/// Compiler print shim: writes `isize` `v` in uppercase hexadecimal into `w`.
pub fn sugar_pw_hex_is_up(w: &mut SugarPrintBuf, v: isize)
    ensures true
{
    w.push_hex_i64(v as i64, true);
}
/// Compiler print shim: writes `usize` `v` in lowercase hexadecimal into `w`.
pub fn sugar_pw_hex_us(w: &mut SugarPrintBuf, v: usize)
    ensures true
{
    w.push_hex(v as u64, false);
}
/// Compiler print shim: writes `usize` `v` in uppercase hexadecimal into `w`.
pub fn sugar_pw_hex_us_up(w: &mut SugarPrintBuf, v: usize)
    ensures true
{
    w.push_hex(v as u64, true);
}
/// Compiler print shim: writes low 8 bits of `v` in binary into `w`.
pub fn sugar_pw_bin8(w: &mut SugarPrintBuf, v: i64)
    ensures true
{
    w.push_bin((v & 0xFF) as u64);
}
/// Compiler print shim: writes low 16 bits of `v` in binary into `w`.
pub fn sugar_pw_bin16(w: &mut SugarPrintBuf, v: i64)
    ensures true
{
    w.push_bin((v & 0xFFFF) as u64);
}
/// Compiler print shim: writes low 32 bits of `v` in binary into `w`.
pub fn sugar_pw_bin32(w: &mut SugarPrintBuf, v: i64)
    ensures true
{
    w.push_bin((v & 0xFFFFFFFF) as u64);
}
/// Compiler print shim: writes signed 64-bit `v` in binary into `w`.
pub fn sugar_pw_bin64i(w: &mut SugarPrintBuf, v: i64)
    ensures true
{
    w.push_bin(v as u64);
}
/// Compiler print shim: writes unsigned 64-bit `v` in binary into `w`.
pub fn sugar_pw_bin64u(w: &mut SugarPrintBuf, v: u64)
    ensures true
{
    w.push_bin(v);
}
/// Compiler print shim: writes `char` `v` in binary into `w`.
pub fn sugar_pw_bin_c(w: &mut SugarPrintBuf, v: char)
    ensures true
{
    w.push_bin(v as u64);
}
/// Compiler print shim: writes `isize` `v` in binary into `w`.
pub fn sugar_pw_bin_is(w: &mut SugarPrintBuf, v: isize)
    ensures true
{
    w.push_bin((v as i64) as u64);
}
/// Compiler print shim: writes `usize` `v` in binary into `w`.
pub fn sugar_pw_bin_us(w: &mut SugarPrintBuf, v: usize)
    ensures true
{
    w.push_bin(v as u64);
}
/// Compiler print shim: writes a borrowed `Format` value into `w`.
pub fn sugar_pw_val<T: Format>(w: &mut SugarPrintBuf, v: &T)
    panics if true
    ensures true
{
    let mut r = String::<Global>::new();
    v.fmt_into(&mut r);
    w.push_str(&r);
}
/// Compiler print shim: writes an owned `Format` value into `w` and consumes it.
pub fn sugar_pw_val_owned<T: Format>(w: &mut SugarPrintBuf, v: T)
    panics if true
    ensures true
{
    let mut r = String::<Global>::new();
    v.fmt_into(&mut r);
    w.push_str(&r);
}
/// Compiler print shim: writes `piece` left-aligned in `width` bytes padded with `fill` into `w`.
pub fn sugar_pw_pad_l(w: &mut SugarPrintBuf, piece: String, width: usize, fill: str)
    ensures true
{
    w.push_pad(&piece, width, sugar_fill_byte(fill), 0u8);
}
/// Compiler print shim: writes `piece` right-aligned in `width` bytes padded with `fill` into `w`.
pub fn sugar_pw_pad_r(w: &mut SugarPrintBuf, piece: String, width: usize, fill: str)
    ensures true
{
    w.push_pad(&piece, width, sugar_fill_byte(fill), 1u8);
}
/// Compiler print shim: writes `piece` centered in `width` bytes padded with `fill` into `w`.
pub fn sugar_pw_pad_c(w: &mut SugarPrintBuf, piece: String, width: usize, fill: str)
    ensures true
{
    w.push_pad(&piece, width, sugar_fill_byte(fill), 2u8);
}
/// Compiler print shim: ensures inline room for a bounded formatted field and returns its start offset.
pub fn sugar_pw_pad_mark(w: &mut SugarPrintBuf) usize
    ensures true
{
    return w.pad_mark();
}
/// Compiler print shim: pads the suffix of `w` starting at `from` left-aligned to `width`.
pub fn sugar_pw_pad_l_at(w: &mut SugarPrintBuf, from: usize, width: usize, fill: str)
    ensures true
{
    w.pad_at(from, width, sugar_fill_byte(fill), 0u8);
}
/// Compiler print shim: pads the suffix of `w` starting at `from` right-aligned to `width`.
pub fn sugar_pw_pad_r_at(w: &mut SugarPrintBuf, from: usize, width: usize, fill: str)
    ensures true
{
    w.pad_at(from, width, sugar_fill_byte(fill), 1u8);
}
/// Compiler print shim: pads the suffix of `w` starting at `from` centered to `width`.
pub fn sugar_pw_pad_c_at(w: &mut SugarPrintBuf, from: usize, width: usize, fill: str)
    ensures true
{
    w.pad_at(from, width, sugar_fill_byte(fill), 2u8);
}
/// Compiler print shim: writes `v` left-aligned in `width` bytes padded with `fill` into `w`.
pub fn sugar_pw_pad_str_l(w: &mut SugarPrintBuf, v: str, width: usize, fill: str)
    ensures true
{
    w.push_pad(v, width, sugar_fill_byte(fill), 0u8);
}
/// Compiler print shim: writes `v` right-aligned in `width` bytes padded with `fill` into `w`.
pub fn sugar_pw_pad_str_r(w: &mut SugarPrintBuf, v: str, width: usize, fill: str)
    ensures true
{
    w.push_pad(v, width, sugar_fill_byte(fill), 1u8);
}
/// Compiler print shim: writes `v` centered in `width` bytes padded with `fill` into `w`.
pub fn sugar_pw_pad_str_c(w: &mut SugarPrintBuf, v: str, width: usize, fill: str)
    ensures true
{
    w.push_pad(v, width, sugar_fill_byte(fill), 2u8);
}
/// Compiler print shim: writes borrowed `String` `v` left-aligned in `width` bytes into `w`.
pub fn sugar_pw_pad_string_l(w: &mut SugarPrintBuf, v: &String, width: usize, fill: str)
    ensures true
{
    w.push_pad(v.as_str(), width, sugar_fill_byte(fill), 0u8);
}
/// Compiler print shim: writes borrowed `String` `v` right-aligned in `width` bytes into `w`.
pub fn sugar_pw_pad_string_r(w: &mut SugarPrintBuf, v: &String, width: usize, fill: str)
    ensures true
{
    w.push_pad(v.as_str(), width, sugar_fill_byte(fill), 1u8);
}
/// Compiler print shim: writes borrowed `String` `v` centered in `width` bytes into `w`.
pub fn sugar_pw_pad_string_c(w: &mut SugarPrintBuf, v: &String, width: usize, fill: str)
    ensures true
{
    w.push_pad(v.as_str(), width, sugar_fill_byte(fill), 2u8);
}
/// Compiler print shim: writes owned `String` `v` left-aligned in `width` bytes into `w`.
pub fn sugar_pw_pad_owned_l(w: &mut SugarPrintBuf, v: String, width: usize, fill: str)
    ensures true
{
    w.push_pad(&v, width, sugar_fill_byte(fill), 0u8);
}
/// Compiler print shim: writes owned `String` `v` right-aligned in `width` bytes into `w`.
pub fn sugar_pw_pad_owned_r(w: &mut SugarPrintBuf, v: String, width: usize, fill: str)
    ensures true
{
    w.push_pad(&v, width, sugar_fill_byte(fill), 1u8);
}
/// Compiler print shim: writes owned `String` `v` centered in `width` bytes into `w`.
pub fn sugar_pw_pad_owned_c(w: &mut SugarPrintBuf, v: String, width: usize, fill: str)
    ensures true
{
    w.push_pad(&v, width, sugar_fill_byte(fill), 2u8);
}
/// Compiler print shim: writes `f64` `v` with precision `prec` left-aligned in `width` bytes into `w`.
pub fn sugar_pw_pad_f64_prec_l(w: &mut SugarPrintBuf, v: f64, prec: u32, width: usize, fill: str)
    panics if true
    ensures true
{
    w.push_f64_prec_pad(v, prec, width, sugar_fill_byte(fill), 0u8);
}
/// Compiler print shim: writes `f64` `v` with precision `prec` right-aligned in `width` bytes into `w`.
pub fn sugar_pw_pad_f64_prec_r(w: &mut SugarPrintBuf, v: f64, prec: u32, width: usize, fill: str)
    panics if true
    ensures true
{
    w.push_f64_prec_pad(v, prec, width, sugar_fill_byte(fill), 1u8);
}
/// Compiler print shim: writes `f64` `v` with precision `prec` centered in `width` bytes into `w`.
pub fn sugar_pw_pad_f64_prec_c(w: &mut SugarPrintBuf, v: f64, prec: u32, width: usize, fill: str)
    panics if true
    ensures true
{
    w.push_f64_prec_pad(v, prec, width, sugar_fill_byte(fill), 2u8);
}
/// Compiler print shim: writes borrowed `Format` value left-aligned in `width` bytes into `w`.
pub fn sugar_pw_pad_val_l<T: Format>(w: &mut SugarPrintBuf, v: &T, width: usize, fill: str)
    panics if true
    ensures true
{
    let mut r = String::<Global>::new();
    v.fmt_into(&mut r);
    w.push_pad(&r, width, sugar_fill_byte(fill), 0u8);
}
/// Compiler print shim: writes borrowed `Format` value right-aligned in `width` bytes into `w`.
pub fn sugar_pw_pad_val_r<T: Format>(w: &mut SugarPrintBuf, v: &T, width: usize, fill: str)
    panics if true
    ensures true
{
    let mut r = String::<Global>::new();
    v.fmt_into(&mut r);
    w.push_pad(&r, width, sugar_fill_byte(fill), 1u8);
}
/// Compiler print shim: writes borrowed `Format` value centered in `width` bytes into `w`.
pub fn sugar_pw_pad_val_c<T: Format>(w: &mut SugarPrintBuf, v: &T, width: usize, fill: str)
    panics if true
    ensures true
{
    let mut r = String::<Global>::new();
    v.fmt_into(&mut r);
    w.push_pad(&r, width, sugar_fill_byte(fill), 2u8);
}
/// Compiler print shim: writes owned `Format` value left-aligned in `width` bytes into `w`.
pub fn sugar_pw_pad_val_owned_l<T: Format>(w: &mut SugarPrintBuf, v: T, width: usize, fill: str)
    panics if true
    ensures true
{
    let mut r = String::<Global>::new();
    v.fmt_into(&mut r);
    w.push_pad(&r, width, sugar_fill_byte(fill), 0u8);
}
/// Compiler print shim: writes owned `Format` value right-aligned in `width` bytes into `w`.
pub fn sugar_pw_pad_val_owned_r<T: Format>(w: &mut SugarPrintBuf, v: T, width: usize, fill: str)
    panics if true
    ensures true
{
    let mut r = String::<Global>::new();
    v.fmt_into(&mut r);
    w.push_pad(&r, width, sugar_fill_byte(fill), 1u8);
}
/// Compiler print shim: writes owned `Format` value centered in `width` bytes into `w`.
pub fn sugar_pw_pad_val_owned_c<T: Format>(w: &mut SugarPrintBuf, v: T, width: usize, fill: str)
    panics if true
    ensures true
{
    let mut r = String::<Global>::new();
    v.fmt_into(&mut r);
    w.push_pad(&r, width, sugar_fill_byte(fill), 2u8);
}

extend<A: Allocator> String<A> as AsStr {
    @trusted
    pub const fn as_str(self: &String<A>) str
        ensures |r| r.view() == self.view()
    {
        return unsafe str::from_raw(self.as_ptr(), self.len());
    }
}
