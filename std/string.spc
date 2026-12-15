// The string module: the owning, growable UTF-8 `String`. Auto-imported as the prelude, so `String` is
// in scope unqualified everywhere. The borrowed `str` view it builds on (the type of a string literal)
// lives in the sibling `str` prelude module.
//
// Representation: the SMALL STRING OPTIMIZATION. `String` is a struct of a `repr` (an untagged union of two
// same-sized layouts, 24 bytes on a 64-bit target and 12 on a 32-bit one) plus the allocator it was built
// through:
//   - Large { ptr, len, cap }: a heap buffer the value owns.
//   - Small { data: [u8; SSO_CAP], len: u8 }; that many UTF-8 bytes stored INLINE, no allocation.
// The union's last byte is `Small.len` and (little-endian) the most-significant byte of `Large.cap`. The
// high bit of that byte is the discriminant: set => large (so `cap` keeps its real value in the remaining
// bits), clear => small (a small length 0..=SSO_CAP always has its high bit clear). So a freshly built short
// string lives entirely inline and the first push that crosses SSO_CAP bytes transitions it to the heap.
//
// The allocator `A` is a VALUE stored OUTSIDE the SSO union (`alloc: A`), so the same allocator instance
// that made an allocation also releases it, which a stateful arena/pool handle requires (`alloc`/`dealloc`
// never reconstruct a fresh `A`). A zero-sized allocator (`Global`) costs no space, so a `String<Global>` is
// still exactly the union; a non-zero handle makes `String<A>` larger: the price of a stateful allocator.
// `new()`/`from_str()`/... use a default-constructed allocator; build a stateful one with `new_in`/
// `with_capacity_in`/`from_str_in` (the convenience constructors require `A: Default`).
//
// Bytes are UTF-8, length is tracked explicitly (no NUL terminator, embedded zeros are fine), appends are
// amortised O(1), and bulk work goes through libc memcpy/memmove/memcmp. Every method reads the bytes
// of the active representation (the heap block, or the inline array, which a pointer to it reaches
// alone) and the length through `len()`; callers see no small/large split.
//
// Caveat: for a SMALL string `as_ptr()` points INTO the String value itself, so it is invalidated when the
// String is moved/copied as well as when a mutation grows it onto the heap.
//
// Encapsulation: `String` is `pub` but its `repr`/`alloc` members are private; the Repr/Large/Small helper
// types are module-private (their fields are `pub` only so `String`'s own methods can reach them).
//
// Borrowed raw access is available through `as_ptr` / `as_str`; higher-level borrowed iterators remain
// out of scope until the prelude can express them without header cycles.

import std::spec::seq as *;

extern "C" {
    fn memcpy(dst: *mut void, src: *const void, n: usize) *mut void;
    fn memmove(dst: *mut void, src: *const void, n: usize) *mut void;
    fn memset(dst: *mut void, c: i32, n: usize) *mut void;
    fn memcmp(a: *const void, b: *const void, n: usize) i32;
    fn strlen(s: *const char) usize;
    fn putchar(c: i32) i32;
    fn snprintf(buf: *mut char, n: usize, fmt: *const char, ...) i32;
    type FILE;
    fn fputc(c: i32, f: *mut FILE) i32;
    fn fwrite(p: *const void, size: usize, n: usize, f: *mut FILE) usize;
}

// The standard output streams: `stdout` and `stderr` are macros over a per-target C object. wasm's C
// library defines no such object: its streams come from `sc_stdio_stream` (`std::rt::libc`).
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

// Heap representation. `cap`'s top bit is the "is large" discriminant; its real value is the rest.
struct StringLarge {
    @owned
    pub ptr: *mut u8,
    pub len: usize,
    pub cap: usize,
}

// Both numbers are DERIVED from the pointer width rather than written out. On a 32-bit target (wasm32)
// `StringLarge` is 12 bytes, so a fixed 23-byte inline buffer would put the discriminant byte past `cap`
// altogether: every heap string then read back as inline and printed its own header.
const SSO_CAP: usize = sizeof(StringLarge) - 1;
const LARGE_BIT: usize = 1 << sizeof(usize) * 8 - 1;

// Inline representation: up to SSO_CAP UTF-8 bytes plus a 0..=SSO_CAP length whose high bit (the
// discriminant) is always clear.
struct StringSmall {
    // Spelled out rather than `[u8; SSO_CAP]`: an array length that NAMES a const cannot be folded while
    // lowering this type for a module typechecked before this one, which is what materializing a
    // `const S: String` in another module does. A `sizeof` needs only the layout, so it folds there.
    pub data: [u8; sizeof(StringLarge) - 1],
    pub len: u8,
}

// The SSO union: the heap and inline layouts overlap in the same 24 bytes (the allocator lives beside it in
// `String`, never inside this union).
union StringRepr {
    pub large: StringLarge,
    pub small: StringSmall,
}

/// A growable, heap-owning byte string with a small inline buffer; not NUL-terminated (see `cstr`). A
/// is the allocator of the large representation.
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
    alloc: A, // the allocator the heap buffer (if any) was obtained through (private; zero-sized for Global)
}

// A String owns its bytes, so it is safe to send to / share with another thread when its allocator is
// (the raw buffer pointer would otherwise make it structurally neither).
unsafe extend<A: Allocator> String<A> as Zeroable {}
unsafe extend<A: Allocator + Send> String<A> as Send {}

unsafe extend<A: Allocator + Sync> String<A> as Sync {}

// Two-digit decimal lookup table ("00".."99") and powers of 10 for O(1) digit-count computation.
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

// `floor(log2(value | 1)) * 1233 >> 12` underestimates `floor(log10(value))` by at most 1 (t in 0..=18).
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

// Write the base-10 digits of `value` ending at `end` (caller reserved `dec_digits_u64(value)` bytes).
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

// The bytes of an inline buffer in order.
spec fn inline_view(data: []u8) Seq<u8> {
    return data.view();
}

// Digit count of `v` in base 16 (1..=16).
spec fn hex_len(v: u64) int
    decreases v
{
    return if v < 16 {
        1
    } else {
        1 + hex_len(v / 16)
    };
}

// Digit count of `v` in base 2 (1..=64).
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

// Digit count of `v` in base 10 (1..=20).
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

lemma utf8_valid_join_split(s: Seq<u8>, k: int)
    requires 0 <= k && k <= s.len() && utf8_valid_from(s.take(k), 0) && utf8_valid_from(s, k)
    ensures utf8_valid_from(s, 0)
{
    let tail = s.skip(k);
    assert tail.skip(0) == s.skip(k) by {};
    utf8_valid_shift(s, tail, k, 0);
    utf8_valid_concat(s.take(k), tail);
    assert s.take(k).concat(tail) == s by {};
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
    /// Its bytes in order: `s.len()` is its length, `s[i]` its byte `i`.
    pub spec fn view(self: &String<A>) Seq<u8> {
        return self.storage().take(self.length());
    }

    // The bytes of the active representation: the heap block, or the inline buffer.
    spec fn storage(self: &String<A>) Seq<u8> {
        return if self.repr.small.len >= 0x80 {
            block(self.repr.large.ptr)
        } else {
            inline_view(self.repr.small.data)
        };
    }

    // The length of the active representation.
    spec fn length(self: &String<A>) int {
        return if self.repr.small.len >= 0x80 {
            self.repr.large.len as int
        } else {
            self.repr.small.len as int
        };
    }

    // --- representation helpers (private) ------------------------------------------------------.

    // The high bit of the union's last byte: set for the heap layout, clear for the inline one.
    const fn is_large(self: &String<A>) bool
        ensures |r| r == self.repr.small.len >= 0x80
    {
        return self.repr.small.len >= 0x80;
    }

    // Set the byte length in whichever representation is active (caller keeps a small length <= SSO_CAP).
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

    // Ensure the heap buffer holds at least `new_cap` bytes, transitioning inline -> heap if needed
    // (copying the inline bytes out first). `new_cap` must exceed the inline budget. Allocates through the
    // STORED allocator (a String buffer is a byte array, so the alignment is always 1).
    fn grow_to(self: &mut String<A>, new_cap: usize)
        requires new_cap < LARGE_BIT && new_cap > self.capacity()
        ensures self.is_large() && self.capacity() == new_cap && self.len() == old(self.len()) && self.view() == old(self.view())
    {
        if self.is_large() {
            let cap = self.repr.large.cap - LARGE_BIT;
            let p = (unsafe self.alloc.realloc(self.repr.large.ptr, cap, new_cap, 1)) as *mut u8;
            self.repr.large.ptr = p;
            self.repr.large.cap = new_cap + LARGE_BIT;
            // The capacity's top bit is the inline length's high bit.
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

    // --- construction --------------------------------------------------------------------------.

    /// An empty string backed by an explicit allocator value (a stateful arena/pool handle, or a zero-sized
    /// tag): inline, owns no heap yet. `small.len = 0` also clears the discriminant bit.
    pub const fn new_in(alloc: A) String<A>
        ensures |r| r.view() == Seq::<u8>::empty()
    {
        return String::<A> { repr: StringRepr { small: StringSmall { len: 0 } }, alloc: alloc };
    }

    /// Pre-size for `cap` bytes through an explicit allocator. Up to SSO_CAP stay inline (no allocation).
    pub fn with_capacity_in(mut alloc: A, cap: usize) String<A>
        panics if cap > SSO_CAP && cap >= LARGE_BIT
        ensures |r| r.len() == 0 && r.capacity() >= cap && r.view() == Seq::<u8>::empty()
    {
        if cap <= SSO_CAP {
            return String::<A> { repr: StringRepr { small: StringSmall { len: 0 } }, alloc: alloc };
        }
        if cap >= LARGE_BIT {
            // The capacity's top bit is the discriminant.
            panic("String: capacity overflow");
        }
        let p = (unsafe alloc.alloc(cap, 1)) as *mut u8;
        let r = String::<A> {
            repr: StringRepr { large: StringLarge { ptr: p, len: 0, cap: cap + LARGE_BIT } },
            alloc: alloc,
        };
        // The capacity's top bit is the inline length's high bit.
        assert r.repr.small.len >= 0x80 by {};
        return r;
    }

    /// A new string through an explicit allocator, holding a copy of `text`'s bytes.
    pub fn from_str_in(alloc: A, text: str) String<A>
        panics if text.len() > SSO_CAP && text.len() >= LARGE_BIT
        ensures |r| r.view() == text.view()
    {
        let mut s = String::<A>::with_capacity_in(alloc, text.len());
        s.push_str(text);
        return s;
    }

    // --- capacity & length ---------------------------------------------------------------------.

    /// Total bytes available before the next growth: the real heap capacity, or the inline budget.
    pub const fn capacity(self: &String<A>) usize
        ensures |r| self.repr.small.len >= 0x80 && r == self.repr.large.cap - LARGE_BIT || self.repr.small.len < 0x80 && r == SSO_CAP
    {
        if self.is_large() {
            // Drop the discriminant bit.
            return self.repr.large.cap - LARGE_BIT;
        }
        return SSO_CAP;
    }

    /// True when the length is 0.
    pub const fn is_empty(self: &String<A>) bool
        ensures |r| r == (self.view().len() == 0)
    {
        return self.len() == 0;
    }

    /// Guarantee room for `additional` more bytes, growing by doubling (amortised O(1) append). Stays
    /// inline while the total fits in the inline budget.
    pub fn reserve(self: &mut String<A>, additional: usize)
        panics if additional as int > self.capacity() as int - self.len() as int && additional as int + self.len() as int >= LARGE_BIT as int
        ensures self.len() == old(self.len()) && self.len() as int + additional as int <= self.capacity() as int
        ensures self.view() == old(self.view())
    {
        // `capacity - len` cannot wrap, where `len + additional` could.
        if additional <= self.capacity() - self.len() {
            return;
        }
        self.grow_for(additional);
    }

    // The growth path of `reserve`, out of line so the check above stays small enough to inline into
    // every append.
    @noinline
    fn grow_for(self: &mut String<A>, additional: usize)
        requires additional as int > self.capacity() as int - self.len() as int
        panics if additional as int + self.len() as int >= LARGE_BIT as int
        ensures self.len() == old(self.len()) && self.len() as int + additional as int <= self.capacity() as int
        ensures self.view() == old(self.view())
    {
        let needed = self.checked_needed(additional);
        // A capacity stays below LARGE_BIT, so doubling it cannot wrap.
        let mut new_cap = self.capacity() * 2;
        if new_cap >= LARGE_BIT {
            new_cap = LARGE_BIT - 1;
        }
        if new_cap < needed {
            new_cap = needed;
        }
        self.grow_to(new_cap);
    }

    /// Like `reserve`, but allocate exactly enough (no doubling slack).
    pub fn reserve_exact(self: &mut String<A>, additional: usize)
        panics if additional as int > self.capacity() as int - self.len() as int && additional as int + self.len() as int >= LARGE_BIT as int
        ensures self.len() == old(self.len()) && self.len() as int + additional as int <= self.capacity() as int
        ensures self.view() == old(self.view())
    {
        if additional > self.capacity() - self.len() {
            self.grow_to(self.checked_needed(additional));
        }
    }

    // `len + additional`, which must stay below LARGE_BIT: the capacity's top bit is the discriminant.
    // Panics otherwise.
    const fn checked_needed(self: &String<A>, additional: usize) usize
        panics if additional as int + self.len() as int >= LARGE_BIT as int
        ensures |r| r < LARGE_BIT && r as int == self.len() as int + additional as int
    {
        if additional >= LARGE_BIT - self.len() {
            panic("String: capacity overflow");
        }
        return self.len() + additional;
    }

    /// Read-ahead sentinel padding: guarantee at least `n` zero bytes immediately after the logical end,
    /// WITHOUT changing len. Code that establishes this may then over-read up to `n` bytes past the end
    /// safely: e.g. a lexer whose scan loops rely on the trailing NUL to terminate (no per-byte bounds
    /// check) or that reads 8-byte words. Pre-size with with_capacity(len+n) and this never reallocates.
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

    // --- raw tail writes: for an external writer (a C vsnprintf/memcpy) that fills the spare region ------.

    /// Reserve room for `additional` more bytes and return a writable pointer at the current end (into the
    /// spare capacity, `capacity() - len()` bytes of it). Write up to that many bytes there, then commit them
    /// with `advance_len`. The returned pointer is invalidated by any later growth: re-fetch after one.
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

    /// Grow the length by `n` bytes written into the spare region via `spare_mut`. Caller guarantees
    /// `len() + n <= capacity()` and that those `n` bytes were initialised.
    pub const fn advance_len(self: &mut String<A>, n: usize)
        requires self.len() as int + n as int <= self.capacity() as int
        ensures self.len() == old(self.len()) + n && self.capacity() == old(self.capacity())
    {
        self.set_len(self.len() + n);
    }

    /// Free unused capacity. A heap string short enough to fit inline moves back onto the stack and frees
    /// its buffer; otherwise it reallocs down to its length. Inline strings are already minimal.
    pub fn shrink_to_fit(self: &mut String<A>)
        ensures self.view() == old(self.view())
    {
        if !self.is_large() {
            return;
        }
        ghost let v0 = self.view();
        let n = self.repr.large.len;
        let p = self.repr.large.ptr;
        let cap = self.capacity(); // read BEFORE any memcpy: the inline move overwrites the union's cap field
        if n <= SSO_CAP {
            // Move back inline, then free the heap buffer.
            if n > 0 {
                unsafe memcpy(&mut self.repr.small.data[0], p, n);
            }
            // Clears the discriminant (n <= SSO_CAP): the string is whole again before the free, which
            // may panic.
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

    /// Free the contents but keep any heap allocation for reuse.
    pub const fn clear(self: &mut String<A>)
        ensures self.view() == Seq::<u8>::empty()
    {
        self.set_len(0);
    }

    /// Shorten to at most `new_len` bytes (no-op if already shorter). Caller keeps UTF-8 boundaries.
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

    // --- append --------------------------------------------------------------------------------.

    /// Append the bytes of `src` (the bulk primitive the other appenders build on).
    // Out of line: each representation has its own copy, too large for every append site (inlined, they
    // made the compiler 6% larger and its build no faster).
    @noinline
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

    // `push_bytes` past the growth, on the heap representation: each representation proves alone.
    fn append_large(self: &mut String<A>, src: Slice<u8>)
        requires self.repr.small.len >= 0x80 && self.len() as int + src.len as int <= self.capacity() as int
        ensures self.view() == old(self.view()).concat(src.view())
    {
        let len = self.len();
        let n = src.len;
        ghost let v1 = self.view();
        let p = self.repr.large.ptr;
        unsafe memcpy(unsafe (p + len), src.ptr, n);
        // The block: the first `len` bytes, then the copied ones.
        assert block(self.repr.large.ptr).take(len as int + n as int) == v1.concat(src.view()) by {};
        assert self.storage().take(len as int + n as int) == v1.concat(src.view()) by {};
        self.set_len(len + n);
    }

    // `push_bytes` past the growth, on the inline representation.
    fn append_small(self: &mut String<A>, src: Slice<u8>)
        requires self.repr.small.len < 0x80 && self.len() as int + src.len as int <= self.capacity() as int
        ensures self.view() == old(self.view()).concat(src.view())
    {
        let len = self.len();
        let n = src.len;
        ghost let v1 = self.view();
        let p = (&mut self.repr.small.data[0]) as *mut u8;
        unsafe memcpy(unsafe (p + len), src.ptr, n);
        assert self.storage().take(len as int + n as int) == v1.concat(src.view()) by {};
        self.set_len(len + n);
    }

    /// Append one raw byte.
    pub fn push_byte(self: &mut String<A>, b: u8)
        panics if self.view().len() + 1 >= LARGE_BIT as int
        ensures self.view() == old(self.view()).push(b)
        ensures self.view().len() == old(self.view()).len() + 1
        ensures utf8_valid_from(old(self.view()), 0) && b < 0x80 ==> utf8_valid_from(self.view(), 0)
    {
        // The growth keeps the length: read before it.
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

    /// Append one Unicode scalar value, UTF-8 encoded into 1-4 bytes.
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
        // The encoding, then one append.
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

    /// Append the bytes of a `str` (e.g. a string literal).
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

    /// Append another String's bytes.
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

    // Write the `n` base-10 ASCII digits of `value` (and a leading '-' when `neg` is set) into `self`'s
    // already-reserved tail `len..len + total`, then advance the length.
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

    /// Append the base-10 digits of an unsigned integer: the space for all of them is reserved once, then
    /// the digits are written in place.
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

    /// Append the base-10 digits of a signed integer, with a leading '-' when negative. The magnitude is
    /// taken in u64 (`0 - value`) so i64::MIN is handled without overflow.
    pub fn push_i64(self: &mut String<A>, value: i64)
        panics if self.view().len() + 21 >= LARGE_BIT as int
        ensures self.view().len() > old(self.view()).len() && self.view().len() <= old(self.view()).len() + 21
        ensures utf8_valid_from(old(self.view()), 0) ==> utf8_valid_from(self.view(), 0)
    {
        if value < 0 {
            let mag = (value as u64).wrapping_neg();
            dec_len_bounds(mag);
            let n = dec_digits_u64(mag);
            self.reserve(n + 1);
            self.append_dec_u64(mag, n, true);
        } else {
            dec_len_bounds(value as u64);
            self.push_u64(value as u64);
        }
    }

    /// Append the base-16 digits of an unsigned integer (no "0x" prefix). `upper` selects A-F vs a-f.
    /// Recurses on the high nibbles so they print first; 0 prints as a single "0".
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
            let mut base: u64 = 87; // 'a' - 10
            if upper {
                // 'A' - 10.
                base = 55;
            }
            self.push_byte((base + d) as u8);
        }
    }

    /// Append a signed integer in hex, with a leading '-' on negatives (magnitude in u64, so i64::MIN is safe).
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

    /// Append the base-2 digits of an unsigned integer ('{:b}', no "0b" prefix). 0 prints as "0".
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

    /// Append a floating-point value with exactly `prec` digits after the decimal point ('{:.N}').
    pub fn push_f64_prec(self: &mut String<A>, value: f64, prec: u32)
        panics if true
        ensures self.len() >= old(self.len())
    {
        // A NaN's sign is the machine's (IEEE 754 leaves it open): every NaN prints as `nan`.
        if value != value {
            self.push_str("nan");
            return;
        }
        // Straight into the spare capacity. snprintf reports the full length, so a result that did not fit
        // (with its NUL) is formatted again into a reservation of exactly that size.
        let len = self.len();
        let room = self.capacity() - len;
        let p = if self.is_large() {
            self.repr.large.ptr
        } else {
            (&mut self.repr.small.data[0]) as *mut u8
        };
        let n = unsafe snprintf((unsafe (p + len)) as *mut char, room, "%.*f", prec as i32, value);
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
            let _ = unsafe snprintf((unsafe (q + len)) as *mut char, n as usize + 1, "%.*f", prec as i32, value);
        }
        self.advance_len(n as usize);
    }

    /// Append `s` in a `width`-byte field padded with `fill` ('{:>8}', '{:08}', '{:^6}').
    /// `align`: 0 = left, 1 = right, 2 = center. A right-aligned zero fill is numeric-aware:
    /// a leading '-' stays in front of the zeros.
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

    /// Pad, in place, the field appended since `from` (a prior `len()`) to `width` bytes: the
    /// no-temporary twin of `push_padded` for values formatted directly into this string: one
    /// reserve, one memmove of the field, then two fills. Same rules: `align` 0 = left, 1 = right,
    /// 2 = center; a right-aligned zero fill keeps a leading '-' in front of the zeros.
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

    // `pad_at`'s writes: the field of `n` bytes at `from` moves `lead` bytes right after its first `sign`
    // bytes, and `fill` takes the `lead` bytes it leaves and the bytes after it up to `from + width`.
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
            unsafe memmove(unsafe (p + sign + lead), unsafe (p + sign), n - sign);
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

    /// Append a floating-point value formatted by C's "%g" (compact, round-trip-ish), written straight
    /// into the spare capacity: "%g" needs at most 13 bytes plus the NUL, so the second format never runs.
    pub fn push_f64(self: &mut String<A>, value: f64)
        panics if true
        ensures self.len() >= old(self.len())
    {
        // A NaN's sign is the machine's (IEEE 754 leaves it open): every NaN prints as `nan`.
        if value != value {
            self.push_str("nan");
            return;
        }
        // A result that did not fit (with its NUL) is formatted again into a reservation of that size.
        self.reserve(16);
        let len = self.len();
        let p = if self.is_large() {
            self.repr.large.ptr
        } else {
            (&mut self.repr.small.data[0]) as *mut u8
        };
        let n = unsafe snprintf((unsafe (p + len)) as *mut char, 16, "%g", value);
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
            let _ = unsafe snprintf((unsafe (q + len)) as *mut char, n as usize + 1, "%g", value);
        }
        self.advance_len(n as usize);
    }

    /// Insert one byte at index `i`, shifting the tail right. Panics when `i > len`.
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

    // Move bytes `i` to `len` one place right (`insert_byte`'s room): the bytes before `i` stay. One function
    // per representation, each proved alone.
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
        unsafe memmove(unsafe (p + i) + 1, unsafe (p + i), len - i);
    }

    const fn shift_right_small(self: &mut String<A>, i: usize, len: usize)
        requires i <= len && len == self.len() && len < self.capacity() && self.repr.small.len < 0x80
        ensures self.len() == len && self.capacity() == old(self.capacity()) && len as int < self.storage().len()
        ensures self.storage().take(i as int) == old(self.view()).take(i as int)
        ensures self.storage().subrange(i as int + 1, len as int + 1) == old(self.view()).skip(i as int)
    {
        let p = (&mut self.repr.small.data[0]) as *mut u8;
        unsafe memmove(unsafe (p + i) + 1, unsafe (p + i), len - i);
    }

    /// Insert a `str` at byte index `i`, shifting the tail right. Panics when `i > len`.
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
        unsafe memmove(unsafe (p + i) + text.len(), unsafe (p + i), len - i);
        unsafe memcpy(unsafe (p + i), text.ptr(), text.len());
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
        unsafe memmove(unsafe (p + i) + text.len(), unsafe (p + i), len - i);
        unsafe memcpy(unsafe (p + i), text.ptr(), text.len());
        take_take(s0, len as int, i as int);
        take_sub(s0, len as int, i as int, len as int);

        assert self.storage().take(len as int + text.len() as int) == v1.take(i as int).concat(text.view()).concat(
            v1.skip(i as int),
        ) by {};
        self.set_len(len + text.len());
    }

    // --- remove --------------------------------------------------------------------------------.

    /// Remove and return the last byte, or 0 if the string is empty.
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
        let p = if self.is_large() {
            self.repr.large.ptr
        } else {
            (&mut self.repr.small.data[0]) as *mut u8
        };
        let b = unsafe p[len - 1];
        take_take(self.storage(), len as int, len as int - 1);
        take_at(self.storage(), len as int, len as int - 1);
        self.set_len(len - 1);
        return b;
    }

    @inline
    const fn decode_utf8_at(p: *const u8, start: usize, n: usize) u32
        requires start as int + n as int <= usize::MAX as int
    {
        let b0 = (unsafe p[start]) as u32;
        if n == 2 {
            return (b0 & 0x1F) << 6 | (unsafe p[start + 1]) as u32 & 0x3F;
        }
        if n == 3 {
            return (b0 & 0x0F) << 12 | ((unsafe p[start + 1]) as u32 & 0x3F) << 6 | (unsafe p[start + 2]) as u32 & 0x3F;
        }
        if n == 4 {
            return (b0 & 0x07) << 18 | ((unsafe p[start + 1]) as u32 & 0x3F) << 12 | ((unsafe p[start + 2]) as u32 & 0x3F) << 6 | (unsafe p[start + 3]) as u32 & 0x3F;
        }
        return b0;
    }

    /// Remove and return the last UTF-8 scalar value (walking back over continuation bytes), or 0 if
    /// empty: the inverse of `push`.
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
        let p = if self.is_large() {
            self.repr.large.ptr
        } else {
            (&mut self.repr.small.data[0]) as *mut u8
        };
        let mut start = len - 1;
        while start > 0 && (unsafe p[start] & 0xC0) == 0x80
            invariant start < len && len == self.len() && len <= self.capacity()
        {
            // Skip 0b10xxxxxx continuation bytes.
            start = start - 1;
        }
        let ch = String::<A>::decode_utf8_at(p, start, len - start);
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

    /// Remove and return the byte at index `i`, shifting the tail left. Panics when `i >= len`.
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
        let p = if self.is_large() {
            self.repr.large.ptr
        } else {
            (&mut self.repr.small.data[0]) as *mut u8
        };
        let b = unsafe p[i];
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

    // Move bytes `i + 1` to `len` one place left (`remove_byte`'s gap): the bytes before `i` stay.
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
        unsafe memmove(unsafe (p + i), unsafe (p + i) + 1, len - i - 1);
        assert self.storage().take(i as int) == s0.take(i as int) by {};
        assert self.storage().subrange(i as int, len as int - 1) == s0.subrange(i as int + 1, len as int) by {};
        take_sub(s0, len as int, i as int + 1, len as int);
        take_take(s0, len as int, i as int);
    }

    // --- access --------------------------------------------------------------------------------.

    /// The byte at `i`. Panics when `i >= len`.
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

    /// Overwrite the byte at `i`. Panics when `i >= len`.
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

    /// A read-only pointer to the bytes (inline or heap). See the module-level caveat on small strings.
    pub const fn as_ptr(self: &String<A>) *const u8
        ensures |r| self.repr.small.len >= 0x80 ==> r == self.repr.large.ptr as *const u8
    {
        if self.is_large() {
            return self.repr.large.ptr;
        }
        return &self.repr.small.data[0];
    }

    // The bytes as a slice of the active representation.
    const fn bytes_slice(self: &String<A>) []u8
        ensures |r| r.view() == self.view()
    {
        if self.is_large() {
            return unsafe Slice::<u8> { ptr: self.repr.large.ptr, len: self.repr.large.len };
        }
        return unsafe Slice::<u8> { ptr: &self.repr.small.data[0], len: self.repr.small.len as usize };
    }

    /// Raw mutable pointer to the bytes, from the exclusive borrow (`as_ptr`'s never writes); a write keeps
    /// them UTF-8. Invalidated by any reallocating mutation.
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

    /// Borrowed iterators over the bytes: delegate to the `str` view: valid until the next mutation, and
    /// only while `self` is alive (bind the String to a `let`; do not iterate a temporary's iterator).
    pub const fn bytes(self: &String<A>) Bytes
        ensures |r| r.s.view() == self.view() && r.i == 0
    {
        return self.as_str().bytes();
    }

    /// Iterator over the Unicode scalars (assumes valid UTF-8).
    pub const fn chars(self: &String<A>) Chars
        ensures |r| r.s.view() == self.view() && r.i == 0
    {
        return self.as_str().chars();
    }

    /// Iterator over the pieces between occurrences of `sep`.
    pub const fn split<'a>(self: &'a String<A>, sep: str<'a>) Split<'a>
        ensures |r| r.s.view() == self.view() && r.i == 0 && r.sep.view() == sep.view()
    {
        return self.as_str().split(sep);
    }

    /// Iterator over the lines without their terminators.
    pub const fn lines(self: &String<A>) Lines
        ensures |r| r.s.view() == self.view() && r.i == 0
    {
        return self.as_str().lines();
    }

    /// A NUL-terminated `*const char` view of the bytes, for passing to C APIs (the FFI `.cstr()` bridge).
    /// Writes a trailing 0 right past `len` without changing the length, growing by one byte if needed. The
    /// pointer is valid until the next mutation; embedded NULs make C see a truncated string.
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

    /// `cstr` to write in place (a C routine that fills a template, `mkstemp`'s `XXXXXX`); a write keeps the
    /// bytes UTF-8.
    pub fn cstr_mut(self: &mut String<A>) *mut char
        panics if self.view().len() + 1 >= LARGE_BIT as int
        ensures self.view() == old(self.view()) && self.len() == old(self.len()) && self.len() < self.capacity()
        ensures |r| self.repr.small.len >= 0x80 ==> r as *mut u8 == self.repr.large.ptr
        ensures |r| self.repr.small.len < 0x80 ==> r as *mut u8 == (&mut self.repr.small.data[0]) as *mut u8
    {
        let _ = self.cstr();
        return self.as_mut_ptr() as *mut char;
    }

    /// Number of UTF-8 scalar values: every byte that is not a 0b10xxxxxx continuation starts one.
    pub const fn char_count(self: &String<A>) usize
        ensures |r| r <= self.len()
    {
        let n = self.len();
        let p = self.as_ptr();
        let mut count: usize = 0;
        for i in 0..n
            invariant count <= i
        {
            if (unsafe p[i] & 0xC0) != 0x80 {
                count = count + 1;
            }
        }
        return count;
    }

    /// Bytes [start, end) copied into a new owned String (through a copy of this string's allocator).
    /// Panics unless `start <= end <= len`.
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

    /// `self` repeated `n` times in a freshly allocated String (same allocator).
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
        // One reservation: each append then fits.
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

    // --- compare -------------------------------------------------------------------------------.

    /// Byte equality with another String.
    pub const fn equals(self: &String<A>, other: &String<A>) bool
        ensures |r| r == (self.view() == other.view())
    {
        return self.bytes_slice() == other.bytes_slice();
    }

    /// Byte equality with a `str`.
    pub const fn eq_str(self: &String<A>, text: str) bool
        ensures |r| r == (self.view() == text.view())
    {
        let a = self.as_str();
        return a.eq(&text);
    }

    /// ASCII-case-insensitive content equality (multibyte bytes must match exactly).
    pub const fn eq_ignore_ascii_case(self: &String<A>, other: &String<A>) bool
        ensures |r| r ==> self.len() == other.len()
    {
        let n = self.len();
        if n != other.len() {
            return false;
        }
        let a = self.as_ptr();
        let b = other.as_ptr();
        for i in 0..n {
            let mut x = unsafe a[i];
            let mut y = unsafe b[i];
            if x >= 65 && x <= 90 {
                x = x + 32;
            } // fold A-Z to a-z
            if y >= 65 && y <= 90 {
                y = y + 32;
            }
            if x != y {
                return false;
            }
        }
        return true;
    }

    /// True if every byte is ASCII (< 0x80): i.e. no multibyte UTF-8 sequences.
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

    // --- search --------------------------------------------------------------------------------.

    /// True when the bytes begin with `prefix`.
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

    /// True when the bytes end with `suffix`.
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
        return unsafe memcmp(unsafe (self.as_ptr() + (n - suffix.len())), suffix.ptr(), suffix.len()) == 0;
    }

    /// First index of byte `b`, or `len` (a past-the-end sentinel) if absent.
    pub const fn index_of_byte(self: &String<A>, b: u8) usize
        ensures |r| r <= self.len()
    {
        let n = self.len();
        let p = self.as_ptr();
        for i in 0..n {
            if unsafe p[i] == b {
                return i;
            }
        }
        return n;
    }

    /// Last index of byte `b`, or `len` if absent.
    pub const fn last_index_of_byte(self: &String<A>, b: u8) usize
        ensures |r| r <= self.len()
    {
        let n = self.len();
        let p = self.as_ptr();
        let mut i = n;
        while i > 0
            invariant i <= n
        {
            i = i - 1;
            if unsafe p[i] == b {
                return i;
            }
        }
        return n;
    }

    /// True when byte `b` occurs.
    pub const fn contains_byte(self: &String<A>, b: u8) bool
        ensures |r| !r || self.len() > 0
    {
        return self.index_of_byte(b) < self.len();
    }

    /// Count of (non-overlapping at the byte level) occurrences of byte `b`.
    pub const fn count_byte(self: &String<A>, b: u8) usize
        ensures |r| r <= self.len()
    {
        let len = self.len();
        let p = self.as_ptr();
        let mut n: usize = 0;
        for i in 0..len
            invariant n <= i
        {
            if unsafe p[i] == b {
                n = n + 1;
            }
        }
        return n;
    }

    /// First byte index where `needle` occurs, or `len` if absent (naive O(n*m) window scan).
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
            if unsafe memcmp(unsafe (p + i), needle.ptr(), needle.len()) == 0 {
                return i;
            }
        }
        return n;
    }

    /// Last byte index where `needle` occurs, or `len` if absent.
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
        let mut i = n - needle.len() + 1; // one past the highest candidate; walk down to 0
        while i > 0
            invariant i <= n - needle.len() + 1
        {
            i = i - 1;
            if unsafe memcmp(unsafe (p + i), needle.ptr(), needle.len()) == 0 {
                return i;
            }
        }
        return n;
    }

    /// True when `needle` occurs as a substring.
    pub const fn contains(self: &String<A>, needle: str) bool
        ensures |r| !r || needle.len() <= self.len()
    {
        return self.find(needle) != self.len();
    }

    // --- transform & replace -------------------------------------------------------------------.

    /// Uppercase every ASCII letter in place; other bytes untouched.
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
                // 'a'..='z' -> 'A'..='Z'.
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

    /// Lowercase every ASCII letter in place; other bytes untouched.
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
                // 'A'..='Z' -> 'a'..='z'.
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

    /// Replace every byte equal to `from` with `to`, in place.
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

    /// A new String (same allocator) with every non-overlapping occurrence of `from` replaced by `to`.
    /// Unmatched runs are copied in bulk (memcpy via push_bytes); only the replacements interrupt the copy.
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
        let mut run: usize = 0; // start of the pending unmatched run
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
        // Trailing run.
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

    /// Free leading ASCII whitespace (space, tab, newline, carriage return), shifting bytes left.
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
        unsafe memmove(p, unsafe (p + start), len - start);
        take_sub(s0, len as int, start as int, len as int);
        self.set_len(len - start);
    }

    /// Free trailing ASCII whitespace.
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

    /// Free ASCII whitespace from both ends.
    pub const fn trim(self: &mut String<A>)
        ensures self.view().len() <= old(self.view()).len()
        ensures utf8_valid_from(old(self.view()), 0) ==> utf8_valid_from(self.view(), 0)
    {
        self.trim_end();
        self.trim_start();
    }

    // --- output --------------------------------------------------------------------------------.

    /// Write the UTF-8 bytes to stdout (no trailing newline).
    pub fn print(self: &String<A>)
        ensures true
    {
        unsafe fwrite(self.as_ptr(), 1, self.len(), std_out());
    }

    /// Write the bytes plus a newline to stdout.
    pub fn println(self: &String<A>)
        ensures true
    {
        self.print();
        unsafe putchar(10);
    }

    /// Write the UTF-8 bytes to stderr (no trailing newline): the `eprint`/`eprintln` builtins' writer.
    pub fn eprint(self: &String<A>)
        ensures true
    {
        unsafe fwrite(self.as_ptr(), 1, self.len(), std_err());
    }

    /// Write the bytes plus a newline to stderr.
    pub fn eprintln(self: &String<A>)
        ensures true
    {
        self.eprint();
        unsafe fputc(10, std_err());
    }
}

extend<A: Allocator + Default> String<A> {
    /// An empty string (default-constructed allocator: `Global`, or any zero-sized/reconstructible tag).
    pub fn new() String<A>
        ensures |r| r.view() == Seq::<u8>::empty()
    {
        return String::<A>::new_in(A::default());
    }

    /// Pre-size for `cap` bytes (default allocator). Up to SSO_CAP stay inline (no allocation); more allocates.
    pub fn with_capacity(cap: usize) String<A>
        panics if cap > SSO_CAP && cap >= LARGE_BIT
        ensures |r| r.len() == 0 && r.capacity() >= cap && r.view() == Seq::<u8>::empty()
    {
        return String::<A>::with_capacity_in(A::default(), cap);
    }

    /// A new string (default allocator) holding a copy of `text`'s bytes.
    pub fn from_str(text: str) String<A>
        panics if text.len() > SSO_CAP && text.len() >= LARGE_BIT
        ensures |r| r.view() == text.view()
    {
        return String::<A>::from_str_in(A::default(), text);
    }

    /// A new string copied from a NUL-terminated C string (the inverse of `cstr`), for FFI return values
    /// such as `getenv`/`strerror`. Copies up to the first NUL. Unsafe: the caller promises a
    /// NUL-terminated string at `s`.
    pub unsafe fn from_cstr(s: *const char) String<A>
        panics if true
        ensures true
    {
        let n = strlen(s);
        let mut out = String::<A>::with_capacity(n);
        out.push_bytes(unsafe Slice::<u8> { ptr: s as *const u8, len: n });
        return out;
    }

    /// Build a fresh String (default allocator) from an unsigned / signed integer or a float.
    pub fn from_u64(value: u64) String<A>
        ensures |r| r.view().len() > 0 && r.view().len() <= 20 && utf8_valid_from(r.view(), 0)
    {
        dec_len_bounds(value);
        let mut s = String::<A>::new();
        s.push_u64(value);
        return s;
    }
    /// The decimal spelling of `value`.
    pub fn from_i64(value: i64) String<A>
        ensures |r| r.view().len() > 0 && r.view().len() <= 21 && utf8_valid_from(r.view(), 0)
    {
        let mut s = String::<A>::new();
        s.push_i64(value);
        return s;
    }
    /// The default spelling of `value` (see push_f64).
    pub fn from_f64(value: f64) String<A>
        panics if true
        ensures true
    {
        let mut s = String::<A>::new();
        s.push_f64(value);
        return s;
    }
    /// The hexadecimal spelling of `value`, without a prefix; `upper` selects A-F.
    pub fn from_hex(value: u64, upper: bool) String<A>
        ensures |r| r.view().len() == hex_len(value) && utf8_valid_from(r.view(), 0)
    {
        hex_len_bounds(value);
        let mut s = String::<A>::new();
        s.push_hex(value, upper);
        return s;
    }
}

// Release the heap buffer (through the STORED allocator) and reset to the empty, inline state. Auto-`Free`:
// a `String` is freed at scope exit (unless moved out or freed explicitly). This is sound because every
// `String`-returning method here (`clone`/`substring`/`replace`/`repeat`) allocates a FRESH buffer: none
// hands out a copy that shares the heap pointer, so no aliased owner ever exists to double-free.
extend<A: Allocator> String<A> as Free {
    pub fn free(self: &mut String<A>) {
        if self.is_large() {
            unsafe self.alloc.dealloc(self.repr.large.ptr, self.capacity(), 1);
        }
        // Back to inline, empty (clears the discriminant).
        self.repr.small.len = 0;
    }
}

// Standard-interface conformances. Thin wrappers over the methods above so `String` can be used behind
// generic bounds (`fn join<T: Format>(..)`, `fn max<T: Ord>(..)`) and so operators dispatch to it.
extend<A: Allocator> String<A> as Eq {
    /// The same bytes.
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
    /// The chunks of `str`'s hash.
    spec fn hash_chunks(self: &String<A>) Seq<Seq<u8>> {
        return Seq::<Seq<u8>>::empty().push(self.view()).push(Seq::<u8>::empty().push(0xFF));
    }

    lemma hash_equiv(a: &String<A>, b: &String<A>) {}

    /// The bytes and terminator `str::hash_into` feeds, so an equal `str` and `String` hash alike.
    pub fn hash_into<H: Hasher>(self: &String<A>, h: &mut H) {
        self.as_str().hash_into(h);
    }
}

extend<A: Allocator> String<A> as Ord {
    /// The bytes' lexicographic order (`seq_less`).
    spec fn less(self: &String<A>, other: &String<A>) bool {
        return seq_less(self.view(), other.view());
    }

    /// Lexicographic byte order; shorter is less when one is a prefix of the other.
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
    /// A deep copy: an independent value with the same contents, through a copy of this string's allocator
    /// (inline copies need no allocation).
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

// A String is its own textual form, and it is the canonical in-memory sink for formatting. `Format::fmt`
// yields the default-allocator `String` (the universal text type) regardless of `self`'s allocator, so it
// copies the bytes into a fresh `String<Global>`.
extend<A: Allocator> String<A> as Format {
    pub fn fmt(self: &String<A>) String<Global>
        ensures |r| r.view() == self.view()
    {
        return String::<Global>::from_str(self.as_str());
    }
}

extend<A: Allocator> String<A> as Writer {
    /// Append the bytes: always `Ok(bytes.len())`, the buffer grows on demand.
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

// Index conformance: `s[i]` borrows the byte at `i`, and `s[lo..hi]`; any range form, `..=` including
// the end byte, an open end meaning `len()`: is a borrowed `str` sub-view (valid until the next
// mutation, like `as_str`). Byte-addressed: bounds past `len` panic, and the caller keeps them on UTF-8
// boundaries. No IndexMut: bytes are mutated through the growing/UTF-8-aware String API.
extend<A: Allocator> String<A> as Len {
    /// Bytes currently stored. `s.len()` (this method) is the public accessor; the small/large split is
    /// internal. (A bare `s.len` would be a private member: a compile error outside this module.)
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
        let p = if self.is_large() {
            self.repr.large.ptr as *const u8
        } else {
            (&self.repr.small.data[0]) as *const u8
        };
        return &unsafe p[i];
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

/// Formatted output, compiler builtins. The first argument is a string literal with `{}` placeholders; the
/// trailing arguments fill them in order and are appended by their type (any integer/float, bool, char, str,
/// String, or any `Format` type). `{{`/`}}` are literal braces. `format` returns the built String; `print`
/// writes it to stdout; `println` adds a trailing newline. (Bodies are stubs: the typechecker rewrites a
/// `format` call into `sugar_fmt_*` shim calls, so it const-folds; the print family is lowered by codegen.)
pub fn format(_fmt: str, ...) String {
    return String::<Global>::new();
}
/// Formatted print to stdout; the compiler lowers calls, this body is never run.
pub fn print(_fmt: str, ...) {}
pub fn println(_fmt: str, ...) {}
/// Formatted print to stderr; the compiler lowers calls, this body is never run.
pub fn eprint(_fmt: str, ...) {} // like print/println, written to stderr
pub fn eprintln(_fmt: str, ...) {}

/// The print family's desugar tails: consume the rendered buffer (write, then free) so the
/// checker-built sugar block owns no live String at its end.
pub fn sugar_print(f: String) {
    f.print();
}
/// `println` shim: prints the formatted String plus newline to stdout and consumes it.
pub fn sugar_println(f: String) {
    f.println();
}
/// `eprint` shim: prints the formatted String to stderr and consumes it.
pub fn sugar_eprint(f: String) {
    f.eprint();
}
/// `eprintln` shim: prints the formatted String plus newline to stderr and consumes it.
pub fn sugar_eprintln(f: String) {
    f.eprintln();
}
/// `format_into`'s desugar tail: append the rendered piece into the destination buffer, consuming it.
pub fn sugar_format_into(dst: &mut String, f: String)
    panics if dst.view().len() + f.view().len() >= LARGE_BIT as int
    ensures dst.view() == old(dst.view()).concat(f.view())
{
    dst.push_string(&f);
}

// Like `format`, but APPENDS the rendered output into this buffer instead of returning a new String:
// zero allocation (reuses the buffer's capacity). It is a METHOD so the receiver's `&mut` borrow defers
// past the argument evaluation (a free-fn `&mut dst` arg would collide with `self.X` format args).
// Lowered by codegen; this body is never emitted.
extend<A: Allocator> String<A> {
    /// Formatted append; the compiler lowers calls, this body is never run.
    pub fn format_into(self: &mut String<A>, _fmt: str, ...) {}
}

/// The typechecker rewrites every `format(..)` call into a block of assignments through these
/// shims (`f = sugar_fmt_i64(f, v);`) so the result const-folds like ordinary code. The String
/// threads BY VALUE (move in, move out): statements keep C's evaluation order strict, and a padded
/// placeholder reuses the same shims to render its piece as one nested expression, so no second
/// local is ever needed. Each value parameter's type is what the widening rules let every dispatched
/// source type reach implicitly (the rewrite synthesizes no casts). Not meant to be called by hand.
pub fn sugar_fmt_new() String
    ensures |r| r.view() == Seq::<u8>::empty()
{
    return String::<Global>::new();
}
/// Matchertext interpolation guard: a hole's rendered piece must itself be matchertext; the
/// ASCII matchers (), [], {} must properly match, so no runtime value can break out of the
/// literal's structure (each compliant piece keeps the whole result compliant, and matching can
/// never complete ACROSS holes). Byte-level scan: matchers are ASCII, every other byte passes
/// through uninspected. Panics on violation; in a const context the panic fails the fold instead.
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
/// `format` shim: appends a `str` to `s` and returns it.
pub fn sugar_fmt_str(mut s: String, v: str) String
    panics if s.view().len() + v.view().len() >= LARGE_BIT as int
    ensures |r| r.view() == old(s.view()).concat(v.view())
    ensures |r| utf8_valid_from(old(s.view()), 0) && utf8_valid_from(v.view(), 0) ==> utf8_valid_from(r.view(), 0)
{
    s.push_str(v);
    return s;
}
/// `format` shim: appends a borrowed String to `s` and returns it.
pub fn sugar_fmt_string(mut s: String, v: &String) String
    panics if s.view().len() + v.view().len() >= LARGE_BIT as int
    ensures |r| r.view() == old(s.view()).concat(v.view())
    ensures |r| utf8_valid_from(old(s.view()), 0) && utf8_valid_from(v.view(), 0) ==> utf8_valid_from(r.view(), 0)
{
    s.push_string(v);
    return s;
}
/// `format` shim: appends an owned String (consumed) to `s` and returns it.
pub fn sugar_fmt_owned(mut s: String, v: String) String
    panics if s.view().len() + v.view().len() >= LARGE_BIT as int
    ensures |r| r.view() == old(s.view()).concat(old(v.view()))
    ensures |r| utf8_valid_from(old(s.view()), 0) && utf8_valid_from(old(v.view()), 0) ==> utf8_valid_from(r.view(), 0)
{
    s.push_string(&v);
    return s;
}
/// `format` shim: appends a signed integer in decimal to `s` and returns it.
pub fn sugar_fmt_i64(mut s: String, v: i64) String
    panics if s.view().len() + 21 >= LARGE_BIT as int
    ensures |r| utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(r.view(), 0)
{
    s.push_i64(v);
    return s;
}
/// `format` shim: appends an unsigned integer in decimal to `s` and returns it.
pub fn sugar_fmt_u64(mut s: String, v: u64) String
    panics if s.view().len() + 20 >= LARGE_BIT as int
    ensures |r| utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(r.view(), 0)
{
    dec_len_bounds(v);
    s.push_u64(v);
    return s;
}
/// Isize/usize have no implicit widening (their width is platform-dependent), so they get their own
/// shims; same for their hex/bin forms below.
pub fn sugar_fmt_isize(mut s: String, v: isize) String
    panics if s.view().len() + 21 >= LARGE_BIT as int
    ensures |r| utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(r.view(), 0)
{
    s.push_i64(v as i64);
    return s;
}
/// `format` shim: appends a usize in decimal to `s` and returns it.
pub fn sugar_fmt_usize(mut s: String, v: usize) String
    panics if s.view().len() + 20 >= LARGE_BIT as int
    ensures |r| utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(r.view(), 0)
{
    dec_len_bounds(v as u64);
    s.push_u64(v as u64);
    return s;
}
/// `format` shim: appends an f64 with the default precision to `s` and returns it.
pub fn sugar_fmt_f64(mut s: String, v: f64) String
    panics if true
    ensures |r| r.len() >= old(s.len())
{
    s.push_f64(v);
    return s;
}
/// `format` shim: appends an f64 with `prec` fractional digits to `s` and returns it.
pub fn sugar_fmt_f64_prec(mut s: String, v: f64, prec: u32) String
    panics if true
    ensures |r| r.len() >= old(s.len())
{
    s.push_f64_prec(v, prec);
    return s;
}
/// `format` shim: appends `true`/`false` to `s` and returns it.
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
/// `format` shim: appends a char as one byte to `s` and returns it.
pub fn sugar_fmt_char(mut s: String, v: char) String
    panics if s.view().len() + 1 >= LARGE_BIT as int
    ensures |r| r.view() == old(s.view()).push(v as u8)
{
    s.push_byte(v as u8);
    return s;
}
/// `format` shim: appends a signed integer in lowercase hex to `s` and returns it.
pub fn sugar_fmt_hex_i(mut s: String, v: i64) String
    panics if s.view().len() + 17 >= LARGE_BIT as int
    ensures |r| utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(r.view(), 0)
{
    s.push_hex_i64(v, false);
    return s;
}
/// `format` shim: appends a signed integer in uppercase hex to `s` and returns it.
pub fn sugar_fmt_hex_i_up(mut s: String, v: i64) String
    panics if s.view().len() + 17 >= LARGE_BIT as int
    ensures |r| utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(r.view(), 0)
{
    s.push_hex_i64(v, true);
    return s;
}
/// `format` shim: appends an unsigned integer in lowercase hex to `s` and returns it.
pub fn sugar_fmt_hex_u(mut s: String, v: u64) String
    panics if s.view().len() + 16 >= LARGE_BIT as int
    ensures |r| utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(r.view(), 0)
{
    hex_len_bounds(v);
    s.push_hex(v, false);
    return s;
}
/// `format` shim: appends an unsigned integer in uppercase hex to `s` and returns it.
pub fn sugar_fmt_hex_u_up(mut s: String, v: u64) String
    panics if s.view().len() + 16 >= LARGE_BIT as int
    ensures |r| utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(r.view(), 0)
{
    hex_len_bounds(v);
    s.push_hex(v, true);
    return s;
}
/// `format` shim: appends a char in lowercase hex to `s` and returns it.
pub fn sugar_fmt_hex_c(mut s: String, v: char) String
    panics if s.view().len() + 16 >= LARGE_BIT as int
    ensures |r| utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(r.view(), 0)
{
    hex_len_bounds(v as u64);
    s.push_hex(v as u64, false);
    return s;
}
/// `format` shim: appends a char in uppercase hex to `s` and returns it.
pub fn sugar_fmt_hex_c_up(mut s: String, v: char) String
    panics if s.view().len() + 16 >= LARGE_BIT as int
    ensures |r| utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(r.view(), 0)
{
    hex_len_bounds(v as u64);
    s.push_hex(v as u64, true);
    return s;
}
/// `format` shim: appends an isize in lowercase hex to `s` and returns it.
pub fn sugar_fmt_hex_is(mut s: String, v: isize) String
    panics if s.view().len() + 17 >= LARGE_BIT as int
    ensures |r| utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(r.view(), 0)
{
    s.push_hex_i64(v as i64, false);
    return s;
}
/// `format` shim: appends an isize in uppercase hex to `s` and returns it.
pub fn sugar_fmt_hex_is_up(mut s: String, v: isize) String
    panics if s.view().len() + 17 >= LARGE_BIT as int
    ensures |r| utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(r.view(), 0)
{
    s.push_hex_i64(v as i64, true);
    return s;
}
/// `format` shim: appends a usize in lowercase hex to `s` and returns it.
pub fn sugar_fmt_hex_us(mut s: String, v: usize) String
    panics if s.view().len() + 16 >= LARGE_BIT as int
    ensures |r| utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(r.view(), 0)
{
    hex_len_bounds(v as u64);
    s.push_hex(v as u64, false);
    return s;
}
/// `format` shim: appends a usize in uppercase hex to `s` and returns it.
pub fn sugar_fmt_hex_us_up(mut s: String, v: usize) String
    panics if s.view().len() + 16 >= LARGE_BIT as int
    ensures |r| utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(r.view(), 0)
{
    hex_len_bounds(v as u64);
    s.push_hex(v as u64, true);
    return s;
}
/// `{:b}` renders at the ARGUMENT's width (an i8 shows 8 digits), so one shim per width; the sub-64
/// ones take i64 because every narrower integer, signed or not, widens to it losslessly.
pub fn sugar_fmt_bin8(mut s: String, v: i64) String
    panics if s.view().len() + 64 >= LARGE_BIT as int
    ensures |r| utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(r.view(), 0)
{
    let x = (v & 0xFF) as u64;
    bin_len_bounds(x);
    s.push_bin(x);
    return s;
}
/// `format` shim: appends the low 16 bits in binary to `s` and returns it.
pub fn sugar_fmt_bin16(mut s: String, v: i64) String
    panics if s.view().len() + 64 >= LARGE_BIT as int
    ensures |r| utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(r.view(), 0)
{
    let x = (v & 0xFFFF) as u64;
    bin_len_bounds(x);
    s.push_bin(x);
    return s;
}
/// `format` shim: appends the low 32 bits in binary to `s` and returns it.
pub fn sugar_fmt_bin32(mut s: String, v: i64) String
    panics if s.view().len() + 64 >= LARGE_BIT as int
    ensures |r| utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(r.view(), 0)
{
    let x = (v & 0xFFFFFFFF) as u64;
    bin_len_bounds(x);
    s.push_bin(x);
    return s;
}
/// `format` shim: appends a signed integer's 64 bits in binary to `s` and returns it.
pub fn sugar_fmt_bin64i(mut s: String, v: i64) String
    panics if s.view().len() + 64 >= LARGE_BIT as int
    ensures |r| utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(r.view(), 0)
{
    bin_len_bounds(v as u64);
    s.push_bin(v as u64);
    return s;
}
/// `format` shim: appends an unsigned integer in binary to `s` and returns it.
pub fn sugar_fmt_bin64u(mut s: String, v: u64) String
    panics if s.view().len() + 64 >= LARGE_BIT as int
    ensures |r| utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(r.view(), 0)
{
    bin_len_bounds(v);
    s.push_bin(v);
    return s;
}
/// `format` shim: appends a char in binary to `s` and returns it.
pub fn sugar_fmt_bin_c(mut s: String, v: char) String
    panics if s.view().len() + 64 >= LARGE_BIT as int
    ensures |r| utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(r.view(), 0)
{
    bin_len_bounds(v as u64);
    s.push_bin(v as u64);
    return s;
}
/// `format` shim: appends an isize in binary to `s` and returns it.
pub fn sugar_fmt_bin_is(mut s: String, v: isize) String
    panics if s.view().len() + 64 >= LARGE_BIT as int
    ensures |r| utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(r.view(), 0)
{
    let x = (v as i64) as u64;
    bin_len_bounds(x);
    s.push_bin(x);
    return s;
}
/// `format` shim: appends a usize in binary to `s` and returns it.
pub fn sugar_fmt_bin_us(mut s: String, v: usize) String
    panics if s.view().len() + 64 >= LARGE_BIT as int
    ensures |r| utf8_valid_from(old(s.view()), 0) ==> utf8_valid_from(r.view(), 0)
{
    bin_len_bounds(v as u64);
    s.push_bin(v as u64);
    return s;
}
/// `format` shim: appends a `Format` value through its `fmt` to `s` and returns it.
pub fn sugar_fmt_val<T: Format>(mut s: String, v: &T) String
    panics if true
    ensures |r| r.len() >= old(s.len())
{
    let r = v.fmt();
    s.push_string(&r);
    return s;
}
/// `format` shim: appends an owned `Format` value (consumed) through its `fmt` to `s` and returns it.
pub fn sugar_fmt_val_owned<T: Format>(mut s: String, v: T) String
    panics if true
    ensures |r| r.len() >= old(s.len())
{
    let r = v.fmt();
    s.push_string(&r);
    return s;
}
/// Width padding: `piece` is the placeholder rendered on its own (by the shims above, on a fresh
/// String: SSO keeps short pieces off the heap); it lands in `s` filled up to `width` with
/// `fill`'s first byte (space when empty: the spec had no fill character to point at).
pub fn sugar_fmt_pad_l(mut s: String, piece: String, width: usize, fill: str) String
    panics if true
    ensures |r| r.len() >= old(s.len())
{
    let from = s.len();
    s.push_string(&piece);
    s.pad_at(from, width, sugar_fill_byte(fill), 0u8);
    return s;
}
/// `format` shim: appends `piece` right-aligned in `width` columns, padded with `fill`.
pub fn sugar_fmt_pad_r(mut s: String, piece: String, width: usize, fill: str) String
    panics if true
    ensures |r| r.len() >= old(s.len())
{
    let from = s.len();
    s.push_string(&piece);
    s.pad_at(from, width, sugar_fill_byte(fill), 1u8);
    return s;
}
/// `format` shim: appends `piece` centered in `width` columns, padded with `fill`.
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

extend<A: Allocator> String<A> as AsStr {
    /// The bytes as a borrowed `str` view: valid until the next mutation and, for a small string, until a move.
    @trusted
    pub const fn as_str(self: &String<A>) str
        ensures |r| r.view() == self.view()
    {
        return unsafe str::from_raw(self.as_ptr(), self.len());
    }
}
