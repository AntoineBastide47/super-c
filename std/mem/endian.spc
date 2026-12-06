// Byte-order reads and writes of builtin scalars in byte slices (Go's `encoding/binary` LittleEndian and
// BigEndian, Odin's `core:encoding/endian`, C++ `std::byteswap` over `std::memcpy`): one generic API over
// the sealed interface `EndianScalar`, which `u8` to `u64`, `i8` to `i64`, `usize`, `isize`, `f32` and
// `f64` implement.
//
// A read or write at byte offset `off` checks the bounds once and then moves the value with one unaligned
// load or store, plus one byte swap when the order differs from the target's `ENDIAN`. The plain forms
// panic when the slice is too short (a contract violation); `try_read_le` and `try_read_be` return
// `None` for untrusted input. A float keeps its exact bits, NaN payloads included. Every operation is
// O(1); only `append_le` and `append_be` allocate, through the vector's allocator, amortized O(1). The
// functions are pure over their arguments and safe from every thread. Import with
// `import std::mem::endian;`.

import std::mem::ptr;
import std::spec::seq as *;

/// A builtin scalar that the byte-order functions read and write: `u8` to `u64`, `i8` to `i64`, `usize`,
/// `isize`, `f32` and `f64`. Only `std` implements it.
pub interface EndianScalar: Copy {
    /// The value with its bytes in reverse order (C++ `std::byteswap`; the bits of a float).
    fn swap_bytes(self: Self) Self;

    /// The `sizeof(Self)` bytes of `self`, least significant first.
    spec fn le_bytes(self: Self) Seq<u8>
        ensures |r| r.len() == sizeof(Self) as int;

    /// The `sizeof(Self)` bytes of `self`, most significant first.
    spec fn be_bytes(self: Self) Seq<u8>
        ensures |r| r.len() == sizeof(Self) as int;

    /// Store `self` little-endian at byte offset `off` of `b`.
    fn write_le_bytes(self: Self, b: []mut u8, off: usize)
        requires sizeof(Self) <= b.len() && off <= b.len() - sizeof(Self)
        ensures b.len() == old(b.len())
        ensures b.view() == old(b.view()).take(off as int).concat(self.le_bytes()).concat(
            old(b.view()).skip(off as int + sizeof(Self) as int),
        )
        panics if false;

    /// Store `self` big-endian at byte offset `off` of `b`.
    fn write_be_bytes(self: Self, b: []mut u8, off: usize)
        requires sizeof(Self) <= b.len() && off <= b.len() - sizeof(Self)
        ensures b.len() == old(b.len())
        ensures b.view() == old(b.view()).take(off as int).concat(self.be_bytes()).concat(
            old(b.view()).skip(off as int + sizeof(Self) as int),
        )
        panics if false;
}

spec fn le_u16(v: u16) Seq<u8> {
    return Seq::<u8>::empty().push(v as u8).push((v >> 8) as u8);
}

spec fn be_u16(v: u16) Seq<u8> {
    return Seq::<u8>::empty().push((v >> 8) as u8).push(v as u8);
}

spec fn le_u32(v: u32) Seq<u8> {
    return Seq::<u8>::empty().push(v as u8).push((v >> 8) as u8).push((v >> 16) as u8).push((v >> 24) as u8);
}

spec fn be_u32(v: u32) Seq<u8> {
    return Seq::<u8>::empty().push((v >> 24) as u8).push((v >> 16) as u8).push((v >> 8) as u8).push(v as u8);
}

spec fn be_u64(v: u64) Seq<u8> {
    return Seq::<u8>::empty().push((v >> 56) as u8).push((v >> 48) as u8).push((v >> 40) as u8).push((v >> 32) as u8).push(
        (v >> 24) as u8,
    ).push((v >> 16) as u8).push((v >> 8) as u8).push(v as u8);
}

// The value in little-endian byte order, from or to the target's order.
@always_inline
const fn to_le<T: EndianScalar>(x: T) T {
    if ENDIAN == Endian::Big {
        return x.swap_bytes();
    }
    return x;
}

// The value in big-endian byte order, from or to the target's order.
@always_inline
const fn to_be<T: EndianScalar>(x: T) T {
    if ENDIAN == Endian::Little {
        return x.swap_bytes();
    }
    return x;
}

// True when `n` bytes at `off` are inside a slice of `len` bytes. `n` is a constant at every call, so
// `len - n` is the only subtraction and cannot wrap.
@always_inline
const fn fits(len: usize, off: usize, n: usize) bool {
    return n <= len && off <= len - n;
}

/// The little-endian `T` at byte offset `off` of `b`. Panics: fewer than `sizeof(T)` bytes from `off`.
pub const fn read_le<T: EndianScalar>(b: []u8, off: usize) T {
    if !fits(b.len(), off, sizeof(T)) {
        panic("endian: read past the end of the slice");
    }
    return to_le(unsafe ptr::read_unaligned::<T>(b.as_ptr() + off));
}

/// The big-endian `T` at byte offset `off` of `b`. Panics: fewer than `sizeof(T)` bytes from `off`.
pub const fn read_be<T: EndianScalar>(b: []u8, off: usize) T {
    if !fits(b.len(), off, sizeof(T)) {
        panic("endian: read past the end of the slice");
    }
    return to_be(unsafe ptr::read_unaligned::<T>(b.as_ptr() + off));
}

/// The little-endian `T` at byte offset `off` of `b`, or `None` when fewer than `sizeof(T)` bytes follow
/// `off`.
pub const fn try_read_le<T: EndianScalar>(b: []u8, off: usize) Option<T> {
    if !fits(b.len(), off, sizeof(T)) {
        return None;
    }
    return Some(to_le(unsafe ptr::read_unaligned::<T>(b.as_ptr() + off)));
}

/// The big-endian `T` at byte offset `off` of `b`, or `None` when fewer than `sizeof(T)` bytes follow
/// `off`.
pub const fn try_read_be<T: EndianScalar>(b: []u8, off: usize) Option<T> {
    if !fits(b.len(), off, sizeof(T)) {
        return None;
    }
    return Some(to_be(unsafe ptr::read_unaligned::<T>(b.as_ptr() + off)));
}

/// Store `v` little-endian at byte offset `off` of `b`. Panics: fewer than `sizeof(T)` bytes from `off`.
pub const fn write_le<T: EndianScalar>(b: []mut u8, off: usize, v: T)
    ensures b.len() == old(b.len())
    ensures b.view() == old(b.view()).take(off as int).concat(v.le_bytes()).concat(
        old(b.view()).skip(off as int + sizeof(T) as int),
    )
    panics if !(sizeof(T) <= b.len() && off <= b.len() - sizeof(T))
{
    if !fits(b.len(), off, sizeof(T)) {
        panic("endian: write past the end of the slice");
    }
    v.write_le_bytes(b, off);
}

/// Store `v` big-endian at byte offset `off` of `b`. Panics: fewer than `sizeof(T)` bytes from `off`.
pub const fn write_be<T: EndianScalar>(b: []mut u8, off: usize, v: T)
    ensures b.len() == old(b.len())
    ensures b.view() == old(b.view()).take(off as int).concat(v.be_bytes()).concat(
        old(b.view()).skip(off as int + sizeof(T) as int),
    )
    panics if !(sizeof(T) <= b.len() && off <= b.len() - sizeof(T))
{
    if !fits(b.len(), off, sizeof(T)) {
        panic("endian: write past the end of the slice");
    }
    v.write_be_bytes(b, off);
}

/// Append the `sizeof(T)` little-endian bytes of `x` to `v`. Amortized O(1); grows `v` through its
/// allocator.
pub fn append_le<T: EndianScalar, A: Allocator>(v: &mut Vector<u8, A>, x: T) {
    let y = to_le(x);
    v.extend_from_slice(unsafe Slice::<u8> { ptr: ((&y) as *const T) as *const u8, len: sizeof(T) });
}

/// Append the `sizeof(T)` big-endian bytes of `x` to `v`. Amortized O(1); grows `v` through its
/// allocator.
pub fn append_be<T: EndianScalar, A: Allocator>(v: &mut Vector<u8, A>, x: T) {
    let y = to_be(x);
    v.extend_from_slice(unsafe Slice::<u8> { ptr: ((&y) as *const T) as *const u8, len: sizeof(T) });
}

// The byte swaps are shift-and-mask forms that C compilers turn into one `bswap` (x86_64) or `rev`
// (aarch64) instruction.

extend u8 as EndianScalar {
    pub const fn swap_bytes(self: u8) u8 {
        return self;
    }

    pub spec fn le_bytes(self: u8) Seq<u8> {
        return Seq::<u8>::empty().push(self);
    }

    pub spec fn be_bytes(self: u8) Seq<u8> {
        return Seq::<u8>::empty().push(self);
    }

    @always_inline
    pub const fn write_le_bytes(self: u8, b: []mut u8, off: usize) {
        unsafe ptr::write_unaligned::<u8>(b.as_mut_ptr() + off, self);
    }

    @always_inline
    pub const fn write_be_bytes(self: u8, b: []mut u8, off: usize) {
        unsafe ptr::write_unaligned::<u8>(b.as_mut_ptr() + off, self);
    }
}

extend u16 as EndianScalar {
    pub const fn swap_bytes(self: u16) u16 {
        return self << 8 | self >> 8;
    }

    pub spec fn le_bytes(self: u16) Seq<u8> {
        return le_u16(self);
    }

    pub spec fn be_bytes(self: u16) Seq<u8> {
        return be_u16(self);
    }

    @always_inline
    pub const fn write_le_bytes(self: u16, b: []mut u8, off: usize) {
        let x = if ENDIAN == Endian::Big {
            self.swap_bytes()
        } else {
            self
        };
        if ENDIAN == Endian::Big {
            assert x as u8 == (self >> 8) as u8 && (x >> 8) as u8 == self as u8 by {};
        }
        unsafe ptr::write_unaligned::<u16>(b.as_mut_ptr() + off, x);
    }

    @always_inline
    pub const fn write_be_bytes(self: u16, b: []mut u8, off: usize) {
        let x = if ENDIAN == Endian::Little {
            self.swap_bytes()
        } else {
            self
        };
        if ENDIAN == Endian::Little {
            assert x as u8 == (self >> 8) as u8 && (x >> 8) as u8 == self as u8 by {};
        }
        unsafe ptr::write_unaligned::<u16>(b.as_mut_ptr() + off, x);
    }
}

extend u32 as EndianScalar {
    pub const fn swap_bytes(self: u32) u32 {
        return self << 24 | (self & 0xFF00) << 8 | self >> 8 & 0xFF00 | self >> 24;
    }

    pub spec fn le_bytes(self: u32) Seq<u8> {
        return le_u32(self);
    }

    pub spec fn be_bytes(self: u32) Seq<u8> {
        return be_u32(self);
    }

    @always_inline
    pub const fn write_le_bytes(self: u32, b: []mut u8, off: usize) {
        let x = if ENDIAN == Endian::Big {
            self.swap_bytes()
        } else {
            self
        };
        if ENDIAN == Endian::Big {
            assert x as u8 == (self >> 24) as u8 && (x >> 8) as u8 == (self >> 16) as u8 && (x >> 16) as u8 == (self >> 8) as u8 && (x >> 24) as u8 == self as u8 by {};
        }
        unsafe ptr::write_unaligned::<u32>(b.as_mut_ptr() + off, x);
    }

    @always_inline
    pub const fn write_be_bytes(self: u32, b: []mut u8, off: usize) {
        let x = if ENDIAN == Endian::Little {
            self.swap_bytes()
        } else {
            self
        };
        if ENDIAN == Endian::Little {
            assert x as u8 == (self >> 24) as u8 && (x >> 8) as u8 == (self >> 16) as u8 && (x >> 16) as u8 == (self >> 8) as u8 && (x >> 24) as u8 == self as u8 by {};
        }
        unsafe ptr::write_unaligned::<u32>(b.as_mut_ptr() + off, x);
    }
}

extend u64 as EndianScalar {
    pub const fn swap_bytes(self: u64) u64 {
        let mut v = self << 32 | self >> 32;
        v = (v & 0x0000FFFF0000FFFF) << 16 | v >> 16 & 0x0000FFFF0000FFFF;
        return (v & 0x00FF00FF00FF00FF) << 8 | v >> 8 & 0x00FF00FF00FF00FF;
    }

    pub spec fn le_bytes(self: u64) Seq<u8> {
        return le_u64(self);
    }

    pub spec fn be_bytes(self: u64) Seq<u8> {
        return be_u64(self);
    }

    @always_inline
    pub const fn write_le_bytes(self: u64, b: []mut u8, off: usize) {
        let x = if ENDIAN == Endian::Big {
            self.swap_bytes()
        } else {
            self
        };
        if ENDIAN == Endian::Big {
            assert x as u8 == (self >> 56) as u8 && (x >> 8) as u8 == (self >> 48) as u8 && (x >> 16) as u8 == (self >> 40) as u8 && (x >> 24) as u8 == (self >> 32) as u8 && (x >> 32) as u8 == (self >> 24) as u8 && (x >> 40) as u8 == (self >> 16) as u8 && (x >> 48) as u8 == (self >> 8) as u8 && (x >> 56) as u8 == self as u8 by {};
        }
        unsafe ptr::write_unaligned::<u64>(b.as_mut_ptr() + off, x);
    }

    @always_inline
    pub const fn write_be_bytes(self: u64, b: []mut u8, off: usize) {
        let x = if ENDIAN == Endian::Little {
            self.swap_bytes()
        } else {
            self
        };
        if ENDIAN == Endian::Little {
            assert x as u8 == (self >> 56) as u8 && (x >> 8) as u8 == (self >> 48) as u8 && (x >> 16) as u8 == (self >> 40) as u8 && (x >> 24) as u8 == (self >> 32) as u8 && (x >> 32) as u8 == (self >> 24) as u8 && (x >> 40) as u8 == (self >> 16) as u8 && (x >> 48) as u8 == (self >> 8) as u8 && (x >> 56) as u8 == self as u8 by {};
        }
        unsafe ptr::write_unaligned::<u64>(b.as_mut_ptr() + off, x);
    }
}

extend usize as EndianScalar {
    pub const fn swap_bytes(self: usize) usize {
        if POINTER_WIDTH == 64 {
            return (self as u64).swap_bytes() as usize;
        }
        return (self as u32).swap_bytes() as usize;
    }

    pub spec fn le_bytes(self: usize) Seq<u8> {
        return if POINTER_WIDTH == 64 {
            le_u64(self as u64)
        } else {
            le_u32(self as u32)
        };
    }

    pub spec fn be_bytes(self: usize) Seq<u8> {
        return if POINTER_WIDTH == 64 {
            be_u64(self as u64)
        } else {
            be_u32(self as u32)
        };
    }

    @always_inline
    pub const fn write_le_bytes(self: usize, b: []mut u8, off: usize) {
        if POINTER_WIDTH == 64 {
            (self as u64).write_le_bytes(b, off);
        } else {
            (self as u32).write_le_bytes(b, off);
        }
    }

    @always_inline
    pub const fn write_be_bytes(self: usize, b: []mut u8, off: usize) {
        if POINTER_WIDTH == 64 {
            (self as u64).write_be_bytes(b, off);
        } else {
            (self as u32).write_be_bytes(b, off);
        }
    }
}

extend i8 as EndianScalar {
    pub const fn swap_bytes(self: i8) i8 {
        return self;
    }

    pub spec fn le_bytes(self: i8) Seq<u8> {
        return (self as u8).le_bytes();
    }

    pub spec fn be_bytes(self: i8) Seq<u8> {
        return (self as u8).be_bytes();
    }

    @always_inline
    pub const fn write_le_bytes(self: i8, b: []mut u8, off: usize) {
        (self as u8).write_le_bytes(b, off);
    }

    @always_inline
    pub const fn write_be_bytes(self: i8, b: []mut u8, off: usize) {
        (self as u8).write_be_bytes(b, off);
    }
}

extend i16 as EndianScalar {
    pub const fn swap_bytes(self: i16) i16 {
        return (self as u16).swap_bytes() as i16;
    }

    pub spec fn le_bytes(self: i16) Seq<u8> {
        return le_u16(self as u16);
    }

    pub spec fn be_bytes(self: i16) Seq<u8> {
        return be_u16(self as u16);
    }

    @always_inline
    pub const fn write_le_bytes(self: i16, b: []mut u8, off: usize) {
        (self as u16).write_le_bytes(b, off);
    }

    @always_inline
    pub const fn write_be_bytes(self: i16, b: []mut u8, off: usize) {
        (self as u16).write_be_bytes(b, off);
    }
}

extend i32 as EndianScalar {
    pub const fn swap_bytes(self: i32) i32 {
        return (self as u32).swap_bytes() as i32;
    }

    pub spec fn le_bytes(self: i32) Seq<u8> {
        return le_u32(self as u32);
    }

    pub spec fn be_bytes(self: i32) Seq<u8> {
        return be_u32(self as u32);
    }

    @always_inline
    pub const fn write_le_bytes(self: i32, b: []mut u8, off: usize) {
        (self as u32).write_le_bytes(b, off);
    }

    @always_inline
    pub const fn write_be_bytes(self: i32, b: []mut u8, off: usize) {
        (self as u32).write_be_bytes(b, off);
    }
}

extend i64 as EndianScalar {
    pub const fn swap_bytes(self: i64) i64 {
        return (self as u64).swap_bytes() as i64;
    }

    pub spec fn le_bytes(self: i64) Seq<u8> {
        return le_u64(self as u64);
    }

    pub spec fn be_bytes(self: i64) Seq<u8> {
        return be_u64(self as u64);
    }

    @always_inline
    pub const fn write_le_bytes(self: i64, b: []mut u8, off: usize) {
        (self as u64).write_le_bytes(b, off);
    }

    @always_inline
    pub const fn write_be_bytes(self: i64, b: []mut u8, off: usize) {
        (self as u64).write_be_bytes(b, off);
    }
}

extend isize as EndianScalar {
    pub const fn swap_bytes(self: isize) isize {
        return (self as usize).swap_bytes() as isize;
    }

    pub spec fn le_bytes(self: isize) Seq<u8> {
        return (self as usize).le_bytes();
    }

    pub spec fn be_bytes(self: isize) Seq<u8> {
        return (self as usize).be_bytes();
    }

    @always_inline
    pub const fn write_le_bytes(self: isize, b: []mut u8, off: usize) {
        (self as usize).write_le_bytes(b, off);
    }

    @always_inline
    pub const fn write_be_bytes(self: isize, b: []mut u8, off: usize) {
        (self as usize).write_be_bytes(b, off);
    }
}

// A float swaps as its bits: no float operation runs, so a NaN keeps its payload.
extend f32 as EndianScalar {
    pub const fn swap_bytes(self: f32) f32 {
        return f32::from_bits(self.to_bits().swap_bytes());
    }

    pub spec fn le_bytes(self: f32) Seq<u8> {
        return le_u32(self.to_bits());
    }

    pub spec fn be_bytes(self: f32) Seq<u8> {
        return be_u32(self.to_bits());
    }

    @always_inline
    pub const fn write_le_bytes(self: f32, b: []mut u8, off: usize) {
        self.to_bits().write_le_bytes(b, off);
    }

    @always_inline
    pub const fn write_be_bytes(self: f32, b: []mut u8, off: usize) {
        self.to_bits().write_be_bytes(b, off);
    }
}

extend f64 as EndianScalar {
    pub const fn swap_bytes(self: f64) f64 {
        return f64::from_bits(self.to_bits().swap_bytes());
    }

    pub spec fn le_bytes(self: f64) Seq<u8> {
        return le_u64(self.to_bits());
    }

    pub spec fn be_bytes(self: f64) Seq<u8> {
        return be_u64(self.to_bits());
    }

    @always_inline
    pub const fn write_le_bytes(self: f64, b: []mut u8, off: usize) {
        self.to_bits().write_le_bytes(b, off);
    }

    @always_inline
    pub const fn write_be_bytes(self: f64, b: []mut u8, off: usize) {
        self.to_bits().write_be_bytes(b, off);
    }
}
