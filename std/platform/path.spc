// Native OS path conversions and predicates: path separators, absoluteness checks, and
// NUL-terminated OS path buffers (UTF-8 bytes on POSIX/WASI, UTF-16 code units on Windows).
// Short paths (< 512 native units) stay inline with zero heap allocation.

import std::text::utf16;

/// Native path separator character printed on Windows (`'\\'`).
@platform(windows)
pub const SEPARATOR: u8 = b'\\';
/// Native path separator character printed on POSIX and WASI (`'/'`).
@platform(!windows)
pub const SEPARATOR: u8 = b'/';

/// Native path code unit (`u16` UTF-16 on Windows).
@platform(windows)
pub type NativeUnit = u16;
/// Native path code unit (`u8` byte on POSIX and WASI).
@platform(!windows)
pub type NativeUnit = u8;

const INLINE_UNITS: usize = 512;

/// NUL-terminated OS path buffer keeping paths under 512 units inline without heap allocation.
pub struct NativePath {
    inline: [NativeUnit; INLINE_UNITS],
    heap: Vector<NativeUnit>,
}

/// Returns whether byte `b` is a path separator (`'/'`, plus `'\\'` on Windows).
pub const fn is_separator(b: u8) bool {
    if PLATFORM == Platform::Windows {
        return b == b'/' || b == b'\\';
    }
    return b == b'/';
}

/// Returns whether `p` is an absolute path (leading `'/'` on POSIX; drive or UNC prefix on Windows).
pub const fn is_absolute(p: str) bool {
    if PLATFORM == Platform::Windows {
        if p.len() >= 3 && p.byte_at(1) == b':' && is_separator(p.byte_at(2)) {
            let d = p.byte_at(0) | 0x20;
            return d >= b'a' && d <= b'z';
        }
        return p.len() >= 2 && is_separator(p.byte_at(0)) && is_separator(p.byte_at(1));
    }
    return p.len() >= 1 && p.byte_at(0) == b'/';
}

/// Encodes `p` into a NUL-terminated [`NativePath`], tagging validation errors with `op`.
///
/// Errors: Returns `InvalidInput` if `p` contains a NUL byte or (on Windows) ill-formed UTF-8.
pub fn native(p: str, op: IoOp) Result<NativePath, IoError> {
    if p.find_byte(0) >= 0 {
        return Err(IoError::new(IoErrorKind::InvalidInput, op));
    }
    let mut np = NativePath::empty();
    if !np.fill(p) {
        return Err(IoError::new(IoErrorKind::InvalidInput, op));
    }
    return Ok(np);
}

/// Appends UTF-16 `units` encoded as UTF-8 to `out`, normalizing `'\\'` to `'/'` when `slashes` is true.
///
/// Errors: Returns `InvalidData` for `op` if `units` contains an unpaired surrogate.
@platform(windows)
pub fn push_wide(out: &mut String, units: []u16, slashes: bool, op: IoOp) Result<Unit, IoError> {
    let start = out.len();
    if utf16::decode(units, out).is_err() {
        return Err(IoError::new(IoErrorKind::InvalidData, op));
    }
    if slashes {
        for i in start..out.len() {
            if out.byte(i) == b'\\' {
                out.set_byte(i, b'/');
            }
        }
    }
    return Ok(Unit {});
}

/// Returns a slice of UTF-16 code units from NUL-terminated `p` excluding the terminating NUL.
///
/// Safety: `p` must point to a valid NUL-terminated UTF-16 array that outlives `'a`.
@platform(windows)
pub unsafe fn wide_view<'a>(p: *const u16) []'a u16 {
    let mut n: usize = 0;
    while p[n] != 0 {
        n += 1;
    }
    return Slice::<u16> { ptr: p, len: n };
}

extend NativePath {
    fn empty() NativePath {
        return NativePath { inline: [0; INLINE_UNITS], heap: Vector::<NativeUnit>::new() };
    }
    /// Returns the NUL-terminated byte pointer valid for the lifetime of `self`.
    @platform(!windows)
    pub const fn ptr(self: &NativePath) *const char {
        if self.heap.len() != 0 {
            return self.heap.as_ptr() as *const char;
        }
        return ((&self.inline[0]) as *const u8) as *const char;
    }
    /// Returns the NUL-terminated UTF-16 pointer valid for the lifetime of `self`.
    @platform(windows)
    pub fn ptr(self: &NativePath) *const u16 {
        if self.heap.len() != 0 {
            return self.heap.as_ptr();
        }
        return &self.inline[0];
    }
    /// Returns a mutable NUL-terminated UTF-16 pointer (e.g., for in-place `CreateProcessW` args).
    @platform(windows)
    pub fn ptr_mut(self: &mut NativePath) *mut u16 {
        if self.heap.len() != 0 {
            return self.heap.as_mut_ptr();
        }
        return &mut self.inline[0];
    }

    @platform(!windows)
    fn fill(self: &mut NativePath, p: str) bool {
        if p.len() < INLINE_UNITS {
            for i in 0..p.len() {
                self.inline[i] = p.byte_at(i);
            }
            return true;
        }
        self.heap.reserve(p.len() + 1);
        for i in 0..p.len() {
            self.heap.push(p.byte_at(i));
        }
        self.heap.push(0);
        return true;
    }
    @platform(windows)
    fn fill(self: &mut NativePath, p: str) bool {
        if p.len() < INLINE_UNITS {
            return utf16::encode_into(p, self.inline).is_ok();
        }
        if utf16::encode(p, &mut self.heap).is_err() {
            return false;
        }
        self.heap.push(0);
        return true;
    }
}
