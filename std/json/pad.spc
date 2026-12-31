// 64-byte-padded input buffer for unguarded SIMD and zero-sentinel JSON parsing (`PaddedBuf`).
// Guarantees at least `JSON_PADDING` (64) readable `0x00` bytes immediately after `len`,
// allowing branchless 16/32/64-byte vector loads and zero-sentinel scalar parsing without
// per-byte tail bounds checks (0x00 is illegal anywhere in RFC 8259 JSON).
import std::mem::ptr;
import std::spec::seq as *;

extern "C" {
    fn memcpy(dst: *mut void, src: *const void, n: usize) *mut void;
    fn memset(dst: *mut void, value: i32, n: usize) *mut void;
}

/// Minimum readable trailing zero bytes required after the logical payload for SIMD parsing.
pub const JSON_PADDING: usize = 64;

/// Owned byte buffer guaranteeing at least [`JSON_PADDING`] trailing `0x00` sentinel bytes
/// immediately past `len()` (`as_ptr()[len() .. len() + JSON_PADDING] == 0x00`), preserved across
/// all mutating operations including shrinking or reusing a larger allocation.
pub struct PaddedBuf
    invariant self.buf.view().len() >= self.len as int + JSON_PADDING as int
    invariant self.len as int <= isize::MAX as int - JSON_PADDING as int
{
    buf: Vector<u8>,
    len: usize,
}

extend PaddedBuf {
    /// Prover model of the logical payload bytes (excluding trailing zero padding).
    pub spec fn logical_len(self: &Self) int {
        return self.len as int;
    }

    /// Prover model of the backing buffer's allocated readable length (payload + padding).
    pub spec fn backing_len(self: &Self) int {
        return self.buf.view().len();
    }

    /// Construct an empty padded buffer with 64 zero padding bytes ready for reuse.
    pub fn new() PaddedBuf
        ensures |r| r.logical_len() == 0 && r.backing_len() >= JSON_PADDING as int
    {
        let mut buf = Vector::<u8>::with_capacity(JSON_PADDING);
        let mut i: usize = 0;
        while i < JSON_PADDING
            invariant i <= JSON_PADDING && buf.view().len() == i as int
            decreases JSON_PADDING - i
        {
            buf.push(0u8);
            i += 1;
        }
        return PaddedBuf { buf: buf, len: 0 };
    }

    /// Construct a padded buffer pre-sized for `cap` logical payload bytes plus [`JSON_PADDING`].
    ///
    /// Panics: `cap > isize::MAX - JSON_PADDING`.
    pub fn with_capacity(cap: usize) PaddedBuf
        panics if cap as int > isize::MAX as int - JSON_PADDING as int
        ensures |r| r.logical_len() == 0 && r.backing_len() >= JSON_PADDING as int
    {
        assert(cap <= isize::MAX as usize - JSON_PADDING, "PaddedBuf: capacity overflow");
        let mut buf = Vector::<u8>::with_capacity(cap + JSON_PADDING);
        let mut i: usize = 0;
        while i < JSON_PADDING
            invariant i <= JSON_PADDING && buf.view().len() == i as int
            decreases JSON_PADDING - i
        {
            buf.push(0u8);
            i += 1;
        }
        return PaddedBuf { buf: buf, len: 0 };
    }

    /// Copy UTF-8 `s` into a new [`PaddedBuf`] with 64 trailing zero bytes.
    ///
    /// Panics: `s.len() > isize::MAX - JSON_PADDING`.
    pub fn from_str(s: str) PaddedBuf
        panics if s.len() as int > isize::MAX as int - JSON_PADDING as int
        ensures |r| r.logical_len() == s.len() as int
    {
        let mut p = PaddedBuf::with_capacity(s.len());
        p.set_bytes(unsafe Slice::<u8> { ptr: s.ptr(), len: s.len() });
        return p;
    }

    /// Copy raw bytes `data` into a new [`PaddedBuf`] with 64 trailing zero bytes.
    ///
    /// Panics: `data.len() > isize::MAX - JSON_PADDING`.
    pub fn from_bytes(data: []u8) PaddedBuf
        panics if data.len() as int > isize::MAX as int - JSON_PADDING as int
        ensures |r| r.logical_len() == data.len() as int
    {
        let mut p = PaddedBuf::with_capacity(data.len());
        p.set_bytes(data);
        return p;
    }

    /// Replace the contents with `s`, reusing existing heap capacity when large enough and
    /// always zero-filling [`JSON_PADDING`] trailing sentinel bytes past `s.len()`.
    ///
    /// Panics: `s.len() > isize::MAX - JSON_PADDING`.
    pub fn set_str(self: &mut Self, s: str)
        panics if s.len() as int > isize::MAX as int - JSON_PADDING as int
        ensures self.logical_len() == s.len() as int
    {
        self.set_bytes(unsafe Slice::<u8> { ptr: s.ptr(), len: s.len() });
    }

    /// Replace the contents with `data`, reusing existing heap capacity and always zero-filling
    /// [`JSON_PADDING`] trailing `0x00` sentinel bytes past `data.len()` (even when shrinking).
    ///
    /// Panics: `data.len() > isize::MAX - JSON_PADDING`.
    pub fn set_bytes(self: &mut Self, data: []u8)
        panics if data.len() as int > isize::MAX as int - JSON_PADDING as int
        ensures self.logical_len() == data.len() as int
        ensures self.backing_len() >= data.len() as int + JSON_PADDING as int
    {
        let n = data.len();
        assert(n <= isize::MAX as usize - JSON_PADDING, "PaddedBuf: input exceeds maximum padded length");
        let need = n + JSON_PADDING;
        if self.buf.len() < need {
            self.buf.resize_default(need);
        }
        if n > 0 {
            unsafe memcpy(self.buf.as_mut_ptr(), data.ptr, n);
        }
        unsafe memset(self.buf.as_mut_ptr() + n, 0, JSON_PADDING);
        self.len = n;
    }

    /// Logical byte length excluding trailing padding.
    @always_inline
    pub const fn len(self: &Self) usize
        ensures |r| r as int == self.logical_len() && r as int <= isize::MAX as int - JSON_PADDING as int
    {
        return self.len;
    }

    /// Return `true` if logical length is zero.
    @always_inline
    pub const fn is_empty(self: &Self) bool
        ensures |r| r == (self.logical_len() == 0)
    {
        return self.len == 0;
    }

    /// Pointer to the first byte; at least `len() + JSON_PADDING` bytes are readable.
    @always_inline
    @trusted
    pub const fn as_ptr(self: &Self) *const u8
        ensures |r| r != null
    {
        return self.buf.as_ptr();
    }

    /// Borrow the logical payload as a byte slice (excluding padding).
    @always_inline
    pub const fn as_bytes(self: &Self) []u8
        ensures |r| r.len() as int == self.logical_len()
    {
        return unsafe Slice::<u8> { ptr: self.as_ptr(), len: self.len };
    }

    /// Borrow the logical payload as a `str` (caller guarantees valid UTF-8, or validate first).
    @always_inline
    @trusted
    pub unsafe const fn as_str_unchecked(self: &Self) str
        ensures |r| r.len() as int == self.logical_len()
    {
        return str::from_raw(self.buf.as_ptr(), self.len);
    }

    /// Clear logical length to zero while preserving capacity.
    pub const fn clear(self: &mut Self)
        ensures self.logical_len() == 0 && self.backing_len() >= JSON_PADDING as int
    {
        self.len = 0;
        unsafe memset(self.buf.as_mut_ptr(), 0, JSON_PADDING);
    }
}

extend PaddedBuf as Default {
    pub fn default() PaddedBuf
        ensures |r| r.logical_len() == 0
    {
        return PaddedBuf::new();
    }
}

/// Borrowed view of a buffer guaranteed to have at least [`JSON_PADDING`] readable `0x00`
/// sentinel bytes immediately past `len` (`ptr[len .. len + JSON_PADDING] == 0x00`).
@derive(Copy)
pub struct PaddedSlice<'a>
    invariant self.ptr != null && self.len as int <= isize::MAX as int - JSON_PADDING as int
{
    pub(read) ptr: *const u8,
    pub(read) len: usize,
    _phantom: &'a u8,
}

extend<'a> PaddedSlice<'a> {
    /// Borrow a [`PaddedBuf`] as a [`PaddedSlice`].
    @always_inline
    pub const fn from_buf(b: &'a PaddedBuf) PaddedSlice<'a>
        ensures |r| r.ptr != null && r.len as int == b.logical_len()
    {
        let p = b.as_ptr();
        return PaddedSlice::<'a> { ptr: p, len: b.len(), _phantom: unsafe &*p };
    }

    /// Construct from raw pointer + logical length; caller guarantees `len + JSON_PADDING`
    /// readable bytes with `p[len .. len + JSON_PADDING]` all equal to `0x00`.
    ///
    /// Panics: `p == null` or `len > isize::MAX - JSON_PADDING`.
    @always_inline
    pub unsafe const fn from_raw(p: *const u8, len: usize) PaddedSlice<'a>
        panics if p == null || len as int > isize::MAX as int - JSON_PADDING as int
        ensures |r| r.ptr == p && r.len == len
    {
        if p == null || len > isize::MAX as usize - JSON_PADDING {
            panic("PaddedSlice::from_raw: invalid pointer or length");
        }
        return PaddedSlice::<'a> { ptr: p, len: len, _phantom: &*p };
    }

    @always_inline
    pub const fn as_bytes(self: &Self) []u8
        ensures |r| r.len() == self.len
    {
        return unsafe Slice::<u8> { ptr: self.ptr, len: self.len };
    }
}

/// Unaligned 16-byte SIMD load from a non-null padded pointer (`>= 16` readable bytes).
@always_inline
pub unsafe const fn load_u8x16(p: *const u8) u8x16
    requires p != null
{
    return load_unaligned::<u8, 16>(p);
}

/// Unaligned 32-byte SIMD load from a non-null padded pointer (`>= 32` readable bytes).
@always_inline
pub unsafe const fn load_u8x32(p: *const u8) u8x32
    requires p != null
{
    return load_unaligned::<u8, 32>(p);
}

/// Unaligned 64-byte SIMD load from a non-null padded pointer (`>= 64` readable bytes).
@always_inline
pub unsafe const fn load_u8x64(p: *const u8) u8x64
    requires p != null
{
    return load_unaligned::<u8, 64>(p);
}

/// Unaligned 8-byte scalar load from a non-null padded pointer (`>= 8` readable bytes).
@always_inline
pub unsafe const fn load_u64(p: *const u8) u64
    requires p != null
{
    return ptr::read_unaligned::<u64>(p);
}
