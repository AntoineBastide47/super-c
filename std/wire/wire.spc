// Reflection-derived serialization for RFC 8259 JSON and a compact little-endian binary format.
// Structs, tuples, and enums derive `Encode` via `@derive(Encode)` or `extend T as Encode {}`;
// structs, tuples, and unit enums derive `Decode` (payload enums implement `Decode` manually).
// Supports `@reflect(rename = "...")`, `@reflect(skip)`, and `@reflect(default)`. Compile-time
// rejects `Secret<T>`, raw pointers, function pointers, and unions anywhere in the type graph.
import std::collections::btree;
import std::collections::small_map as smap;
import std::json::num as jnum;
import std::json::stage1 as s1;
import std::json::value as jval;
import std::mem::endian;
import std::mem::ptr;

extern "C" {
    fn memcmp(a: *const void, b: *const void, n: usize) i32;
}

/// Maximum container nesting depth accepted by [`JsonReader`] and [`BinReader`] before [`WireErrorKind::DepthLimit`].
pub const MAX_DEPTH: u32 = 64;

const MAX_STRUCT_FIELDS: usize = 256;

/// Category of a JSON or binary wire decoding failure.
@derive(Copy, Eq, Format)
pub enum WireErrorKind {
    UnexpectedEof, /// input ended before completing the expected value
    InvalidSyntax, /// malformed byte or control character in input
    UnexpectedToken, /// delimiter or literal did not match expected grammar
    InvalidNumber, /// malformed or out-of-range numeric literal
    InvalidEscape, /// invalid backslash escape or unpaired `\u` surrogate
    InvalidUtf8, /// binary string payload was not valid UTF-8
    MissingField, /// required struct field was absent from JSON object
    UnknownVariant, /// enum name or discriminant index did not match any variant
    TrailingData, /// unread non-whitespace bytes remained after top-level value
    TypeMismatch, /// wire token kind did not match target type
    DepthLimit, /// nesting exceeded [`MAX_DEPTH`]
    IntegerOverflow, /// decoded integer fell outside target integer type range
}

/// Wire decoding error carrying the failure category and 0-based byte offset.
@derive(Copy, Eq, Format)
pub struct WireError {
    pub kind: WireErrorKind, /// category of decoding failure
    pub offset: usize, /// byte offset in the input where the error was detected
}

extend WireError {
    /// Construct a [`WireError`] with `kind` at byte `offset`.
    pub const fn new(kind: WireErrorKind, offset: usize) WireError {
        return WireError { kind: kind, offset: offset };
    }
}

const fn check_wire_safe<T>() {
    static_assert(Reflect::type_info::<T>().kind != TypeTag::Pointer, "raw pointers cannot be encoded or decoded via std::wire");
    static_assert(Reflect::type_info::<T>().kind != TypeTag::Function, "function pointers cannot be encoded or decoded via std::wire");
    static_assert(Reflect::type_info::<T>().kind != TypeTag::Union, "unions cannot derive std::wire codecs; implement Encode/Decode manually");
    static_assert(Reflect::type_info::<T>().name != "Secret", "Secret<T> cannot be encoded or decoded via std::wire; declassify explicitly");
}

const fn enum_has_payload<T>() bool {
    let ti = Reflect::type_info::<T>();
    for i in 0..ti.variants.len {
        if ti.variants.get(i).payload > 0 {
            return true;
        }
    }
    return false;
}

const fn parse_hex_nibble(b: u8) i32 {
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

/// Direct-write UTF-8 JSON encoder writing straight into `self.buf`'s heap storage with zero
/// intermediate staging copies. Keeps cached raw cursor `(out_ptr, out_len, out_cap)` synced on
/// `flush()`, `reserve()`, `into_string()`, and growth; `self.buf` owns the heap allocation so
/// early drops and panics remain leak-free.
pub struct JsonWriter {
    pub buf: String, /// accumulated UTF-8 JSON output buffer
    out_ptr: *mut u8,
    out_len: usize,
    out_cap: usize,
    indent: u16,
    depth: u16,
    pretty: bool,
    pending_nl: bool,
}

extend JsonWriter {
    /// Create an empty compact [`JsonWriter`].
    pub fn new() JsonWriter {
        return JsonWriter {
            buf: String::new(),
            out_ptr: null,
            out_len: 0,
            out_cap: 0,
            indent: 0u16,
            depth: 0u16,
            pretty: false,
            pending_nl: false,
        };
    }

    /// Create an empty single-pass pretty-printing [`JsonWriter`] indented by `indent` spaces per level.
    pub fn new_pretty(indent: usize) JsonWriter {
        let ind = if indent > 256usize {
            256u16
        } else {
            indent as u16
        };
        return JsonWriter {
            buf: String::new(),
            out_ptr: null,
            out_len: 0,
            out_cap: 0,
            indent: ind,
            depth: 0u16,
            pretty: true,
            pending_nl: false,
        };
    }

    /// Wrap an existing `String` buffer in a compact [`JsonWriter`].
    pub const fn from_string(buf: String) JsonWriter {
        return JsonWriter {
            buf: buf,
            out_ptr: null,
            out_len: 0,
            out_cap: 0,
            indent: 0u16,
            depth: 0u16,
            pretty: false,
            pending_nl: false,
        };
    }

    /// Wrap an existing `String` buffer in a single-pass pretty-printing [`JsonWriter`].
    pub const fn from_string_pretty(buf: String, indent: usize) JsonWriter {
        let ind = if indent > 256usize {
            256u16
        } else {
            indent as u16
        };
        return JsonWriter {
            buf: buf,
            out_ptr: null,
            out_len: 0,
            out_cap: 0,
            indent: ind,
            depth: 0u16,
            pretty: true,
            pending_nl: false,
        };
    }

    @noinline
    fn emit_pending_nl(self: &mut Self) {
        self.pending_nl = false;
        let spaces = (self.depth as usize).wrapping_mul(self.indent as usize);
        let need = 1usize.wrapping_add(spaces);
        self.ensure_room(need);
        let pos = self.out_len;
        let p = self.out_ptr;
        unsafe *(p + pos) = b'\n';
        let mut i: usize = 0;
        let dst = unsafe (p + pos.wrapping_add(1));
        while i.wrapping_add(8) <= spaces {
            unsafe ptr::write_unaligned::<u64>(dst + i, 0x2020_2020_2020_2020u64);
            i = i.wrapping_add(8);
        }
        while i < spaces {
            unsafe *(dst + i) = b' ';
            i = i.wrapping_add(1);
        }
        self.out_len = pos.wrapping_add(need);
    }

    @noinline
    fn write_pretty_byte(self: &mut Self, b: u8) {
        if b == b'{' || b == b'[' {
            if self.pending_nl {
                self.emit_pending_nl();
            }
            self.ensure_room(1);
            let pos = self.out_len;
            unsafe *(self.out_ptr + pos) = b;
            self.out_len = pos.wrapping_add(1);
            self.depth = self.depth.wrapping_add(1u16);
            self.pending_nl = true;
            return;
        }
        if b == b'}' || b == b']' {
            if self.depth > 0u16 {
                self.depth = self.depth.wrapping_sub(1u16);
            }
            if self.pending_nl {
                self.pending_nl = false;
            } else {
                self.emit_pending_nl();
            }
            self.ensure_room(1);
            let pos = self.out_len;
            unsafe *(self.out_ptr + pos) = b;
            self.out_len = pos.wrapping_add(1);
            return;
        }
        if b == b',' {
            self.ensure_room(1);
            let pos = self.out_len;
            unsafe *(self.out_ptr + pos) = b',';
            self.out_len = pos.wrapping_add(1);
            self.pending_nl = true;
            return;
        }
        if b == b':' {
            self.ensure_room(2);
            let pos = self.out_len;
            unsafe ptr::write_unaligned::<u16>(self.out_ptr + pos, 0x203Au16);
            self.out_len = pos.wrapping_add(2);
            return;
        }
        self.ensure_room(1);
        let pos = self.out_len;
        unsafe *(self.out_ptr + pos) = b;
        self.out_len = pos.wrapping_add(1);
    }

    @always_inline
    const fn sync_len(self: &mut Self) {
        let cur_len = self.buf.len();
        let cap = self.buf.capacity();
        if self.out_len > cur_len && self.out_len <= cap {
            self.buf.advance_len(self.out_len - cur_len);
        }
    }

    @noinline
    const fn sync_buf(self: &mut Self) {
        if self.out_cap > 0 {
            self.sync_len();
            self.out_ptr = null;
            self.out_len = 0;
            self.out_cap = 0;
        }
    }

    @noinline
    fn grow_slow(self: &mut Self, need: usize) {
        if self.out_cap > 0 {
            self.sync_len();
        }
        // Guarantee heap storage (`capacity >= 64 > SSO_CAP`) so moving `JsonWriter` never
        // invalidates `out_ptr`.
        let min_add = if self.buf.capacity() < 64 && need < 256 {
            256
        } else {
            need
        };
        self.buf.reserve(min_add);
        self.out_ptr = self.buf.as_mut_ptr();
        self.out_len = self.buf.len();
        self.out_cap = self.buf.capacity();
    }

    /// Pre-reserve room for at least `additional` more JSON bytes directly in the output buffer.
    pub fn reserve(self: &mut Self, additional: usize) {
        if self.out_cap > 0 {
            self.sync_len();
        }
        let min_add = if self.buf.capacity() < 64 && additional < 256 {
            256
        } else {
            additional
        };
        self.buf.reserve(min_add);
        self.out_ptr = self.buf.as_mut_ptr();
        self.out_len = self.buf.len();
        self.out_cap = self.buf.capacity();
    }

    /// Sync direct-written bytes into `self.buf` so `self.buf` reflects the exact length.
    @always_inline
    pub const fn flush(self: &mut Self) {
        if self.out_cap > 0 {
            self.sync_buf();
        }
    }

    @always_inline
    fn ensure_room(self: &mut Self, need: usize) {
        if unlikely(self.out_len.wrapping_add(need) > self.out_cap) {
            self.grow_slow(need);
        }
    }

    /// Consume `self` and return the accumulated JSON `String`.
    pub fn into_string(self: Self) String {
        let mut s = self;
        s.flush();
        return replace(&mut s.buf, String::new());
    }

    /// Write JSON literal `null`.
    @always_inline
    pub fn write_null(self: &mut Self) {
        if unlikely(self.pending_nl) {
            self.emit_pending_nl();
        }
        self.ensure_room(4);
        let pos = self.out_len;
        unsafe ptr::write_unaligned::<u32>(self.out_ptr + pos, 0x6C6C756Eu32);
        self.out_len = pos.wrapping_add(4);
    }

    /// Write JSON boolean literal `true` or `false`.
    @always_inline
    pub fn write_bool(self: &mut Self, v: bool) {
        if unlikely(self.pending_nl) {
            self.emit_pending_nl();
        }
        self.ensure_room(5);
        let pos = self.out_len;
        let p = self.out_ptr;
        if v {
            unsafe ptr::write_unaligned::<u32>(p + pos, 0x65757274u32);
            self.out_len = pos.wrapping_add(4);
        } else {
            unsafe {
                ptr::write_unaligned::<u32>(p + pos, 0x736C6166u32);
                *(p + pos.wrapping_add(4)) = b'e';
            }
            self.out_len = pos.wrapping_add(5);
        }
    }

    /// Write signed 64-bit integer `v` as a JSON number directly into the output buffer.
    @always_inline
    pub fn write_i64(self: &mut Self, v: i64) {
        if unlikely(self.pending_nl) {
            self.emit_pending_nl();
        }
        self.ensure_room(24);
        let pos = self.out_len;
        let w = unsafe jnum::format_i64_to_ptr(v, self.out_ptr + pos);
        self.out_len = pos.wrapping_add(w);
    }

    /// Write unsigned 64-bit integer `v` as a JSON number directly into the output buffer.
    @always_inline
    pub fn write_u64(self: &mut Self, v: u64) {
        if unlikely(self.pending_nl) {
            self.emit_pending_nl();
        }
        self.ensure_room(24);
        let pos = self.out_len;
        let w = unsafe jnum::format_u64_to_ptr(v, self.out_ptr + pos);
        self.out_len = pos.wrapping_add(w);
    }

    /// Write finite `v` as exact shortest round-trip JSON via Dragonbox, or `null` for NaN/Infinity.
    @always_inline
    pub fn write_f64(self: &mut Self, v: f64) {
        if unlikely(self.pending_nl) {
            self.emit_pending_nl();
        }
        self.ensure_room(32);
        let pos = self.out_len;
        let w = unsafe jnum::format_f64_to_ptr(v, self.out_ptr + pos);
        self.out_len = pos.wrapping_add(w);
    }

    /// Write finite `v` as exact shortest round-trip `f32` JSON via Dragonbox, or `null` for NaN/Infinity.
    @always_inline
    pub fn write_f32(self: &mut Self, v: f32) {
        if unlikely(self.pending_nl) {
            self.emit_pending_nl();
        }
        self.ensure_room(32);
        let pos = self.out_len;
        let w = unsafe jnum::format_f32_to_ptr(v, self.out_ptr + pos);
        self.out_len = pos.wrapping_add(w);
    }

    /// Write pre-validated raw JSON bytes verbatim (e.g. a preserved `RawNumber` or JSON fragment).
    @always_inline
    pub fn write_raw_json(self: &mut Self, raw: str) {
        if unlikely(self.pending_nl) {
            self.emit_pending_nl();
        }
        let n = raw.len();
        if n == 0 {
            return;
        }
        self.ensure_room(n);
        let pos = self.out_len;
        unsafe ptr::copy_nonoverlapping(raw.ptr(), self.out_ptr + pos, n);
        self.out_len = pos.wrapping_add(n);
    }

    /// Write `s` as a quoted and RFC 8259-escaped JSON string using 8-byte SWAR scanning.
    @always_inline
    pub fn write_str(self: &mut Self, s: str) {
        if unlikely(self.pending_nl) {
            self.emit_pending_nl();
        }
        let sn = s.len();
        let sp = s.ptr();
        if likely(s1::find_string_special(sp, 0, sn) == sn) {
            self.ensure_room(sn.wrapping_add(2));
            let pos = self.out_len;
            let p = self.out_ptr;
            unsafe {
                *(p + pos) = b'"';
                if sn > 0 {
                    ptr::copy_nonoverlapping(sp, p + pos.wrapping_add(1), sn);
                }
                *(p + pos.wrapping_add(1).wrapping_add(sn)) = b'"';
            }
            self.out_len = pos.wrapping_add(sn).wrapping_add(2);
            return;
        }
        self.flush();
        s1::write_escaped_str(s, &mut self.buf);
    }

    /// Write a single structural JSON byte (`{`, `}`, `[`, `]`, `,`, `:`).
    @always_inline
    pub fn write_byte(self: &mut Self, b: u8) {
        if unlikely(self.pretty) {
            self.write_pretty_byte(b);
            return;
        }
        self.ensure_room(1);
        let pos = self.out_len;
        unsafe *(self.out_ptr + pos) = b;
        self.out_len = pos.wrapping_add(1);
    }

    /// Write `k` as a quoted JSON object key followed by `:`.
    @always_inline
    pub fn write_key(self: &mut Self, k: str) {
        self.write_str(k);
        self.write_byte(b':');
    }

    /// Write `{` followed by a pre-validated clean ASCII key `"k":` using minimal unaligned stores.
    @always_inline
    pub fn write_open_brace_key_clean(self: &mut Self, k: str) {
        if unlikely(self.pretty) {
            self.write_byte(b'{');
            self.write_key(k);
            return;
        }
        let kn = k.len();
        let kp = k.ptr();
        let need = kn.wrapping_add(4);
        if kn == 2 {
            self.ensure_room(8);
            let pos = self.out_len;
            let w0 = 0x227Bu64 | (unsafe ptr::read_unaligned::<u16>(kp)) as u64 << 16u64 | 0x3A22u64 << 32u64;
            unsafe ptr::write_unaligned::<u64>(self.out_ptr + pos, w0);
            self.out_len = pos.wrapping_add(6);
            return;
        }
        if kn == 3 {
            self.ensure_room(8);
            let pos = self.out_len;
            let w0 = 0x227Bu64 | (unsafe ptr::read_unaligned::<u16>(kp)) as u64 << 16u64 | (unsafe *(kp + 2)) as u64 << 32u64 | 0x3A22u64 << 40u64;
            unsafe ptr::write_unaligned::<u64>(self.out_ptr + pos, w0);
            self.out_len = pos.wrapping_add(7);
            return;
        }
        if kn == 4 {
            self.ensure_room(8);
            let pos = self.out_len;
            let w0 = 0x227Bu64 | (unsafe ptr::read_unaligned::<u32>(kp)) as u64 << 16u64 | 0x3A22u64 << 48u64;
            unsafe ptr::write_unaligned::<u64>(self.out_ptr + pos, w0);
            self.out_len = pos.wrapping_add(8);
            return;
        }
        if kn == 1 {
            self.ensure_room(8);
            let pos = self.out_len;
            let w0 = 0x227Bu64 | (unsafe *kp) as u64 << 16u64 | 0x3A22u64 << 24u64;
            unsafe ptr::write_unaligned::<u64>(self.out_ptr + pos, w0);
            self.out_len = pos.wrapping_add(5);
            return;
        }
        if kn == 5 {
            self.ensure_room(10);
            let pos = self.out_len;
            let w0 = 0x227Bu64 | (unsafe ptr::read_unaligned::<u32>(kp)) as u64 << 16u64 | (unsafe *(kp + 4)) as u64 << 48u64 | 0x22u64 << 56u64;
            unsafe {
                ptr::write_unaligned::<u64>(self.out_ptr + pos, w0);
                *(self.out_ptr + pos.wrapping_add(8)) = b':';
            }
            self.out_len = pos.wrapping_add(9);
            return;
        }
        if kn == 6 {
            self.ensure_room(10);
            let pos = self.out_len;
            let w0 = 0x227Bu64 | (unsafe ptr::read_unaligned::<u32>(kp)) as u64 << 16u64 | (unsafe ptr::read_unaligned::<
                u16
            >(kp + 4)) as u64 << 48u64;
            unsafe {
                ptr::write_unaligned::<u64>(self.out_ptr + pos, w0);
                ptr::write_unaligned::<u16>(self.out_ptr + pos.wrapping_add(8), 0x3A22u16);
            }
            self.out_len = pos.wrapping_add(10);
            return;
        }
        if kn == 7 {
            self.ensure_room(12);
            let pos = self.out_len;
            let w0 = 0x227Bu64 | (unsafe ptr::read_unaligned::<u32>(kp)) as u64 << 16u64 | (unsafe ptr::read_unaligned::<
                u16
            >(kp + 4)) as u64 << 48u64;
            let w1 = (unsafe ptr::read_unaligned::<u16>(kp + 5)) as u32 | 0x3A22u32 << 16u32;
            unsafe {
                ptr::write_unaligned::<u64>(self.out_ptr + pos, w0);
                ptr::write_unaligned::<u32>(self.out_ptr + pos.wrapping_add(7), w1);
            }
            self.out_len = pos.wrapping_add(11);
            return;
        }
        self.ensure_room(need);
        let pos = self.out_len;
        let p = self.out_ptr;
        unsafe {
            ptr::write_unaligned::<u16>(p + pos, 0x227Bu16);
            if kn > 0 {
                ptr::copy_nonoverlapping(kp, p + pos.wrapping_add(2), kn);
            }
            ptr::write_unaligned::<u16>(p + pos.wrapping_add(2).wrapping_add(kn), 0x3A22u16);
        }
        self.out_len = pos.wrapping_add(need);
    }

    /// Write a pre-validated clean ASCII key `"k":` directly into the output buffer using minimal
    /// unaligned stores.
    @always_inline
    pub fn write_key_clean(self: &mut Self, k: str) {
        if unlikely(self.pretty) {
            self.write_key(k);
            return;
        }
        let kn = k.len();
        let kp = k.ptr();
        let need = kn.wrapping_add(3);
        if kn == 2 {
            self.ensure_room(8);
            let pos = self.out_len;
            let w0 = 0x22u64 | (unsafe ptr::read_unaligned::<u16>(kp)) as u64 << 8u64 | 0x3A22u64 << 24u64;
            unsafe ptr::write_unaligned::<u64>(self.out_ptr + pos, w0);
            self.out_len = pos.wrapping_add(5);
            return;
        }
        if kn == 3 {
            self.ensure_room(8);
            let pos = self.out_len;
            let w0 = 0x22u64 | (unsafe ptr::read_unaligned::<u16>(kp)) as u64 << 8u64 | (unsafe *(kp + 2)) as u64 << 24u64 | 0x3A22u64 << 32u64;
            unsafe ptr::write_unaligned::<u64>(self.out_ptr + pos, w0);
            self.out_len = pos.wrapping_add(6);
            return;
        }
        if kn == 4 {
            self.ensure_room(8);
            let pos = self.out_len;
            let w0 = 0x22u64 | (unsafe ptr::read_unaligned::<u32>(kp)) as u64 << 8u64 | 0x3A22u64 << 40u64;
            unsafe ptr::write_unaligned::<u64>(self.out_ptr + pos, w0);
            self.out_len = pos.wrapping_add(7);
            return;
        }
        if kn == 5 {
            self.ensure_room(8);
            let pos = self.out_len;
            let w0 = 0x22u64 | (unsafe ptr::read_unaligned::<u32>(kp)) as u64 << 8u64 | (unsafe *(kp + 4)) as u64 << 40u64 | 0x3A22u64 << 48u64;
            unsafe ptr::write_unaligned::<u64>(self.out_ptr + pos, w0);
            self.out_len = pos.wrapping_add(8);
            return;
        }
        if kn == 1 {
            self.ensure_room(4);
            let pos = self.out_len;
            let w0 = 0x22u32 | (unsafe *kp) as u32 << 8u32 | 0x3A22u32 << 16u32;
            unsafe ptr::write_unaligned::<u32>(self.out_ptr + pos, w0);
            self.out_len = pos.wrapping_add(4);
            return;
        }
        self.ensure_room(need);
        let pos = self.out_len;
        let p = self.out_ptr;
        unsafe {
            *(p + pos) = b'"';
            if kn > 0 {
                ptr::copy_nonoverlapping(kp, p + pos.wrapping_add(1), kn);
            }
            ptr::write_unaligned::<u16>(p + pos.wrapping_add(1).wrapping_add(kn), 0x3A22u16);
        }
        self.out_len = pos.wrapping_add(need);
    }

    /// Write `,` followed by a pre-validated clean ASCII key `"k":` directly into the output buffer
    /// using minimal unaligned `u64`/`u32` stores.
    @always_inline
    pub fn write_comma_key_clean(self: &mut Self, k: str) {
        if unlikely(self.pretty) {
            self.write_byte(b',');
            self.write_key(k);
            return;
        }
        let kn = k.len();
        let kp = k.ptr();
        let need = kn.wrapping_add(4);
        if kn == 2 {
            self.ensure_room(8);
            let pos = self.out_len;
            let w0 = 0x222Cu64 | (unsafe ptr::read_unaligned::<u16>(kp)) as u64 << 16u64 | 0x3A22u64 << 32u64;
            unsafe ptr::write_unaligned::<u64>(self.out_ptr + pos, w0);
            self.out_len = pos.wrapping_add(6);
            return;
        }
        if kn == 3 {
            self.ensure_room(8);
            let pos = self.out_len;
            let w0 = 0x222Cu64 | (unsafe ptr::read_unaligned::<u16>(kp)) as u64 << 16u64 | (unsafe *(kp + 2)) as u64 << 32u64 | 0x3A22u64 << 40u64;
            unsafe ptr::write_unaligned::<u64>(self.out_ptr + pos, w0);
            self.out_len = pos.wrapping_add(7);
            return;
        }
        if kn == 4 {
            self.ensure_room(8);
            let pos = self.out_len;
            let w0 = 0x222Cu64 | (unsafe ptr::read_unaligned::<u32>(kp)) as u64 << 16u64 | 0x3A22u64 << 48u64;
            unsafe ptr::write_unaligned::<u64>(self.out_ptr + pos, w0);
            self.out_len = pos.wrapping_add(8);
            return;
        }
        if kn == 5 {
            self.ensure_room(10);
            let pos = self.out_len;
            let w0 = 0x222Cu64 | (unsafe ptr::read_unaligned::<u32>(kp)) as u64 << 16u64 | (unsafe *(kp + 4)) as u64 << 48u64 | 0x22u64 << 56u64;
            unsafe {
                ptr::write_unaligned::<u64>(self.out_ptr + pos, w0);
                *(self.out_ptr + pos.wrapping_add(8)) = b':';
            }
            self.out_len = pos.wrapping_add(9);
            return;
        }
        if kn == 6 {
            self.ensure_room(10);
            let pos = self.out_len;
            let w0 = 0x222Cu64 | (unsafe ptr::read_unaligned::<u32>(kp)) as u64 << 16u64 | (unsafe ptr::read_unaligned::<
                u16
            >(kp + 4)) as u64 << 48u64;
            unsafe {
                ptr::write_unaligned::<u64>(self.out_ptr + pos, w0);
                ptr::write_unaligned::<u16>(self.out_ptr + pos.wrapping_add(8), 0x3A22u16);
            }
            self.out_len = pos.wrapping_add(10);
            return;
        }
        if kn == 7 {
            self.ensure_room(12);
            let pos = self.out_len;
            let w0 = 0x222Cu64 | (unsafe ptr::read_unaligned::<u32>(kp)) as u64 << 16u64 | (unsafe ptr::read_unaligned::<
                u16
            >(kp + 4)) as u64 << 48u64;
            let w1 = (unsafe ptr::read_unaligned::<u16>(kp + 5)) as u32 | 0x3A22u32 << 16u32;
            unsafe {
                ptr::write_unaligned::<u64>(self.out_ptr + pos, w0);
                ptr::write_unaligned::<u32>(self.out_ptr + pos.wrapping_add(7), w1);
            }
            self.out_len = pos.wrapping_add(11);
            return;
        }
        if kn == 8 {
            self.ensure_room(12);
            let pos = self.out_len;
            let w0 = 0x222Cu64 | (unsafe ptr::read_unaligned::<u32>(kp)) as u64 << 16u64 | (unsafe ptr::read_unaligned::<
                u16
            >(kp + 4)) as u64 << 48u64;
            let w1 = (unsafe ptr::read_unaligned::<u16>(kp + 6)) as u32 | 0x3A22u32 << 16u32;
            unsafe {
                ptr::write_unaligned::<u64>(self.out_ptr + pos, w0);
                ptr::write_unaligned::<u32>(self.out_ptr + pos.wrapping_add(8), w1);
            }
            self.out_len = pos.wrapping_add(12);
            return;
        }
        if kn == 1 {
            self.ensure_room(8);
            let pos = self.out_len;
            let w0 = 0x222Cu64 | (unsafe *kp) as u64 << 16u64 | 0x3A22u64 << 24u64;
            unsafe ptr::write_unaligned::<u64>(self.out_ptr + pos, w0);
            self.out_len = pos.wrapping_add(5);
            return;
        }
        if kn >= 9 && kn <= 12 {
            self.ensure_room(16);
            let pos = self.out_len;
            let w0 = 0x222Cu64 | (unsafe ptr::read_unaligned::<u32>(kp)) as u64 << 16u64 | (unsafe ptr::read_unaligned::<
                u16
            >(kp + 4)) as u64 << 48u64;
            let k_off = kn.wrapping_sub(6);
            let w1 = (unsafe ptr::read_unaligned::<u32>(kp + k_off)) as u64 | (unsafe ptr::read_unaligned::<u16>(
                kp + k_off.wrapping_add(4),
            )) as u64 << 32u64 | 0x3A22u64 << 48u64;
            unsafe {
                ptr::write_unaligned::<u64>(self.out_ptr + pos, w0);
                ptr::write_unaligned::<u64>(self.out_ptr + pos.wrapping_add(kn.wrapping_sub(4)), w1);
            }
            self.out_len = pos.wrapping_add(need);
            return;
        }
        self.ensure_room(need);
        let pos = self.out_len;
        let p = self.out_ptr;
        unsafe {
            ptr::write_unaligned::<u16>(p + pos, 0x222Cu16);
            if kn > 0 {
                ptr::copy_nonoverlapping(kp, p + pos.wrapping_add(2), kn);
            }
            ptr::write_unaligned::<u16>(p + pos.wrapping_add(2).wrapping_add(kn), 0x3A22u16);
        }
        self.out_len = pos.wrapping_add(need);
    }
}

/// Zero-copy streaming RFC 8259 JSON parser over a borrowed UTF-8 `str`.
pub struct JsonReader<'a> {
    src: str<'a>,
    pos: usize,
    depth: u32,
}

extend<'a> JsonReader<'a> {
    /// Construct a [`JsonReader`] positioned at byte `0` of `src`.
    pub const fn new(src: str<'a>) JsonReader<'a> {
        return JsonReader { src: src, pos: 0, depth: 0 };
    }

    /// Return the current byte offset into the input slice.
    @always_inline
    pub const fn offset(self: &Self) usize {
        return self.pos;
    }

    /// Update the current byte offset (clamped by caller to `self.source().len()`).
    @always_inline
    pub const fn set_offset(self: &mut Self, pos: usize) {
        self.pos = pos;
    }

    /// Return the underlying borrowed JSON source slice.
    pub const fn source(self: &Self) str<'a> {
        return self.src;
    }

    /// Advance past any ASCII JSON whitespace (`' '`, `'\t'`, `'\n'`, `'\r'`).
    @always_inline
    pub const fn skip_ws(self: &mut Self) {
        self.pos = s1::skip_ws_fast(self.src.ptr(), self.pos, self.src.len());
    }

    /// Skip whitespace and return the next byte without consuming it, or `None` at EOF.
    pub const fn peek(self: &mut Self) Option<u8> {
        self.skip_ws();
        if self.pos >= self.src.len() {
            return None;
        }
        return Some(self.src.byte_at(self.pos));
    }

    /// Skip whitespace and consume exact byte `want`.
    ///
    /// Errors: returns [`WireErrorKind::UnexpectedEof`] or [`WireErrorKind::UnexpectedToken`].
    pub const fn expect_byte(self: &mut Self, want: u8) Result<Unit, WireError> {
        self.skip_ws();
        if self.pos >= self.src.len() {
            return Err(WireError::new(WireErrorKind::UnexpectedEof, self.pos));
        }
        if self.src.byte_at(self.pos) != want {
            return Err(WireError::new(WireErrorKind::UnexpectedToken, self.pos));
        }
        self.pos += 1;
        return Ok(Unit {});
    }

    /// Verify that only whitespace remains before the end of input.
    ///
    /// Errors: returns [`WireErrorKind::TrailingData`] if non-whitespace bytes remain.
    pub const fn expect_eof(self: &mut Self) Result<Unit, WireError> {
        self.skip_ws();
        if self.pos != self.src.len() {
            return Err(WireError::new(WireErrorKind::TrailingData, self.pos));
        }
        return Ok(Unit {});
    }

    const fn enter(self: &mut Self) Result<Unit, WireError> {
        if self.depth >= MAX_DEPTH {
            return Err(WireError::new(WireErrorKind::DepthLimit, self.pos));
        }
        self.depth += 1;
        return Ok(Unit {});
    }

    const fn leave(self: &mut Self) {
        if self.depth > 0 {
            self.depth -= 1;
        }
    }

    const fn expect_lit(self: &mut Self, lit: str) Result<Unit, WireError> {
        self.skip_ws();
        let start = self.pos;
        let n = lit.len();
        if self.pos + n > self.src.len() {
            return Err(WireError::new(WireErrorKind::UnexpectedEof, start));
        }
        for i in 0..n {
            if self.src.byte_at(self.pos + i) != lit.byte_at(i) {
                return Err(WireError::new(WireErrorKind::UnexpectedToken, start));
            }
        }
        self.pos += n;
        return Ok(Unit {});
    }

    /// Consume JSON `null` if next after whitespace and return `true`; otherwise leave position unchanged.
    pub const fn try_read_null(self: &mut Self) bool {
        self.skip_ws();
        if self.pos + 4 <= self.src.len() && self.src.slice(self.pos, self.pos + 4) == "null" {
            self.pos += 4;
            return true;
        }
        return false;
    }

    /// Parse a JSON boolean (`true` or `false`).
    ///
    /// Errors: returns [`WireErrorKind::UnexpectedEof`], [`WireErrorKind::UnexpectedToken`], or [`WireErrorKind::TypeMismatch`].
    @always_inline
    pub const fn read_bool(self: &mut Self) Result<bool, WireError> {
        let p = self.src.ptr();
        let n = self.src.len();
        let mut pos = self.pos;
        if likely(pos.wrapping_add(8) <= n) {
            if unlikely(unsafe *(p + pos) <= b' ') {
                pos = s1::skip_ws_fast(p, pos, n);
                self.pos = pos;
                if unlikely(pos.wrapping_add(5) > n) {
                    return self.read_bool_tail();
                }
            }
            let w4 = unsafe ptr::read_unaligned::<u32>(p + pos);
            if w4 == 0x6575_7274u32 {
                self.pos = pos.wrapping_add(4);
                return Ok(true);
            }
            if w4 == 0x736C_6166u32 && likely(unsafe *(p + pos.wrapping_add(4)) == b'e') {
                self.pos = pos.wrapping_add(5);
                return Ok(false);
            }
            let b = unsafe *(p + pos);
            if b == b't' || b == b'f' {
                return Err(WireError::new(WireErrorKind::UnexpectedToken, pos));
            }
            return Err(WireError::new(WireErrorKind::TypeMismatch, pos));
        }
        return self.read_bool_tail();
    }

    @noinline
    const fn read_bool_tail(self: &mut Self) Result<bool, WireError> {
        let p = self.src.ptr();
        let n = self.src.len();
        self.skip_ws();
        let pos = self.pos;
        if unlikely(pos >= n) {
            return Err(WireError::new(WireErrorKind::UnexpectedEof, pos));
        }
        let b = unsafe *(p + pos);
        if b == b't' {
            if likely(pos.wrapping_add(4) <= n && unsafe ptr::read_unaligned::<u32>(p + pos) == 0x6575_7274u32) {
                self.pos = pos.wrapping_add(4);
                return Ok(true);
            }
            return Err(WireError::new(WireErrorKind::UnexpectedToken, pos));
        }
        if b == b'f' {
            if likely(
                pos.wrapping_add(5) <= n && unsafe ptr::read_unaligned::<u32>(p + pos) == 0x736C_6166u32 && unsafe *(p + pos.wrapping_add(
                    4,
                )) == b'e',
            ) {
                self.pos = pos.wrapping_add(5);
                return Ok(false);
            }
            return Err(WireError::new(WireErrorKind::UnexpectedToken, pos));
        }
        return Err(WireError::new(WireErrorKind::TypeMismatch, pos));
    }

    /// Consume `,` (returns 1) or `]` (returns 2) with compact 1-byte fast path.
    @always_inline
    pub const fn consume_array_sep(self: &mut Self) u8 {
        let p = self.src.ptr();
        let n = self.src.len();
        let pos = self.pos;
        if likely(pos < n) {
            let b = unsafe *(p + pos);
            if likely(b == b',') {
                self.pos = pos.wrapping_add(1);
                return 1u8;
            }
            if b == b']' {
                self.pos = pos.wrapping_add(1);
                return 2u8;
            }
        }
        self.skip_ws();
        let pos2 = self.pos;
        if pos2 < n {
            let b = unsafe *(p + pos2);
            if b == b',' {
                self.pos = pos2.wrapping_add(1);
                return 1u8;
            }
            if b == b']' {
                self.pos = pos2.wrapping_add(1);
                return 2u8;
            }
        }
        return 0u8;
    }

    /// Skip whitespace and return `true` if no bytes remain.
    @always_inline
    pub const fn is_eof_after_ws(self: &mut Self) bool {
        self.skip_ws();
        return self.pos >= self.src.len();
    }

    /// Consume horizontal whitespace and a newline (or EOF) after an NDJSON record.
    @always_inline
    pub const fn consume_ndjson_eol(self: &mut Self) Result<Unit, WireError> {
        let p = self.src.ptr();
        let n = self.src.len();
        let mut pos = self.pos;
        if likely(pos < n && unsafe *(p + pos) == b'\n') {
            self.pos = pos.wrapping_add(1);
            return Ok(Unit {});
        }
        while pos < n {
            let b = unsafe *(p + pos);
            if b == b' ' || b == b'\t' || b == b'\r' {
                pos = pos.wrapping_add(1);
            } else if b == b'\n' {
                self.pos = pos.wrapping_add(1);
                return Ok(Unit {});
            } else {
                self.pos = pos;
                return Err(WireError::new(WireErrorKind::TrailingData, pos));
            }
        }
        self.pos = pos;
        return Ok(Unit {});
    }

    const fn scan_number_slice(self: &mut Self) Result<(usize, usize), WireError> {
        self.skip_ws();
        let start = self.pos;
        let n = self.src.len();
        if start >= n {
            return Err(WireError::new(WireErrorKind::UnexpectedEof, start));
        }
        if self.src.byte_at(self.pos) == b'-' {
            self.pos += 1;
        }
        if self.pos >= n {
            return Err(WireError::new(WireErrorKind::InvalidNumber, start));
        }
        let d0 = self.src.byte_at(self.pos);
        if d0 == b'0' {
            self.pos += 1;
            if self.pos < n {
                let d1 = self.src.byte_at(self.pos);
                if d1 >= b'0' && d1 <= b'9' {
                    return Err(WireError::new(WireErrorKind::InvalidNumber, start));
                }
            }
        } else if d0 >= b'1' && d0 <= b'9' {
            self.pos += 1;
            while self.pos < n && self.src.byte_at(self.pos) >= b'0' && self.src.byte_at(self.pos) <= b'9' {
                self.pos += 1;
            }
        } else {
            return Err(WireError::new(WireErrorKind::InvalidNumber, start));
        }
        if self.pos < n && self.src.byte_at(self.pos) == b'.' {
            self.pos += 1;
            let fstart = self.pos;
            while self.pos < n && self.src.byte_at(self.pos) >= b'0' && self.src.byte_at(self.pos) <= b'9' {
                self.pos += 1;
            }
            if self.pos == fstart {
                return Err(WireError::new(WireErrorKind::InvalidNumber, start));
            }
        }
        if self.pos < n && (self.src.byte_at(self.pos) == b'e' || self.src.byte_at(self.pos) == b'E') {
            self.pos += 1;
            if self.pos < n && (self.src.byte_at(self.pos) == b'+' || self.src.byte_at(self.pos) == b'-') {
                self.pos += 1;
            }
            let estart = self.pos;
            while self.pos < n && self.src.byte_at(self.pos) >= b'0' && self.src.byte_at(self.pos) <= b'9' {
                self.pos += 1;
            }
            if self.pos == estart {
                return Err(WireError::new(WireErrorKind::InvalidNumber, start));
            }
        }
        return Ok((start, self.pos));
    }

    @noinline
    const fn read_i64_tail(self: &mut Self) Result<i64, WireError> {
        let p = self.src.ptr();
        let n = self.src.len();
        self.skip_ws();
        let s = self.pos;
        if unlikely(s >= n) {
            return Err(WireError::new(WireErrorKind::UnexpectedEof, s));
        }
        return switch jnum::parse_json_i64_prefix(p, s, n) {
            Some((v, next)) => {
                self.pos = next;
                Ok(v)
            },
            None => Err(WireError::new(WireErrorKind::InvalidNumber, s)),
        };
    }

    /// Parse a signed 64-bit JSON integer in a single pass using SWAR decoding.
    ///
    /// Errors: returns [`WireErrorKind::UnexpectedEof`] or [`WireErrorKind::InvalidNumber`].
    @always_inline
    pub const fn read_i64(self: &mut Self) Result<i64, WireError> {
        let p = self.src.ptr();
        let n = self.src.len();
        let s = self.pos;
        if likely(n >= 24 && s <= n - 24) {
            if unlikely(unsafe *(p + s) <= b' ') {
                return self.read_i64_tail();
            }
            return switch jnum::parse_json_i64_prefix(p, s, n) {
                Some((v, next)) => {
                    self.pos = next;
                    Ok(v)
                },
                None => Err(WireError::new(WireErrorKind::InvalidNumber, s)),
            };
        }
        return self.read_i64_tail();
    }

    @noinline
    const fn read_u64_tail(self: &mut Self) Result<u64, WireError> {
        let p = self.src.ptr();
        let n = self.src.len();
        self.skip_ws();
        let s = self.pos;
        if unlikely(s >= n) {
            return Err(WireError::new(WireErrorKind::UnexpectedEof, s));
        }
        return switch jnum::parse_json_u64_prefix(p, s, n) {
            Some((v, next)) => {
                self.pos = next;
                Ok(v)
            },
            None => Err(WireError::new(WireErrorKind::InvalidNumber, s)),
        };
    }

    /// Parse an unsigned 64-bit JSON integer in a single pass using SWAR decoding.
    ///
    /// Errors: returns [`WireErrorKind::UnexpectedEof`] or [`WireErrorKind::InvalidNumber`].
    @always_inline
    pub const fn read_u64(self: &mut Self) Result<u64, WireError> {
        let p = self.src.ptr();
        let n = self.src.len();
        let s = self.pos;
        if likely(n >= 24 && s <= n - 24) {
            if unlikely(unsafe *(p + s) <= b' ') {
                return self.read_u64_tail();
            }
            return switch jnum::parse_json_u64_prefix_fast(p, s, n) {
                Some((v, next)) => {
                    self.pos = next;
                    Ok(v)
                },
                None => Err(WireError::new(WireErrorKind::InvalidNumber, s)),
            };
        }
        return self.read_u64_tail();
    }

    @noinline
    fn read_f64_tail(self: &mut Self) Result<f64, WireError> {
        let p = self.src.ptr();
        let n = self.src.len();
        self.skip_ws();
        let s = self.pos;
        if unlikely(s >= n) {
            return Err(WireError::new(WireErrorKind::UnexpectedEof, s));
        }
        return switch jnum::parse_json_f64_prefix(p, s, n) {
            Some((v, next)) => if likely(v.is_finite()) {
                self.pos = next;
                Ok(v)
            } else {
                Err(WireError::new(WireErrorKind::InvalidNumber, s))
            },
            None => Err(WireError::new(WireErrorKind::InvalidNumber, s)),
        };
    }

    /// Parse a 64-bit JSON floating-point number in a single pass using SWAR + Clinger + Eisel-Lemire.
    ///
    /// Errors: returns [`WireErrorKind::UnexpectedEof`] or [`WireErrorKind::InvalidNumber`].
    @always_inline
    pub fn read_f64(self: &mut Self) Result<f64, WireError> {
        let p = self.src.ptr();
        let n = self.src.len();
        let s = self.pos;
        if likely(n >= 32 && s <= n - 32) {
            if unlikely(unsafe *(p + s) <= b' ') {
                return self.read_f64_tail();
            }
            return switch jnum::parse_json_f64_prefix_padded(p, s, n) {
                Some((v, next)) => if likely(v.is_finite()) {
                    self.pos = next;
                    Ok(v)
                } else {
                    Err(WireError::new(WireErrorKind::InvalidNumber, s))
                },
                None => Err(WireError::new(WireErrorKind::InvalidNumber, s)),
            };
        }
        return self.read_f64_tail();
    }

    /// Parse a 32-bit JSON floating-point number in a single pass using Clinger + exact fallback.
    ///
    /// Errors: returns [`WireErrorKind::UnexpectedEof`] or [`WireErrorKind::InvalidNumber`].
    @always_inline
    pub fn read_f32(self: &mut Self) Result<f32, WireError> {
        let p = self.src.ptr();
        let n = self.src.len();
        if unlikely(self.pos < n && unsafe *(p + self.pos) <= b' ') {
            self.skip_ws();
        }
        let s = self.pos;
        if unlikely(s >= n) {
            return Err(WireError::new(WireErrorKind::UnexpectedEof, s));
        }
        return switch jnum::parse_json_f32_prefix(p, s, n) {
            Some((v, next)) => if likely(v.is_finite()) {
                self.pos = next;
                Ok(v)
            } else {
                Err(WireError::new(WireErrorKind::InvalidNumber, s))
            },
            None => Err(WireError::new(WireErrorKind::InvalidNumber, s)),
        };
    }

    const fn read_hex4(self: &mut Self) Result<u32, WireError> {
        let start = self.pos;
        if self.pos + 4 > self.src.len() {
            return Err(WireError::new(WireErrorKind::UnexpectedEof, start));
        }
        let mut val: u32 = 0;
        for i in 0usize..4usize {
            let d = parse_hex_nibble(self.src.byte_at(self.pos + i));
            if d < 0 {
                return Err(WireError::new(WireErrorKind::InvalidEscape, start + i));
            }
            val = val << 4 | d as u32;
        }
        self.pos += 4;
        return Ok(val);
    }

    /// Parse and unescape a JSON string (including `\uHHHH` surrogate pairs) using inline 8-byte
    /// SWAR fast scanning and zero-rescan stack unescaping for short escaped strings.
    ///
    /// Errors: returns [`WireError`] on EOF, type mismatch, unescaped control bytes, or invalid escapes.
    @always_inline
    pub fn read_string(self: &mut Self) Result<String, WireError> {
        let p = self.src.ptr();
        let n = self.src.len();
        let mut pos = self.pos;
        if unlikely(pos >= n || unsafe *(p + pos) != b'"') {
            self.skip_ws();
            pos = self.pos;
            if pos >= n {
                return Err(WireError::new(WireErrorKind::UnexpectedEof, pos));
            }
            if unsafe *(p + pos) != b'"' {
                return Err(WireError::new(WireErrorKind::TypeMismatch, pos));
            }
        }
        let start = pos.wrapping_add(1);
        if likely(start.wrapping_add(16) <= n) {
            let w0 = unsafe ptr::read_unaligned::<u64>(p + start);
            let m0 = s1::find_string_special_u64(w0);
            if likely(m0 != 0u64) {
                let off = m0.trailing_zeros() >> 3;
                let hit = start.wrapping_add(off);
                if likely(unsafe *(p + hit) == b'"') {
                    self.pos = hit.wrapping_add(1);
                    return Ok(String::from_str(unsafe str::from_raw(p + start, off)));
                }
                return self.read_string_slow(start, hit);
            }
            let w1 = unsafe ptr::read_unaligned::<u64>(p + start.wrapping_add(8));
            let m1 = s1::find_string_special_u64(w1);
            if likely(m1 != 0u64) {
                let off = 8usize.wrapping_add(m1.trailing_zeros() >> 3);
                let hit = start.wrapping_add(off);
                if likely(unsafe *(p + hit) == b'"') {
                    self.pos = hit.wrapping_add(1);
                    return Ok(String::from_str(unsafe str::from_raw(p + start, off)));
                }
                return self.read_string_slow(start, hit);
            }
            let first = s1::find_string_special(p, start.wrapping_add(16), n);
            return self.read_string_slow(start, first);
        }
        let first = s1::find_string_special(p, start, n);
        return self.read_string_slow(start, first);
    }

    @noinline
    fn read_string_slow(self: &mut Self, start: usize, first: usize) Result<String, WireError> {
        let p = self.src.ptr();
        let n = self.src.len();
        if unlikely(first >= n) {
            return Err(WireError::new(WireErrorKind::UnexpectedEof, n));
        }
        let fb = unsafe *(p + first);
        if fb == b'"' {
            self.pos = first.wrapping_add(1);
            return Ok(String::from_str(unsafe str::from_raw(p + start, first.wrapping_sub(start))));
        }
        if unlikely(fb < 0x20u8) {
            return Err(WireError::new(WireErrorKind::InvalidSyntax, first));
        }
        let rem = n.wrapping_sub(start);
        if likely(rem >= 16 && first.wrapping_sub(start) <= 112) {
            let mut stack_buf: [u8; 128] = [0u8; 128];
            let safe_end = if rem <= 120 {
                n.wrapping_sub(8)
            } else {
                start.wrapping_add(112)
            };
            if likely(first < safe_end) {
                if let Some((close_pos, slen)) = unsafe s1::unescape_into_raw_at(
                    p,
                    start,
                    first,
                    safe_end,
                    &mut stack_buf[0],
                ) {
                    self.pos = close_pos.wrapping_add(1);
                    return Ok(String::from_str(unsafe str::from_raw(&stack_buf[0], slen)));
                }
            }
        }
        let mut out = String::with_capacity(first.wrapping_sub(start).wrapping_add(32));
        if first > start {
            out.push_str(unsafe str::from_raw(p + start, first.wrapping_sub(start)));
        }
        switch s1::unescape_into_string(p, first, n, &mut out) {
            Some(close_pos) => {
                self.pos = close_pos.wrapping_add(1);
                return Ok(out);
            },
            None => {
                return Err(WireError::new(WireErrorKind::InvalidEscape, self.pos));
            },
        }
    }

    /// Parse a JSON string without allocating when unescaped.
    ///
    /// Returns `Ok(Some((start, end)))` when the string had no escapes (slice `self.source().slice(start, end)`),
    /// or `Ok(None)` when escapes were decoded into `scratch` (slice `scratch.as_str()`).
    @always_inline
    pub fn read_str_span(self: &mut Self, scratch: &mut String) Result<Option<(usize, usize)>, WireError> {
        self.skip_ws();
        let n = self.src.len();
        if self.pos >= n {
            return Err(WireError::new(WireErrorKind::UnexpectedEof, self.pos));
        }
        let p = self.src.ptr();
        if unsafe *(p + self.pos) != b'"' {
            return Err(WireError::new(WireErrorKind::TypeMismatch, self.pos));
        }
        let start = self.pos + 1;
        let first = s1::find_string_special(p, start, n);
        if first >= n {
            return Err(WireError::new(WireErrorKind::UnexpectedEof, n));
        }
        let fb = unsafe *(p + first);
        if fb == b'"' {
            self.pos = first + 1;
            return Ok(Some((start, first)));
        }
        if fb < 0x20u8 {
            return Err(WireError::new(WireErrorKind::InvalidSyntax, first));
        }
        scratch.clear();
        switch s1::unescape_into_string(p, start, n, scratch) {
            Some(close_pos) => {
                self.pos = close_pos + 1;
                return Ok(None);
            },
            None => {
                return Err(WireError::new(WireErrorKind::InvalidEscape, self.pos));
            },
        }
    }

    @always_inline
    const fn eq_key_inline(a: *const u8, b: *const u8, klen: usize) bool {
        return unsafe {
            if klen == 0 {
                true
            } else if klen == 1 {
                *a == *b
            } else if klen == 2 {
                ptr::read_unaligned::<u16>(a) == ptr::read_unaligned::<u16>(b)
            } else if klen <= 4 {
                ptr::read_unaligned::<u16>(a) == ptr::read_unaligned::<u16>(b) && ptr::read_unaligned::<u16>(
                    a + klen - 2,
                ) == ptr::read_unaligned::<u16>(b + klen - 2)
            } else if klen <= 8 {
                ptr::read_unaligned::<u32>(a) == ptr::read_unaligned::<u32>(b) && ptr::read_unaligned::<u32>(
                    a + klen - 4,
                ) == ptr::read_unaligned::<u32>(b + klen - 4)
            } else if klen <= 16 {
                ptr::read_unaligned::<u64>(a) == ptr::read_unaligned::<u64>(b) && ptr::read_unaligned::<u64>(
                    a + klen - 8,
                ) == ptr::read_unaligned::<u64>(b + klen - 8)
            } else {
                memcmp(a, b, klen) == 0
            }
        };
    }

    @noinline
    const fn try_match_key_colon_slow(self: &mut Self, expected: str) bool {
        let p = self.src.ptr();
        let n = self.src.len();
        let klen = expected.len();
        let saved = self.pos;
        self.skip_ws();
        let pos = self.pos;
        if unlikely(pos.wrapping_add(klen).wrapping_add(2) >= n) {
            self.pos = saved;
            return false;
        }
        if unsafe *(p + pos) != b'"' || unsafe *(p + pos.wrapping_add(klen).wrapping_add(1)) != b'"' {
            self.pos = saved;
            return false;
        }
        if !JsonReader::eq_key_inline(
            unsafe {
                p + pos.wrapping_add(1)
            },
            expected.ptr(),
            klen,
        ) {
            self.pos = saved;
            return false;
        }
        let after = pos.wrapping_add(klen).wrapping_add(2);
        if likely(unsafe *(p + after) == b':') {
            self.pos = after.wrapping_add(1);
            return true;
        }
        let after_ws = s1::skip_ws_fast(p, after, n);
        if after_ws < n && unsafe *(p + after_ws) == b':' {
            self.pos = after_ws.wrapping_add(1);
            return true;
        }
        self.pos = saved;
        return false;
    }

    /// Speculatively match `"<expected>"` followed by optional whitespace and `:` at the current
    /// cursor. Uses 1-2 fused unaligned `u64`/`u32` loads in the interior window (`pos + 16 <= n`).
    /// Advances past `:` and returns `true` on match; leaves cursor untouched on mismatch.
    @always_inline
    pub const fn try_match_key_colon(self: &mut Self, expected: str) bool {
        let p = self.src.ptr();
        let n = self.src.len();
        let klen = expected.len();
        let kp = expected.ptr();
        let pos0 = self.pos;
        if likely(pos0.wrapping_add(16) <= n) {
            let matched = if klen == 2 {
                let want = 0x22u64 | (unsafe ptr::read_unaligned::<u16>(kp)) as u64 << 8u64 | 0x3A22u64 << 24u64;
                (unsafe ptr::read_unaligned::<u64>(p + pos0) & 0x0000_00FF_FFFF_FFFFu64) == want
            } else if klen == 3 {
                let want = 0x22u64 | (unsafe ptr::read_unaligned::<u16>(kp)) as u64 << 8u64 | (unsafe *(kp + 2)) as u64 << 24u64 | 0x3A22u64 << 32u64;
                (unsafe ptr::read_unaligned::<u64>(p + pos0) & 0x0000_FFFF_FFFF_FFFFu64) == want
            } else if klen == 4 {
                let want = 0x22u64 | (unsafe ptr::read_unaligned::<u32>(kp)) as u64 << 8u64 | 0x3A22u64 << 40u64;
                (unsafe ptr::read_unaligned::<u64>(p + pos0) & 0x00FF_FFFF_FFFF_FFFFu64) == want
            } else if klen == 5 {
                let want = 0x22u64 | (unsafe ptr::read_unaligned::<u32>(kp)) as u64 << 8u64 | (unsafe *(kp + 4)) as u64 << 40u64 | 0x3A22u64 << 48u64;
                unsafe ptr::read_unaligned::<u64>(p + pos0) == want
            } else if klen == 1 {
                let want = 0x22u32 | (unsafe *kp) as u32 << 8u32 | 0x3A22u32 << 16u32;
                unsafe ptr::read_unaligned::<u32>(p + pos0) == want
            } else if klen == 6 {
                let w0 = 0x22u64 | (unsafe ptr::read_unaligned::<u32>(kp)) as u64 << 8u64 | (unsafe ptr::read_unaligned::<
                    u16
                >(kp + 4)) as u64 << 40u64 | 0x22u64 << 56u64;
                unsafe ptr::read_unaligned::<u64>(p + pos0) == w0 && unsafe *(p + pos0.wrapping_add(8)) == b':'
            } else if klen == 7 {
                let w0 = 0x22u64 | (unsafe ptr::read_unaligned::<u32>(kp)) as u64 << 8u64 | (unsafe ptr::read_unaligned::<
                    u16
                >(kp + 4)) as u64 << 40u64 | (unsafe *(kp + 6)) as u64 << 56u64;
                unsafe ptr::read_unaligned::<u64>(p + pos0) == w0 && unsafe ptr::read_unaligned::<u16>(
                    p + pos0.wrapping_add(8),
                ) == 0x3A22u16
            } else if klen == 8 {
                let w0 = 0x22u64 | (unsafe ptr::read_unaligned::<u32>(kp)) as u64 << 8u64 | (unsafe ptr::read_unaligned::<
                    u16
                >(kp + 4)) as u64 << 40u64 | (unsafe *(kp + 6)) as u64 << 56u64;
                let w1 = (unsafe ptr::read_unaligned::<u16>(kp + 6)) as u32 | 0x3A22u32 << 16u32;
                unsafe ptr::read_unaligned::<u64>(p + pos0) == w0 && unsafe ptr::read_unaligned::<u32>(
                    p + pos0.wrapping_add(7),
                ) == w1
            } else if klen == 9 {
                let w0 = 0x22u64 | (unsafe ptr::read_unaligned::<u32>(kp)) as u64 << 8u64 | (unsafe ptr::read_unaligned::<
                    u16
                >(kp + 4)) as u64 << 40u64 | (unsafe *(kp + 6)) as u64 << 56u64;
                let w1 = (unsafe ptr::read_unaligned::<u16>(kp + 7)) as u32 | 0x3A22u32 << 16u32;
                unsafe ptr::read_unaligned::<u64>(p + pos0) == w0 && unsafe ptr::read_unaligned::<u32>(
                    p + pos0.wrapping_add(8),
                ) == w1
            } else if klen >= 10 && klen <= 13 {
                let w0 = 0x22u64 | (unsafe ptr::read_unaligned::<u32>(kp)) as u64 << 8u64 | (unsafe ptr::read_unaligned::<
                    u16
                >(kp + 4)) as u64 << 40u64 | (unsafe *(kp + 6)) as u64 << 56u64;
                let k_off = klen.wrapping_sub(6);
                let w1 = (unsafe ptr::read_unaligned::<u32>(kp + k_off)) as u64 | (unsafe ptr::read_unaligned::<u16>(
                    kp + k_off.wrapping_add(4),
                )) as u64 << 32u64 | 0x3A22u64 << 48u64;
                unsafe ptr::read_unaligned::<u64>(p + pos0) == w0 && unsafe ptr::read_unaligned::<u64>(
                    p + pos0.wrapping_add(klen.wrapping_sub(5)),
                ) == w1
            } else if pos0.wrapping_add(klen).wrapping_add(2) < n {
                unsafe *(p + pos0) == b'"' && unsafe *(p + pos0.wrapping_add(klen).wrapping_add(1)) == b'"' && unsafe *(p + pos0.wrapping_add(
                    klen,
                ).wrapping_add(2)) == b':' && JsonReader::eq_key_inline(
                    unsafe {
                        p + pos0.wrapping_add(1)
                    },
                    kp,
                    klen,
                )
            } else {
                false
            };
            if likely(matched) {
                self.pos = pos0.wrapping_add(klen).wrapping_add(3);
                return true;
            }
        }
        return self.try_match_key_colon_slow(expected);
    }

    @noinline
    const fn try_match_comma_key_colon_slow(self: &mut Self, expected: str) bool {
        let p = self.src.ptr();
        let n = self.src.len();
        let saved = self.pos;
        self.skip_ws();
        if self.pos >= n || unsafe *(p + self.pos) != b',' {
            self.pos = saved;
            return false;
        }
        self.pos = self.pos.wrapping_add(1);
        if self.try_match_key_colon(expected) {
            return true;
        }
        self.pos = saved;
        return false;
    }

    /// Speculatively match `,"<expected>":` in 1-2 fused unaligned loads in the interior window
    /// (`pos + 16 <= n`), falling back to whitespace-aware matching on formatted JSON or tail bytes.
    @always_inline
    pub const fn try_match_comma_key_colon(self: &mut Self, expected: str) bool {
        let p = self.src.ptr();
        let n = self.src.len();
        let klen = expected.len();
        let kp = expected.ptr();
        let pos0 = self.pos;
        if likely(pos0.wrapping_add(16) <= n) {
            let matched = if klen == 2 {
                let want = 0x222Cu64 | (unsafe ptr::read_unaligned::<u16>(kp)) as u64 << 16u64 | 0x3A22u64 << 32u64;
                (unsafe ptr::read_unaligned::<u64>(p + pos0) & 0x0000_FFFF_FFFF_FFFFu64) == want
            } else if klen == 3 {
                let want = 0x222Cu64 | (unsafe ptr::read_unaligned::<u16>(kp)) as u64 << 16u64 | (unsafe *(kp + 2)) as u64 << 32u64 | 0x3A22u64 << 40u64;
                (unsafe ptr::read_unaligned::<u64>(p + pos0) & 0x00FF_FFFF_FFFF_FFFFu64) == want
            } else if klen == 4 {
                let want = 0x222Cu64 | (unsafe ptr::read_unaligned::<u32>(kp)) as u64 << 16u64 | 0x3A22u64 << 48u64;
                unsafe ptr::read_unaligned::<u64>(p + pos0) == want
            } else if klen == 5 {
                let w0 = 0x222Cu64 | (unsafe ptr::read_unaligned::<u32>(kp)) as u64 << 16u64 | (unsafe *(kp + 4)) as u64 << 48u64 | 0x22u64 << 56u64;
                unsafe ptr::read_unaligned::<u64>(p + pos0) == w0 && unsafe *(p + pos0.wrapping_add(8)) == b':'
            } else if klen == 6 {
                let w0 = 0x222Cu64 | (unsafe ptr::read_unaligned::<u32>(kp)) as u64 << 16u64 | (unsafe ptr::read_unaligned::<
                    u16
                >(kp + 4)) as u64 << 48u64;
                unsafe ptr::read_unaligned::<u64>(p + pos0) == w0 && unsafe ptr::read_unaligned::<u16>(
                    p + pos0.wrapping_add(8),
                ) == 0x3A22u16
            } else if klen == 7 {
                let w0 = 0x222Cu64 | (unsafe ptr::read_unaligned::<u32>(kp)) as u64 << 16u64 | (unsafe ptr::read_unaligned::<
                    u16
                >(kp + 4)) as u64 << 48u64;
                let w1 = (unsafe ptr::read_unaligned::<u16>(kp + 5)) as u32 | 0x3A22u32 << 16u32;
                unsafe ptr::read_unaligned::<u64>(p + pos0) == w0 && unsafe ptr::read_unaligned::<u32>(
                    p + pos0.wrapping_add(7),
                ) == w1
            } else if klen == 8 {
                let w0 = 0x222Cu64 | (unsafe ptr::read_unaligned::<u32>(kp)) as u64 << 16u64 | (unsafe ptr::read_unaligned::<
                    u16
                >(kp + 4)) as u64 << 48u64;
                let w1 = (unsafe ptr::read_unaligned::<u16>(kp + 6)) as u32 | 0x3A22u32 << 16u32;
                unsafe ptr::read_unaligned::<u64>(p + pos0) == w0 && unsafe ptr::read_unaligned::<u32>(
                    p + pos0.wrapping_add(8),
                ) == w1
            } else if klen == 1 {
                let want = 0x222Cu64 | (unsafe *kp) as u64 << 16u64 | 0x3A22u64 << 24u64;
                (unsafe ptr::read_unaligned::<u64>(p + pos0) & 0x0000_00FF_FFFF_FFFFu64) == want
            } else if klen >= 9 && klen <= 12 {
                let w0 = 0x222Cu64 | (unsafe ptr::read_unaligned::<u32>(kp)) as u64 << 16u64 | (unsafe ptr::read_unaligned::<
                    u16
                >(kp + 4)) as u64 << 48u64;
                let k_off = klen.wrapping_sub(6);
                let w1 = (unsafe ptr::read_unaligned::<u32>(kp + k_off)) as u64 | (unsafe ptr::read_unaligned::<u16>(
                    kp + k_off.wrapping_add(4),
                )) as u64 << 32u64 | 0x3A22u64 << 48u64;
                unsafe ptr::read_unaligned::<u64>(p + pos0) == w0 && unsafe ptr::read_unaligned::<u64>(
                    p + pos0.wrapping_add(klen.wrapping_sub(4)),
                ) == w1
            } else if pos0.wrapping_add(klen).wrapping_add(3) < n {
                unsafe ptr::read_unaligned::<u16>(p + pos0) == 0x222Cu16 && unsafe ptr::read_unaligned::<u16>(
                    p + pos0.wrapping_add(klen).wrapping_add(2),
                ) == 0x3A22u16 && JsonReader::eq_key_inline(
                    unsafe {
                        p + pos0.wrapping_add(2)
                    },
                    kp,
                    klen,
                )
            } else {
                false
            };
            if likely(matched) {
                self.pos = pos0.wrapping_add(klen).wrapping_add(4);
                return true;
            }
        }
        return self.try_match_comma_key_colon_slow(expected);
    }

    /// Skip a JSON string without allocating, validating control characters and escape sequences.
    pub const fn skip_string(self: &mut Self) Result<Unit, WireError> {
        self.skip_ws();
        let n = self.src.len();
        if self.pos >= n {
            return Err(WireError::new(WireErrorKind::UnexpectedEof, self.pos));
        }
        let p = self.src.ptr();
        if unsafe *(p + self.pos) != b'"' {
            return Err(WireError::new(WireErrorKind::TypeMismatch, self.pos));
        }
        let mut i = self.pos + 1;
        while i < n {
            let hit = s1::find_string_special(p, i, n);
            if hit >= n {
                return Err(WireError::new(WireErrorKind::UnexpectedEof, n));
            }
            let b = unsafe *(p + hit);
            if b == b'"' {
                self.pos = hit + 1;
                return Ok(Unit {});
            }
            if b < 0x20u8 {
                return Err(WireError::new(WireErrorKind::InvalidSyntax, hit));
            }
            // Validate backslash escape without allocating.
            if hit + 1 >= n {
                return Err(WireError::new(WireErrorKind::UnexpectedEof, n));
            }
            let esc = unsafe *(p + hit + 1);
            i = hit + 2;
            if esc == b'"' || esc == b'\\' || esc == b'/' || esc == b'b' || esc == b'f' || esc == b'n' || esc == b'r' || esc == b't' {
                continue;
            }
            if esc == b'u' {
                self.pos = i;
                let u1 = self.read_hex4()?;
                if u1 >= 0xD800u32 && u1 <= 0xDBFFu32 {
                    if self.pos + 2 > n || unsafe *(p + self.pos) != b'\\' || unsafe *(p + self.pos + 1) != b'u' {
                        return Err(WireError::new(WireErrorKind::InvalidEscape, self.pos));
                    }
                    self.pos += 2;
                    let u2 = self.read_hex4()?;
                    if u2 < 0xDC00u32 || u2 > 0xDFFFu32 {
                        return Err(WireError::new(WireErrorKind::InvalidEscape, self.pos));
                    }
                } else if u1 >= 0xDC00u32 && u1 <= 0xDFFFu32 {
                    return Err(WireError::new(WireErrorKind::InvalidEscape, self.pos));
                }
                i = self.pos;
                continue;
            }
            return Err(WireError::new(WireErrorKind::InvalidEscape, hit + 1));
        }
        return Err(WireError::new(WireErrorKind::UnexpectedEof, n));
    }

    /// Discard one well-formed JSON value while enforcing [`MAX_DEPTH`] with zero allocations.
    ///
    /// Errors: returns [`WireError`] on syntax errors, unexpected EOF, or nesting past [`MAX_DEPTH`].
    pub fn skip_value(self: &mut Self) Result<Unit, WireError> {
        let b = switch self.peek() {
            Some(c) => c,
            None => {
                return Err(WireError::new(WireErrorKind::UnexpectedEof, self.pos));
            },
        };
        if b == b'"' {
            return self.skip_string();
        }
        if b == b't' {
            self.expect_lit("true")?;
            return Ok(Unit {});
        }
        if b == b'f' {
            self.expect_lit("false")?;
            return Ok(Unit {});
        }
        if b == b'n' {
            self.expect_lit("null")?;
            return Ok(Unit {});
        }
        if b == b'[' {
            self.enter()?;
            self.pos += 1;
            if self.peek() == Some(b']') {
                self.pos += 1;
                self.leave();
                return Ok(Unit {});
            }
            loop {
                if let Err(e) = self.skip_value() {
                    self.leave();
                    return Err(e);
                }
                let next = self.peek();
                if next == Some(b',') {
                    self.pos += 1;
                    continue;
                }
                if next == Some(b']') {
                    self.pos += 1;
                    self.leave();
                    return Ok(Unit {});
                }
                self.leave();
                return Err(WireError::new(WireErrorKind::UnexpectedToken, self.pos));
            }
        }
        if b == b'{' {
            self.enter()?;
            self.pos += 1;
            if self.peek() == Some(b'}') {
                self.pos += 1;
                self.leave();
                return Ok(Unit {});
            }
            loop {
                if let Err(e) = self.skip_string() {
                    self.leave();
                    return Err(e);
                }
                if let Err(e) = self.expect_byte(b':') {
                    self.leave();
                    return Err(e);
                }
                if let Err(e) = self.skip_value() {
                    self.leave();
                    return Err(e);
                }
                let next = self.peek();
                if next == Some(b',') {
                    self.pos += 1;
                    continue;
                }
                if next == Some(b'}') {
                    self.pos += 1;
                    self.leave();
                    return Ok(Unit {});
                }
                self.leave();
                return Err(WireError::new(WireErrorKind::UnexpectedToken, self.pos));
            }
        }
        let _ = self.scan_number_slice()?;
        return Ok(Unit {});
    }
}

/// Compact little-endian binary wire encoder writing into an owned `Vector<u8>`.
pub struct BinWriter {
    pub buf: Vector<u8>, /// accumulated encoded byte buffer
}

extend BinWriter {
    /// Create an empty [`BinWriter`].
    pub fn new() BinWriter {
        return BinWriter { buf: Vector::<u8>::new() };
    }

    /// Wrap an existing `Vector<u8>` buffer in a [`BinWriter`].
    pub const fn from_vec(buf: Vector<u8>) BinWriter {
        return BinWriter { buf: buf };
    }

    /// Consume `self` and return the accumulated encoded bytes.
    pub fn into_bytes(self: Self) Vector<u8> {
        let mut s = self;
        return replace(&mut s.buf, Vector::<u8>::new());
    }

    /// Append one unsigned byte `v`.
    pub fn write_u8(self: &mut Self, v: u8) {
        self.buf.push(v);
    }

    /// Append boolean `v` encoded as `1u8` (`true`) or `0u8` (`false`).
    pub fn write_bool(self: &mut Self, v: bool) {
        self.buf.push(
            if v {
                1u8
            } else {
                0u8
            },
        );
    }

    /// Append `v` in little-endian byte order.
    pub fn write_u16(self: &mut Self, v: u16) {
        endian::append_le(&mut self.buf, v);
    }

    /// Append `v` in little-endian byte order.
    pub fn write_u32(self: &mut Self, v: u32) {
        endian::append_le(&mut self.buf, v);
    }

    /// Append `v` in little-endian byte order.
    pub fn write_u64(self: &mut Self, v: u64) {
        endian::append_le(&mut self.buf, v);
    }

    /// Append signed byte `v`.
    pub fn write_i8(self: &mut Self, v: i8) {
        self.buf.push(v as u8);
    }

    /// Append `v` in little-endian byte order.
    pub fn write_i16(self: &mut Self, v: i16) {
        endian::append_le(&mut self.buf, v);
    }

    /// Append `v` in little-endian byte order.
    pub fn write_i32(self: &mut Self, v: i32) {
        endian::append_le(&mut self.buf, v);
    }

    /// Append `v` in little-endian byte order.
    pub fn write_i64(self: &mut Self, v: i64) {
        endian::append_le(&mut self.buf, v);
    }

    /// Append IEEE-754 `f32` `v` in little-endian byte order.
    pub fn write_f32(self: &mut Self, v: f32) {
        endian::append_le(&mut self.buf, v);
    }

    /// Append IEEE-754 `f64` `v` in little-endian byte order.
    pub fn write_f64(self: &mut Self, v: f64) {
        endian::append_le(&mut self.buf, v);
    }

    /// Append a little-endian `u64` byte length followed by the raw UTF-8 bytes of `s`.
    pub fn write_str(self: &mut Self, s: str) {
        self.write_u64(s.len() as u64);
        if s.len() > 0 {
            self.buf.extend_from_slice(unsafe Slice::<u8> { ptr: s.ptr(), len: s.len() });
        }
    }
}

/// Bounds-checked streaming binary wire decoder over a borrowed byte slice.
pub struct BinReader<'a> {
    data: Slice<'a, u8>,
    pos: usize,
    depth: u32,
}

extend<'a> BinReader<'a> {
    /// Construct a [`BinReader`] positioned at byte `0` of `data`.
    pub const fn new(data: Slice<'a, u8>) BinReader<'a> {
        return BinReader { data: data, pos: 0, depth: 0 };
    }

    /// Return the current byte offset into `data`.
    pub const fn offset(self: &Self) usize {
        return self.pos;
    }

    /// Return the number of unread bytes remaining.
    pub const fn remaining(self: &Self) usize {
        return self.data.len() - self.pos;
    }

    /// Verify all input bytes were consumed.
    ///
    /// Errors: returns [`WireErrorKind::TrailingData`] if unread bytes remain.
    pub const fn expect_eof(self: &Self) Result<Unit, WireError> {
        if self.pos != self.data.len() {
            return Err(WireError::new(WireErrorKind::TrailingData, self.pos));
        }
        return Ok(Unit {});
    }

    const fn enter(self: &mut Self) Result<Unit, WireError> {
        if self.depth >= MAX_DEPTH {
            return Err(WireError::new(WireErrorKind::DepthLimit, self.pos));
        }
        self.depth += 1;
        return Ok(Unit {});
    }

    const fn leave(self: &mut Self) {
        if self.depth > 0 {
            self.depth -= 1;
        }
    }

    /// Read one unsigned byte.
    ///
    /// Errors: returns [`WireErrorKind::UnexpectedEof`] at end of input.
    pub const fn read_u8(self: &mut Self) Result<u8, WireError> {
        if self.pos >= self.data.len() {
            return Err(WireError::new(WireErrorKind::UnexpectedEof, self.pos));
        }
        let v = self.data[self.pos];
        self.pos += 1;
        return Ok(v);
    }

    /// Read a boolean byte (`0` -> `false`, `1` -> `true`).
    ///
    /// Errors: returns [`WireErrorKind::UnexpectedEof`] or [`WireErrorKind::InvalidSyntax`] for bytes `> 1`.
    pub const fn read_bool(self: &mut Self) Result<bool, WireError> {
        let start = self.pos;
        let b = self.read_u8()?;
        if b == 0 {
            return Ok(false);
        }
        if b == 1 {
            return Ok(true);
        }
        return Err(WireError::new(WireErrorKind::InvalidSyntax, start));
    }

    /// Read a little-endian `u16` (`UnexpectedEof` if fewer than 2 bytes remain).
    pub const fn read_u16(self: &mut Self) Result<u16, WireError> {
        let v = switch endian::try_read_le::<u16>(self.data, self.pos) {
            Some(x) => x,
            None => {
                return Err(WireError::new(WireErrorKind::UnexpectedEof, self.pos));
            },
        };
        self.pos += 2;
        return Ok(v);
    }

    /// Read a little-endian `u32` (`UnexpectedEof` if fewer than 4 bytes remain).
    pub const fn read_u32(self: &mut Self) Result<u32, WireError> {
        let v = switch endian::try_read_le::<u32>(self.data, self.pos) {
            Some(x) => x,
            None => {
                return Err(WireError::new(WireErrorKind::UnexpectedEof, self.pos));
            },
        };
        self.pos += 4;
        return Ok(v);
    }

    /// Read a little-endian `u64` (`UnexpectedEof` if fewer than 8 bytes remain).
    pub const fn read_u64(self: &mut Self) Result<u64, WireError> {
        let v = switch endian::try_read_le::<u64>(self.data, self.pos) {
            Some(x) => x,
            None => {
                return Err(WireError::new(WireErrorKind::UnexpectedEof, self.pos));
            },
        };
        self.pos += 8;
        return Ok(v);
    }

    /// Read a signed byte (`UnexpectedEof` if no bytes remain).
    pub const fn read_i8(self: &mut Self) Result<i8, WireError> {
        let v = self.read_u8()?;
        return Ok(v as i8);
    }

    /// Read a little-endian `i16` (`UnexpectedEof` if fewer than 2 bytes remain).
    pub const fn read_i16(self: &mut Self) Result<i16, WireError> {
        let v = switch endian::try_read_le::<i16>(self.data, self.pos) {
            Some(x) => x,
            None => {
                return Err(WireError::new(WireErrorKind::UnexpectedEof, self.pos));
            },
        };
        self.pos += 2;
        return Ok(v);
    }

    /// Read a little-endian `i32` (`UnexpectedEof` if fewer than 4 bytes remain).
    pub const fn read_i32(self: &mut Self) Result<i32, WireError> {
        let v = switch endian::try_read_le::<i32>(self.data, self.pos) {
            Some(x) => x,
            None => {
                return Err(WireError::new(WireErrorKind::UnexpectedEof, self.pos));
            },
        };
        self.pos += 4;
        return Ok(v);
    }

    /// Read a little-endian `i64` (`UnexpectedEof` if fewer than 8 bytes remain).
    pub const fn read_i64(self: &mut Self) Result<i64, WireError> {
        let v = switch endian::try_read_le::<i64>(self.data, self.pos) {
            Some(x) => x,
            None => {
                return Err(WireError::new(WireErrorKind::UnexpectedEof, self.pos));
            },
        };
        self.pos += 8;
        return Ok(v);
    }

    /// Read a little-endian `f32` (`UnexpectedEof` if fewer than 4 bytes remain).
    pub const fn read_f32(self: &mut Self) Result<f32, WireError> {
        let v = switch endian::try_read_le::<f32>(self.data, self.pos) {
            Some(x) => x,
            None => {
                return Err(WireError::new(WireErrorKind::UnexpectedEof, self.pos));
            },
        };
        self.pos += 4;
        return Ok(v);
    }

    /// Read a little-endian `f64` (`UnexpectedEof` if fewer than 8 bytes remain).
    pub const fn read_f64(self: &mut Self) Result<f64, WireError> {
        let v = switch endian::try_read_le::<f64>(self.data, self.pos) {
            Some(x) => x,
            None => {
                return Err(WireError::new(WireErrorKind::UnexpectedEof, self.pos));
            },
        };
        self.pos += 8;
        return Ok(v);
    }

    /// Read a `u64`-length-prefixed UTF-8 string.
    ///
    /// Errors: returns [`WireErrorKind::UnexpectedEof`] on truncation or [`WireErrorKind::InvalidUtf8`] on invalid bytes.
    pub fn read_string(self: &mut Self) Result<String, WireError> {
        let start = self.pos;
        let len_u64 = self.read_u64()?;
        if len_u64 > self.remaining() as u64 {
            return Err(WireError::new(WireErrorKind::UnexpectedEof, start));
        }
        let n = len_u64 as usize;
        let bytes = self.data[self.pos..self.pos + n];
        let s = unsafe str::from_raw(bytes.as_ptr(), n);
        if !s.is_valid_utf8() {
            return Err(WireError::new(WireErrorKind::InvalidUtf8, self.pos));
        }
        self.pos += n;
        return Ok(String::from_str(s));
    }
}

/// Structural serializer for JSON and compact little-endian binary wire formats.
///
/// Note: default methods derive encoding for structs, tuples, and enums via compile-time
/// reflection (`@derive(Encode)` or `extend T as Encode {}`), rejecting `Secret<T>`, pointers,
/// and unions at compile time.
pub interface Encode {
    /// Encode `self` as JSON into `w`.
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        reflect_encode_json(self, w);
    }

    /// Encode `self` in little-endian binary format into `w`.
    fn encode_bin(self: &Self, w: &mut BinWriter) {
        reflect_encode_bin(self, w);
    }
}

/// Structural deserializer for JSON and compact little-endian binary wire formats.
///
/// Note: default methods derive decoding for structs (up to 256 fields), tuples, and unit enums
/// (`@derive(Decode)` or `extend T as Decode {}`); payload enums implement `Decode` manually.
pub interface Decode {
    /// Decode `Self` from JSON reader `r`.
    fn decode_json<'a>(r: &mut JsonReader<'a>) Result<Self, WireError> {
        return reflect_decode_json::<Self>(r);
    }

    /// Decode `Self` from binary reader `r`.
    fn decode_bin<'a>(r: &mut BinReader<'a>) Result<Self, WireError> {
        return reflect_decode_bin::<Self>(r);
    }
}

@always_inline
fn encode_json_field<V: Encode>(v: &V, w: &mut JsonWriter) {
    v.encode_json(w);
}

@always_inline
fn encode_bin_field<V: Encode>(v: &V, w: &mut BinWriter) {
    v.encode_bin(w);
}

@always_inline
fn decode_json_into<'a, V: Decode>(dst: &mut V, r: &mut JsonReader<'a>) Result<Unit, WireError> {
    let val = V::decode_json(r)?;
    unsafe ptr::write_unaligned::<V>((dst as *mut V) as *mut u8, val);
    return Ok(Unit {});
}

@always_inline
fn decode_bin_into<'a, V: Decode>(dst: &mut V, r: &mut BinReader<'a>) Result<Unit, WireError> {
    let val = V::decode_bin(r)?;
    unsafe ptr::write_unaligned::<V>((dst as *mut V) as *mut u8, val);
    return Ok(Unit {});
}

fn default_into<V: Default>(dst: &mut V) {
    let val = V::default();
    unsafe ptr::write_unaligned::<V>((dst as *mut V) as *mut u8, val);
}

const fn drop_in_place<V>(dst: &mut V) {
    let _ = unsafe ptr::read_unaligned::<V>((dst as *const V) as *const u8);
}

// 256-bit initialization mask tracking which reflected struct fields have been decoded (1 bit per field).
// Guarantees partial-failure cleanup drops only initialized slots without double-dropping duplicates.
struct FieldBits {
    w: [u64; 4], // little-endian word array supporting up to `MAX_STRUCT_FIELDS` (256) fields
}

extend FieldBits {
    const fn new() FieldBits {
        return FieldBits { w: [0u64, 0u64, 0u64, 0u64] };
    }

    const fn get(self: &Self, idx: usize) bool {
        return (self.w[idx >> 6] & 1u64 << (idx & 63) as u64) != 0;
    }

    const fn set(self: &mut Self, idx: usize) {
        self.w[idx >> 6] |= 1u64 << (idx & 63) as u64;
    }

    const fn clear(self: &mut Self, idx: usize) {
        self.w[idx >> 6] &= ~(1u64 << (idx & 63) as u64);
    }
}

fn drop_marked_fields<T>(u: &mut Uninit<T>, bits: &FieldBits) {
    inline for f in Reflect::fields(&mut unsafe u.value) {
        if bits.get(f.index) {
            drop_in_place(&mut f.value);
        }
    }
}

fn drop_prefix_fields<T>(u: &mut Uninit<T>, count: usize) {
    inline for f in Reflect::fields(&mut unsafe u.value) {
        if f.index < count {
            drop_in_place(&mut f.value);
        }
    }
}

@always_inline
const fn is_fast_prim_val<V>(_v: &V) bool {
    let ti = Reflect::type_info::<V>();
    return ti.kind == TypeTag::Bool || ti.kind == TypeTag::Uint || ti.kind == TypeTag::Float || ti.kind == TypeTag::Int && ti.name != "char";
}

@always_inline
unsafe const fn write_open_brace_key_clean_at(dst: *mut u8, off: usize, k: str) usize {
    let kn = k.len();
    let kp = k.ptr();
    if kn == 2 {
        let w0 = 0x227Bu64 | ptr::read_unaligned::<u16>(kp) as u64 << 16u64 | 0x3A22u64 << 32u64;
        ptr::write_unaligned::<u64>(dst + off, w0);
        return off.wrapping_add(6);
    }
    if kn == 3 {
        let w0 = 0x227Bu64 | ptr::read_unaligned::<u16>(kp) as u64 << 16u64 | (*(kp + 2)) as u64 << 32u64 | 0x3A22u64 << 40u64;
        ptr::write_unaligned::<u64>(dst + off, w0);
        return off.wrapping_add(7);
    }
    if kn == 4 {
        let w0 = 0x227Bu64 | ptr::read_unaligned::<u32>(kp) as u64 << 16u64 | 0x3A22u64 << 48u64;
        ptr::write_unaligned::<u64>(dst + off, w0);
        return off.wrapping_add(8);
    }
    if kn == 1 {
        let w0 = 0x227Bu64 | (*kp) as u64 << 16u64 | 0x3A22u64 << 24u64;
        ptr::write_unaligned::<u64>(dst + off, w0);
        return off.wrapping_add(5);
    }
    if kn == 5 {
        let w0 = 0x227Bu64 | ptr::read_unaligned::<u32>(kp) as u64 << 16u64 | (*(kp + 4)) as u64 << 48u64 | 0x22u64 << 56u64;
        ptr::write_unaligned::<u64>(dst + off, w0);
        *(dst + off.wrapping_add(8)) = b':';
        return off.wrapping_add(9);
    }
    if kn == 6 {
        let w0 = 0x227Bu64 | ptr::read_unaligned::<u32>(kp) as u64 << 16u64 | ptr::read_unaligned::<u16>(kp + 4) as u64 << 48u64;
        ptr::write_unaligned::<u64>(dst + off, w0);
        ptr::write_unaligned::<u16>(dst + off.wrapping_add(8), 0x3A22u16);
        return off.wrapping_add(10);
    }
    if kn == 7 {
        let w0 = 0x227Bu64 | ptr::read_unaligned::<u32>(kp) as u64 << 16u64 | ptr::read_unaligned::<u16>(kp + 4) as u64 << 48u64;
        let w1 = ptr::read_unaligned::<u16>(kp + 5) as u32 | 0x3A22u32 << 16u32;
        ptr::write_unaligned::<u64>(dst + off, w0);
        ptr::write_unaligned::<u32>(dst + off.wrapping_add(7), w1);
        return off.wrapping_add(11);
    }
    ptr::write_unaligned::<u16>(dst + off, 0x227Bu16);
    if kn > 0 {
        ptr::copy_nonoverlapping(kp, dst + off.wrapping_add(2), kn);
    }
    ptr::write_unaligned::<u16>(dst + off.wrapping_add(2).wrapping_add(kn), 0x3A22u16);
    return off.wrapping_add(kn).wrapping_add(4);
}

@always_inline
unsafe const fn write_comma_key_clean_at(dst: *mut u8, off: usize, k: str) usize {
    let kn = k.len();
    let kp = k.ptr();
    if kn == 2 {
        let w0 = 0x222Cu64 | ptr::read_unaligned::<u16>(kp) as u64 << 16u64 | 0x3A22u64 << 32u64;
        ptr::write_unaligned::<u64>(dst + off, w0);
        return off.wrapping_add(6);
    }
    if kn == 3 {
        let w0 = 0x222Cu64 | ptr::read_unaligned::<u16>(kp) as u64 << 16u64 | (*(kp + 2)) as u64 << 32u64 | 0x3A22u64 << 40u64;
        ptr::write_unaligned::<u64>(dst + off, w0);
        return off.wrapping_add(7);
    }
    if kn == 4 {
        let w0 = 0x222Cu64 | ptr::read_unaligned::<u32>(kp) as u64 << 16u64 | 0x3A22u64 << 48u64;
        ptr::write_unaligned::<u64>(dst + off, w0);
        return off.wrapping_add(8);
    }
    if kn == 1 {
        let w0 = 0x222Cu64 | (*kp) as u64 << 16u64 | 0x3A22u64 << 24u64;
        ptr::write_unaligned::<u64>(dst + off, w0);
        return off.wrapping_add(5);
    }
    if kn == 5 {
        let w0 = 0x222Cu64 | ptr::read_unaligned::<u32>(kp) as u64 << 16u64 | (*(kp + 4)) as u64 << 48u64 | 0x22u64 << 56u64;
        ptr::write_unaligned::<u64>(dst + off, w0);
        *(dst + off.wrapping_add(8)) = b':';
        return off.wrapping_add(9);
    }
    if kn == 6 {
        let w0 = 0x222Cu64 | ptr::read_unaligned::<u32>(kp) as u64 << 16u64 | ptr::read_unaligned::<u16>(kp + 4) as u64 << 48u64;
        ptr::write_unaligned::<u64>(dst + off, w0);
        ptr::write_unaligned::<u16>(dst + off.wrapping_add(8), 0x3A22u16);
        return off.wrapping_add(10);
    }
    if kn == 7 {
        let w0 = 0x222Cu64 | ptr::read_unaligned::<u32>(kp) as u64 << 16u64 | ptr::read_unaligned::<u16>(kp + 4) as u64 << 48u64;
        let w1 = ptr::read_unaligned::<u16>(kp + 5) as u32 | 0x3A22u32 << 16u32;
        ptr::write_unaligned::<u64>(dst + off, w0);
        ptr::write_unaligned::<u32>(dst + off.wrapping_add(7), w1);
        return off.wrapping_add(11);
    }
    ptr::write_unaligned::<u16>(dst + off, 0x222Cu16);
    if kn > 0 {
        ptr::copy_nonoverlapping(kp, dst + off.wrapping_add(2), kn);
    }
    ptr::write_unaligned::<u16>(dst + off.wrapping_add(2).wrapping_add(kn), 0x3A22u16);
    return off.wrapping_add(kn).wrapping_add(4);
}

@always_inline
const fn fast_prim_max_bytes<V>(_v: &V) usize {
    let ti = Reflect::type_info::<V>();
    if ti.kind == TypeTag::Bool {
        return 8;
    }
    if ti.kind == TypeTag::Float {
        return 32;
    }
    if sizeof(V) == 1 {
        return 4;
    }
    if sizeof(V) == 2 {
        return 6;
    }
    if sizeof(V) == 4 {
        return 11;
    }
    return 21;
}

@always_inline
const fn fast_prim_est_bytes<V>(_v: &V) usize {
    let ti = Reflect::type_info::<V>();
    if ti.kind == TypeTag::Bool {
        return 5;
    }
    if ti.kind == TypeTag::Float {
        return 10;
    }
    if sizeof(V) == 1 {
        return 3;
    }
    if sizeof(V) == 2 {
        return 5;
    }
    if sizeof(V) == 4 {
        return 6;
    }
    return 12;
}

@always_inline
unsafe const fn write_brace_comma_brace_key_clean_at(dst: *mut u8, off: usize, k: str) usize {
    let kn = k.len();
    let kp = k.ptr();
    if kn == 2 {
        let w0 = 0x227B_2C7Du64 | ptr::read_unaligned::<u16>(kp) as u64 << 32u64 | 0x3A22u64 << 48u64;
        ptr::write_unaligned::<u64>(dst + off, w0);
        return off.wrapping_add(8);
    }
    if kn == 1 {
        let w0 = 0x227B_2C7Du64 | (*kp) as u64 << 32u64 | 0x3A22u64 << 40u64;
        ptr::write_unaligned::<u64>(dst + off, w0);
        return off.wrapping_add(7);
    }
    if kn == 3 {
        let w0 = 0x227B_2C7Du64 | ptr::read_unaligned::<u16>(kp) as u64 << 32u64 | (*(kp + 2)) as u64 << 48u64 | 0x22u64 << 56u64;
        ptr::write_unaligned::<u64>(dst + off, w0);
        *(dst + off.wrapping_add(8)) = b':';
        return off.wrapping_add(9);
    }
    if kn == 4 {
        let w0 = 0x227B_2C7Du64 | ptr::read_unaligned::<u32>(kp) as u64 << 32u64;
        ptr::write_unaligned::<u64>(dst + off, w0);
        ptr::write_unaligned::<u16>(dst + off.wrapping_add(8), 0x3A22u16);
        return off.wrapping_add(10);
    }
    if kn == 5 {
        let w0 = 0x227B_2C7Du64 | ptr::read_unaligned::<u32>(kp) as u64 << 32u64;
        let w1 = ptr::read_unaligned::<u16>(kp + 3) as u32 | 0x3A22u32 << 16u32;
        ptr::write_unaligned::<u64>(dst + off, w0);
        ptr::write_unaligned::<u32>(dst + off.wrapping_add(7), w1);
        return off.wrapping_add(11);
    }
    if kn == 6 {
        let w0 = 0x227B_2C7Du64 | ptr::read_unaligned::<u32>(kp) as u64 << 32u64;
        let w1 = ptr::read_unaligned::<u16>(kp + 4) as u32 | 0x3A22u32 << 16u32;
        ptr::write_unaligned::<u64>(dst + off, w0);
        ptr::write_unaligned::<u32>(dst + off.wrapping_add(8), w1);
        return off.wrapping_add(12);
    }
    ptr::write_unaligned::<u32>(dst + off, 0x227B_2C7Du32);
    if kn > 0 {
        ptr::copy_nonoverlapping(kp, dst + off.wrapping_add(4), kn);
    }
    ptr::write_unaligned::<u16>(dst + off.wrapping_add(4).wrapping_add(kn), 0x3A22u16);
    return off.wrapping_add(kn).wrapping_add(6);
}

/// Compile-time predicate: `true` iff `T` is a reflectable struct whose non-skipped fields are all
/// clean-key fast JSON primitives (bool, ints excluding `char`, floats) with key lengths <= 24.
@always_inline
pub const fn is_fast_prim_struct<T>() bool {
    let ti = Reflect::type_info::<T>();
    if ti.kind != TypeTag::Struct || ti.fields.len == 0 || ti.fields.len > MAX_STRUCT_FIELDS {
        return false;
    }
    let dummy = Uninit::<T> { none: 0 };
    let mut all_fast_prim = true;
    let mut has_non_skip = false;
    inline for f in Reflect::fields(&unsafe dummy.value) {
        if !f.has_meta("skip") {
            has_non_skip = true;
            let fname = if f.has_meta("rename") {
                f.meta_str("rename")
            } else {
                f.name
            };
            if !is_fast_prim_val(&f.value) || fname.len() > 24 || !s1::is_clean_json_key(fname) {
                all_fast_prim = false;
            }
        }
    }
    return all_fast_prim && has_non_skip;
}

/// Compile-time conservative input slack required for [`decode_fast_prim_fields_at`].
@always_inline
pub const fn fast_prim_struct_max_bytes<T>() usize {
    let dummy = Uninit::<T> { none: 0 };
    let mut max_bytes: usize = 34;
    inline for f in Reflect::fields(&unsafe dummy.value) {
        if !f.has_meta("skip") {
            let fname = if f.has_meta("rename") {
                f.meta_str("rename")
            } else {
                f.name
            };
            max_bytes = max_bytes.wrapping_add(fname.len()).wrapping_add(28);
        }
    }
    return max_bytes;
}

/// Decode all declaration-order fast-primitive struct fields directly into `dst` starting at `pos0`
/// (immediately after `{`), returning `(true, close_brace_pos)` on match or `(false, pos0)` to
/// fall back to general decoding. Caller must ensure `pos0 + fast_prim_struct_max_bytes::<T>() <= len`.
@always_inline
pub unsafe fn decode_fast_prim_fields_at<T>(dst: &mut T, p_in: *const u8, pos0: usize) (bool, usize) {
    let mut cur = pos0;
    let mut first_prim = true;
    inline for f in Reflect::fields(dst) {
        if !f.has_meta("skip") {
            let fname = if f.has_meta("rename") {
                f.meta_str("rename")
            } else {
                f.name
            };
            if first_prim {
                if unlikely(!match_key_colon_at(p_in, cur, fname)) {
                    return false, pos0;
                }
                cur = cur.wrapping_add(fname.len()).wrapping_add(3);
            } else {
                if unlikely(!match_comma_key_colon_at(p_in, cur, fname)) {
                    return false, pos0;
                }
                cur = cur.wrapping_add(fname.len()).wrapping_add(4);
            }
            let (fok, next_cur) = decode_fast_prim_at(&mut f.value, p_in, cur);
            if unlikely(!fok) {
                return false, pos0;
            }
            cur = next_cur;
            first_prim = false;
        }
    }
    inline for f in Reflect::fields(dst) {
        if f.has_meta("skip") {
            default_into(&mut f.value);
        }
    }
    return true, cur;
}

@always_inline
unsafe fn encode_fast_prim_at<V>(v: &V, dst: *mut u8, off: usize) usize {
    let ti = Reflect::type_info::<V>();
    let vp = (v as *const V) as *const u8;
    if ti.kind == TypeTag::Bool {
        let bval = *vp != 0u8;
        let w: u64 = if bval {
            0x0000_0000_6575_7274u64
        } else {
            0x0000_0065_736C_6166u64
        };
        ptr::write_unaligned::<u64>(dst + off, w);
        return off.wrapping_add(5usize.wrapping_sub(bval as usize));
    }
    if ti.kind == TypeTag::Uint {
        let val: u64 = if sizeof(V) == 8 {
            ptr::read_unaligned::<u64>(vp)
        } else if sizeof(V) == 4 {
            ptr::read_unaligned::<u32>(vp)
        } else if sizeof(V) == 2 {
            ptr::read_unaligned::<u16>(vp)
        } else {
            *vp
        };
        return off.wrapping_add(jnum::format_u64_to_ptr(val, dst + off));
    }
    if ti.kind == TypeTag::Int {
        let val: i64 = if sizeof(V) == 8 {
            ptr::read_unaligned::<i64>(vp)
        } else if sizeof(V) == 4 {
            ptr::read_unaligned::<i32>(vp)
        } else if sizeof(V) == 2 {
            ptr::read_unaligned::<i16>(vp)
        } else {
            (*vp) as i8
        };
        return off.wrapping_add(jnum::format_i64_to_ptr(val, dst + off));
    }
    if sizeof(V) == 8 {
        let fv = ptr::read_unaligned::<f64>(vp);
        return off.wrapping_add(jnum::format_f64_to_ptr(fv, dst + off));
    }
    let fv32 = ptr::read_unaligned::<f32>(vp);
    return off.wrapping_add(jnum::format_f32_to_ptr(fv32, dst + off));
}

@always_inline
unsafe const fn match_key_colon_at(p: *const u8, pos0: usize, expected: str) bool {
    let klen = expected.len();
    let kp = expected.ptr();
    if klen == 2 {
        let want = 0x22u64 | ptr::read_unaligned::<u16>(kp) as u64 << 8u64 | 0x3A22u64 << 24u64;
        return (ptr::read_unaligned::<u64>(p + pos0) & 0x0000_00FF_FFFF_FFFFu64) == want;
    }
    if klen == 3 {
        let want = 0x22u64 | ptr::read_unaligned::<u16>(kp) as u64 << 8u64 | (*(kp + 2)) as u64 << 24u64 | 0x3A22u64 << 32u64;
        return (ptr::read_unaligned::<u64>(p + pos0) & 0x0000_FFFF_FFFF_FFFFu64) == want;
    }
    if klen == 4 {
        let want = 0x22u64 | ptr::read_unaligned::<u32>(kp) as u64 << 8u64 | 0x3A22u64 << 40u64;
        return (ptr::read_unaligned::<u64>(p + pos0) & 0x00FF_FFFF_FFFF_FFFFu64) == want;
    }
    if klen == 5 {
        let want = 0x22u64 | ptr::read_unaligned::<u32>(kp) as u64 << 8u64 | (*(kp + 4)) as u64 << 40u64 | 0x3A22u64 << 48u64;
        return ptr::read_unaligned::<u64>(p + pos0) == want;
    }
    if klen == 1 {
        let want = 0x22u32 | (*kp) as u32 << 8u32 | 0x3A22u32 << 16u32;
        return ptr::read_unaligned::<u32>(p + pos0) == want;
    }
    if klen == 6 {
        let w0 = 0x22u64 | ptr::read_unaligned::<u32>(kp) as u64 << 8u64 | ptr::read_unaligned::<u16>(kp + 4) as u64 << 40u64 | 0x22u64 << 56u64;
        return (ptr::read_unaligned::<u64>(p + pos0) ^ w0 | (*(p + pos0.wrapping_add(8)) ^ b':') as u64) == 0u64;
    }
    if klen == 7 {
        let w0 = 0x22u64 | ptr::read_unaligned::<u32>(kp) as u64 << 8u64 | ptr::read_unaligned::<u16>(kp + 4) as u64 << 40u64 | (*(kp + 6)) as u64 << 56u64;
        return (ptr::read_unaligned::<u64>(p + pos0) ^ w0 | (ptr::read_unaligned::<u16>(p + pos0.wrapping_add(8)) ^ 0x3A22u16) as u64) == 0u64;
    }
    if klen == 8 {
        let w0 = 0x22u64 | ptr::read_unaligned::<u32>(kp) as u64 << 8u64 | ptr::read_unaligned::<u16>(kp + 4) as u64 << 40u64 | (*(kp + 6)) as u64 << 56u64;
        let w1 = ptr::read_unaligned::<u16>(kp + 6) as u32 | 0x3A22u32 << 16u32;
        return (ptr::read_unaligned::<u64>(p + pos0) ^ w0 | (ptr::read_unaligned::<u32>(p + pos0.wrapping_add(7)) ^ w1) as u64) == 0u64;
    }
    if klen == 9 {
        let w0 = 0x22u64 | ptr::read_unaligned::<u32>(kp) as u64 << 8u64 | ptr::read_unaligned::<u16>(kp + 4) as u64 << 40u64 | (*(kp + 6)) as u64 << 56u64;
        let w1 = ptr::read_unaligned::<u16>(kp + 7) as u32 | 0x3A22u32 << 16u32;
        return (ptr::read_unaligned::<u64>(p + pos0) ^ w0 | (ptr::read_unaligned::<u32>(p + pos0.wrapping_add(8)) ^ w1) as u64) == 0u64;
    }
    if klen >= 10 && klen <= 13 {
        let w0 = 0x22u64 | ptr::read_unaligned::<u32>(kp) as u64 << 8u64 | ptr::read_unaligned::<u16>(kp + 4) as u64 << 40u64 | (*(kp + 6)) as u64 << 56u64;
        let k_off = klen.wrapping_sub(6);
        let w1 = ptr::read_unaligned::<u32>(kp + k_off) as u64 | ptr::read_unaligned::<u16>(kp + k_off.wrapping_add(4)) as u64 << 32u64 | 0x3A22u64 << 48u64;
        return (ptr::read_unaligned::<u64>(p + pos0) ^ w0 | ptr::read_unaligned::<u64>(
            p + pos0.wrapping_add(klen.wrapping_sub(5)),
        ) ^ w1) == 0u64;
    }
    return *(p + pos0) == b'"' && *(p + pos0.wrapping_add(klen).wrapping_add(1)) == b'"' && *(p + pos0.wrapping_add(
        klen,
    ).wrapping_add(2)) == b':' && JsonReader::eq_key_inline(p + pos0.wrapping_add(1), kp, klen);
}

@always_inline
unsafe const fn match_comma_key_colon_at(p: *const u8, pos0: usize, expected: str) bool {
    let klen = expected.len();
    let kp = expected.ptr();
    if klen == 2 {
        let want = 0x222Cu64 | ptr::read_unaligned::<u16>(kp) as u64 << 16u64 | 0x3A22u64 << 32u64;
        return (ptr::read_unaligned::<u64>(p + pos0) & 0x0000_FFFF_FFFF_FFFFu64) == want;
    }
    if klen == 3 {
        let want = 0x222Cu64 | ptr::read_unaligned::<u16>(kp) as u64 << 16u64 | (*(kp + 2)) as u64 << 32u64 | 0x3A22u64 << 40u64;
        return (ptr::read_unaligned::<u64>(p + pos0) & 0x00FF_FFFF_FFFF_FFFFu64) == want;
    }
    if klen == 4 {
        let want = 0x222Cu64 | ptr::read_unaligned::<u32>(kp) as u64 << 16u64 | 0x3A22u64 << 48u64;
        return ptr::read_unaligned::<u64>(p + pos0) == want;
    }
    if klen == 5 {
        let w0 = 0x222Cu64 | ptr::read_unaligned::<u32>(kp) as u64 << 16u64 | (*(kp + 4)) as u64 << 48u64 | 0x22u64 << 56u64;
        return (ptr::read_unaligned::<u64>(p + pos0) ^ w0 | (*(p + pos0.wrapping_add(8)) ^ b':') as u64) == 0u64;
    }
    if klen == 1 {
        let want = 0x222Cu64 | (*kp) as u64 << 16u64 | 0x3A22u64 << 24u64;
        return (ptr::read_unaligned::<u64>(p + pos0) & 0x0000_00FF_FFFF_FFFFu64) == want;
    }
    if klen == 6 {
        let w0 = 0x222Cu64 | ptr::read_unaligned::<u32>(kp) as u64 << 16u64 | ptr::read_unaligned::<u16>(kp + 4) as u64 << 48u64;
        return (ptr::read_unaligned::<u64>(p + pos0) ^ w0 | (ptr::read_unaligned::<u16>(p + pos0.wrapping_add(8)) ^ 0x3A22u16) as u64) == 0u64;
    }
    if klen == 7 {
        let w0 = 0x222Cu64 | ptr::read_unaligned::<u32>(kp) as u64 << 16u64 | ptr::read_unaligned::<u16>(kp + 4) as u64 << 48u64;
        let w1 = ptr::read_unaligned::<u16>(kp + 5) as u32 | 0x3A22u32 << 16u32;
        return (ptr::read_unaligned::<u64>(p + pos0) ^ w0 | (ptr::read_unaligned::<u32>(p + pos0.wrapping_add(7)) ^ w1) as u64) == 0u64;
    }
    if klen == 8 {
        let w0 = 0x222Cu64 | ptr::read_unaligned::<u32>(kp) as u64 << 16u64 | ptr::read_unaligned::<u16>(kp + 4) as u64 << 48u64;
        let w1 = ptr::read_unaligned::<u16>(kp + 6) as u32 | 0x3A22u32 << 16u32;
        return (ptr::read_unaligned::<u64>(p + pos0) ^ w0 | (ptr::read_unaligned::<u32>(p + pos0.wrapping_add(8)) ^ w1) as u64) == 0u64;
    }
    if klen >= 9 && klen <= 12 {
        let w0 = 0x222Cu64 | ptr::read_unaligned::<u32>(kp) as u64 << 16u64 | ptr::read_unaligned::<u16>(kp + 4) as u64 << 48u64;
        let k_off = klen.wrapping_sub(6);
        let w1 = ptr::read_unaligned::<u32>(kp + k_off) as u64 | ptr::read_unaligned::<u16>(kp + k_off.wrapping_add(4)) as u64 << 32u64 | 0x3A22u64 << 48u64;
        return (ptr::read_unaligned::<u64>(p + pos0) ^ w0 | ptr::read_unaligned::<u64>(
            p + pos0.wrapping_add(klen.wrapping_sub(4)),
        ) ^ w1) == 0u64;
    }
    return ptr::read_unaligned::<u16>(p + pos0) == 0x222Cu16 && ptr::read_unaligned::<u16>(
        p + pos0.wrapping_add(klen).wrapping_add(2),
    ) == 0x3A22u16 && JsonReader::eq_key_inline(p + pos0.wrapping_add(2), kp, klen);
}

@always_inline
unsafe fn decode_fast_prim_at<V>(dst: &mut V, p: *const u8, pos: usize) (bool, usize) {
    let ti = Reflect::type_info::<V>();
    let dp = (dst as *mut V) as *mut u8;
    if ti.kind == TypeTag::Bool {
        let w = ptr::read_unaligned::<u64>(p + pos);
        if w as u32 == 0x65757274u32 {
            *dp = 1u8;
            return true, pos.wrapping_add(4);
        }
        if likely((w & 0x0000_00FF_FFFF_FFFFu64) == 0x0000_0065_736C_6166u64) {
            *dp = 0u8;
            return true, pos.wrapping_add(5);
        }
        return false, pos;
    }
    if ti.kind == TypeTag::Uint {
        let (ok, val, next, _) = jnum::parse_json_u64_unchecked_15(p, pos);
        if unlikely(!ok) {
            return false, pos;
        }
        if sizeof(V) == 8 {
            ptr::write_unaligned::<u64>(dp, val);
            return true, next;
        }
        if sizeof(V) == 4 {
            if unlikely(val > 0xFFFF_FFFFu64) {
                return false, pos;
            }
            ptr::write_unaligned::<u32>(dp, val as u32);
            return true, next;
        }
        if sizeof(V) == 2 {
            if unlikely(val > 0xFFFFu64) {
                return false, pos;
            }
            ptr::write_unaligned::<u16>(dp, val as u16);
            return true, next;
        }
        if unlikely(val > 0xFFu64) {
            return false, pos;
        }
        *dp = val as u8;
        return true, next;
    }
    if ti.kind == TypeTag::Int {
        let neg = *(p + pos) == b'-';
        let dstart = if neg {
            pos.wrapping_add(1)
        } else {
            pos
        };
        let (ok, mag, next, _) = jnum::parse_json_u64_unchecked_15(p, dstart);
        if unlikely(!ok) {
            return false, pos;
        }
        let val: i64 = if neg {
            0i64.wrapping_sub(mag as i64)
        } else {
            mag as i64
        };
        if sizeof(V) == 8 {
            ptr::write_unaligned::<i64>(dp, val);
            return true, next;
        }
        if sizeof(V) == 4 {
            if unlikely(val < -2147483648i64 || val > 2147483647i64) {
                return false, pos;
            }
            ptr::write_unaligned::<i32>(dp, val as i32);
            return true, next;
        }
        if sizeof(V) == 2 {
            if unlikely(val < -32768i64 || val > 32767i64) {
                return false, pos;
            }
            ptr::write_unaligned::<i16>(dp, val as i16);
            return true, next;
        }
        if unlikely(val < -128i64 || val > 127i64) {
            return false, pos;
        }
        *dp = val as u8;
        return true, next;
    }
    let (ok, fv, next, _) = jnum::parse_json_f64_clinger_unchecked(p, pos);
    if unlikely(!ok) {
        return false, pos;
    }
    if sizeof(V) == 8 {
        ptr::write_unaligned::<f64>(dp, fv);
        return true, next;
    }
    let f32v = fv as f32;
    if unlikely(!f32v.is_finite()) {
        return false, pos;
    }
    ptr::write_unaligned::<f32>(dp, f32v);
    return true, next;
}

/// Encode any reflectable struct, tuple, or enum `v` into `w` as JSON.
pub fn reflect_encode_json<T>(v: &T, w: &mut JsonWriter) {
    check_wire_safe::<T>();
    let ti = Reflect::type_info::<T>();
    if ti.kind == TypeTag::Enum {
        inline for var in Reflect::variants(v) {
            if var.is_active {
                let vname = if var.has_meta("rename") {
                    var.meta_str("rename")
                } else {
                    var.name
                };
                if var.payload == 0 {
                    w.write_str(vname);
                } else if var.payload == 1 {
                    w.write_byte(b'{');
                    w.write_key(vname);
                    inline for p in Reflect::payloads(var) {
                        encode_json_field(&p.value, w);
                    }
                    w.write_byte(b'}');
                } else {
                    w.write_byte(b'{');
                    w.write_key(vname);
                    w.write_byte(b'[');
                    inline for p in Reflect::payloads(var) {
                        if p.index > 0 {
                            w.write_byte(b',');
                        }
                        encode_json_field(&p.value, w);
                    }
                    w.write_byte(b']');
                    w.write_byte(b'}');
                }
            }
        }
        return;
    }
    if ti.kind == TypeTag::Tuple {
        w.write_byte(b'[');
        inline for f in Reflect::fields(v) {
            if f.index > 0 {
                w.write_byte(b',');
            }
            encode_json_field(&f.value, w);
        }
        w.write_byte(b']');
        return;
    }
    let mut all_fast_prim = true;
    let mut max_row_bytes: usize = 16;
    inline for f in Reflect::fields(v) {
        if !f.has_meta("skip") {
            let fname = if f.has_meta("rename") {
                f.meta_str("rename")
            } else {
                f.name
            };
            if !is_fast_prim_val(&f.value) || !s1::is_clean_json_key(fname) {
                all_fast_prim = false;
            }
            max_row_bytes = max_row_bytes.wrapping_add(fname.len()).wrapping_add(28);
        }
    }
    if all_fast_prim && !w.pretty {
        w.ensure_room(max_row_bytes);
        let dst = w.out_ptr;
        let mut off = w.out_len;
        let mut first = true;
        inline for f in Reflect::fields(v) {
            if !f.has_meta("skip") {
                let fname = if f.has_meta("rename") {
                    f.meta_str("rename")
                } else {
                    f.name
                };
                if first {
                    off = unsafe write_open_brace_key_clean_at(dst, off, fname);
                } else {
                    off = unsafe write_comma_key_clean_at(dst, off, fname);
                }
                first = false;
                off = unsafe encode_fast_prim_at(&f.value, dst, off);
            }
        }
        if first {
            unsafe *(dst + off) = b'{';
            off = off.wrapping_add(1);
        }
        unsafe *(dst + off) = b'}';
        w.out_len = off.wrapping_add(1);
        return;
    }
    let mut first = true;
    inline for f in Reflect::fields(v) {
        if !f.has_meta("skip") {
            let fname = if f.has_meta("rename") {
                f.meta_str("rename")
            } else {
                f.name
            };
            if s1::is_clean_json_key(fname) {
                if first {
                    w.write_open_brace_key_clean(fname);
                } else {
                    w.write_comma_key_clean(fname);
                }
            } else {
                if first {
                    w.write_byte(b'{');
                } else {
                    w.write_byte(b',');
                }
                w.write_key(fname);
            }
            first = false;
            encode_json_field(&f.value, w);
        }
    }
    if first {
        w.write_byte(b'{');
    }
    w.write_byte(b'}');
}

/// Encode any reflectable struct, tuple, or enum `v` into `w` in binary wire format.
pub fn reflect_encode_bin<T>(v: &T, w: &mut BinWriter) {
    check_wire_safe::<T>();
    let ti = Reflect::type_info::<T>();
    if ti.kind == TypeTag::Enum {
        inline for var in Reflect::variants(v) {
            if var.is_active {
                w.write_u32(var.index as u32);
                inline for p in Reflect::payloads(var) {
                    encode_bin_field(&p.value, w);
                }
            }
        }
        return;
    }
    inline for f in Reflect::fields(v) {
        if !f.has_meta("skip") {
            encode_bin_field(&f.value, w);
        }
    }
}

fn write_unit_enum_tag<T>(u: &mut Uninit<T>, tag: i32) {
    let sz = Reflect::type_info::<T>().size;
    let p = ((&mut unsafe u.value) as *mut T) as *mut u8;
    if sz == 1 {
        unsafe ptr::write_unaligned::<u8>(p, tag as u8);
    } else if sz == 2 {
        unsafe ptr::write_unaligned::<i16>(p, tag as i16);
    } else if sz == 4 {
        unsafe ptr::write_unaligned::<i32>(p, tag);
    } else {
        unsafe ptr::write_unaligned::<i64>(p, tag);
    }
}

@noinline
fn reflect_decode_json_slow<'a, T>(
    r: &mut JsonReader<'a>,
    out: &mut Uninit<T>,
    spec_matched: usize,
    first_json_field: bool,
    failed_in: Option<WireError>,
) Result<T, WireError> {
    let mut failed = failed_in;
    let mut bits = FieldBits::new();
    let mut seen_non_skip: usize = 0;
    inline for f in Reflect::fields(&mut unsafe out.value) {
        if !f.has_meta("skip") {
            if seen_non_skip < spec_matched {
                bits.set(f.index);
            }
            seen_non_skip = seen_non_skip.wrapping_add(1);
        }
    }

    let mut obj_done = false;
    if failed.is_none() {
        let need_comma = !first_json_field;
        if !need_comma && r.peek() == Some(b'}') {
            let _ = r.expect_byte(b'}');
            obj_done = true;
        }
        if !obj_done {
            if need_comma {
                let nx = r.peek();
                if nx == Some(b',') {
                    let _ = r.expect_byte(b',');
                } else if nx == Some(b'}') {
                    let _ = r.expect_byte(b'}');
                    obj_done = true;
                } else {
                    failed = Some(WireError::new(WireErrorKind::UnexpectedToken, r.offset()));
                }
            }
            if !obj_done && failed.is_none() {
                let mut key_scratch = String::new();
                let src_all = r.source();
                loop {
                    let key_span = switch r.read_str_span(&mut key_scratch) {
                        Ok(k) => k,
                        Err(e) => {
                            failed = Some(e);
                            break;
                        },
                    };
                    if let Err(e) = r.expect_byte(b':') {
                        failed = Some(e);
                        break;
                    }
                    let key = switch key_span {
                        Some((ks, ke)) => src_all.slice(ks, ke),
                        None => key_scratch.as_str(),
                    };
                    let klen = key.len();
                    let mut matched = false;
                    inline for f in Reflect::fields(&mut unsafe out.value) {
                        if !f.has_meta("skip") {
                            let fname = if f.has_meta("rename") {
                                f.meta_str("rename")
                            } else {
                                f.name
                            };
                            if !matched && klen == fname.len() && key == fname {
                                matched = true;
                                if bits.get(f.index) {
                                    drop_in_place(&mut f.value);
                                    bits.clear(f.index);
                                }
                                switch decode_json_into(&mut f.value, r) {
                                    Ok(_) => bits.set(f.index),
                                    Err(e) => failed = Some(e),
                                }
                            }
                        }
                    }
                    if failed.is_some() {
                        break;
                    }
                    if !matched {
                        if let Err(e) = r.skip_value() {
                            failed = Some(e);
                            break;
                        }
                    }
                    let next = r.peek();
                    if next == Some(b',') {
                        let _ = r.expect_byte(b',');
                        continue;
                    }
                    if next == Some(b'}') {
                        let _ = r.expect_byte(b'}');
                        break;
                    }
                    failed = Some(WireError::new(WireErrorKind::UnexpectedToken, r.offset()));
                    break;
                }
            }
        }
    }
    if let Some(e) = failed {
        drop_marked_fields(out, &bits);
        r.leave();
        return Err(e);
    }
    let mut missing = false;
    inline for f in Reflect::fields(&mut unsafe out.value) {
        if f.has_meta("skip") {
            if !missing && !bits.get(f.index) {
                default_into(&mut f.value);
                bits.set(f.index);
            }
        } else if f.has_meta("default") {
            if !missing && !bits.get(f.index) {
                default_into(&mut f.value);
                bits.set(f.index);
            }
        } else {
            if !missing && !bits.get(f.index) {
                missing = true;
            }
        }
    }
    if missing {
        drop_marked_fields(out, &bits);
        r.leave();
        return Err(WireError::new(WireErrorKind::MissingField, r.offset()));
    }
    r.leave();
    return Ok(unsafe out.value);
}

/// Decode any reflectable struct (up to 256 fields), tuple, or unit enum from JSON reader `r`.
///
/// Errors: returns [`WireError`] and drops all partially initialized fields on failure.
pub fn reflect_decode_json<'a, T>(r: &mut JsonReader<'a>) Result<T, WireError> {
    check_wire_safe::<T>();
    let ti = Reflect::type_info::<T>();
    if ti.kind == TypeTag::Enum {
        // Unit enum: decode variant name string and write the matching discriminant tag.
        static_assert(!enum_has_payload::<T>(), "derived Decode covers structs, tuples, and unit enums; implement Decode manually for payload enums");
        let start = r.offset();
        let name = r.read_string()?;
        let mut out = Uninit::<T> { none: 0 };
        let mut matched = false;
        inline for var in Reflect::variants(&unsafe out.value) {
            let vname = if var.has_meta("rename") {
                var.meta_str("rename")
            } else {
                var.name
            };
            if !matched && name.as_str() == vname {
                write_unit_enum_tag(&mut out, var.tag);
                matched = true;
            }
        }
        if !matched {
            return Err(WireError::new(WireErrorKind::UnknownVariant, start));
        }
        return Ok(unsafe out.value);
    }
    if ti.kind == TypeTag::Tuple {
        // Tuple: decode positional JSON array elements, dropping the initialized prefix on error.
        r.enter()?;
        if let Err(e) = r.expect_byte(b'[') {
            r.leave();
            return Err(e);
        }
        let mut out = Uninit::<T> { none: 0 };
        let mut init: usize = 0;
        let mut failed: Option<WireError> = None;
        inline for f in Reflect::fields(&mut unsafe out.value) {
            if failed.is_none() {
                if f.index > 0 {
                    if let Err(e) = r.expect_byte(b',') {
                        failed = Some(e);
                    }
                }
                if failed.is_none() {
                    switch decode_json_into(&mut f.value, r) {
                        Ok(_) => init += 1,
                        Err(e) => failed = Some(e),
                    }
                }
            }
        }
        if let Some(e) = failed {
            drop_prefix_fields(&mut out, init);
            r.leave();
            return Err(e);
        }
        if let Err(e) = r.expect_byte(b']') {
            drop_prefix_fields(&mut out, init);
            r.leave();
            return Err(e);
        }
        r.leave();
        return Ok(unsafe out.value);
    }
    // Struct: single-pass schema-specialized decoder with:
    // 1) Compact declaration-order speculative fast path (zero FieldBits, zero String, zero skip_ws).
    // 2) Cold out-of-line fallback for out-of-order, missing/default, duplicate, unknown, or malformed objects.
    static_assert(Reflect::type_info::<T>().fields.len <= MAX_STRUCT_FIELDS, "derived Decode supports structs with at most 256 fields");
    r.enter()?;
    let p_in = r.src.ptr();
    let n_in = r.src.len();
    let mut out = Uninit::<T> { none: 0 };
    let mut all_fast_prim = true;
    let mut max_struct_bytes: usize = 32;
    inline for f in Reflect::fields(&mut unsafe out.value) {
        if !f.has_meta("skip") {
            let fname = if f.has_meta("rename") {
                f.meta_str("rename")
            } else {
                f.name
            };
            if !is_fast_prim_val(&f.value) || fname.len() > 24 || !s1::is_clean_json_key(fname) {
                all_fast_prim = false;
            }
            max_struct_bytes = max_struct_bytes.wrapping_add(fname.len()).wrapping_add(28);
        }
    }
    if all_fast_prim {
        let start_pos = r.pos;
        if likely(start_pos.wrapping_add(max_struct_bytes) <= n_in && unsafe *(p_in + start_pos) == b'{') {
            let (ok, pos) = unsafe decode_fast_prim_fields_at(&mut out.value, p_in, start_pos.wrapping_add(1));
            if likely(ok && unsafe *(p_in + pos) == b'}') {
                r.pos = pos.wrapping_add(1);
                r.leave();
                return Ok(unsafe out.value);
            }
        }
    }
    if likely(r.pos < n_in && unsafe *(p_in + r.pos) == b'{') {
        r.pos = r.pos.wrapping_add(1);
    } else if let Err(e) = r.expect_byte(b'{') {
        r.leave();
        return Err(e);
    }
    let mut failed: Option<WireError> = None;
    let mut spec_ok = true;
    let mut spec_matched: usize = 0;
    let mut first_json_field = true;
    inline for f in Reflect::fields(&mut unsafe out.value) {
        if !f.has_meta("skip") && spec_ok {
            let fname = if f.has_meta("rename") {
                f.meta_str("rename")
            } else {
                f.name
            };
            let hit = if first_json_field {
                r.try_match_key_colon(fname)
            } else {
                r.try_match_comma_key_colon(fname)
            };
            if likely(hit) {
                switch decode_json_into(&mut f.value, r) {
                    Ok(_) => {
                        spec_matched = spec_matched.wrapping_add(1);
                        first_json_field = false;
                    },
                    Err(e) => {
                        failed = Some(e);
                        spec_ok = false;
                    },
                }
            } else {
                spec_ok = false;
            }
        }
    }

    if likely(spec_ok) {
        let closed = if likely(r.pos < n_in && unsafe *(p_in + r.pos) == b'}') {
            r.pos = r.pos.wrapping_add(1);
            true
        } else if r.peek() == Some(b'}') {
            let _ = r.expect_byte(b'}');
            true
        } else {
            false
        };
        if likely(closed) {
            inline for f in Reflect::fields(&mut unsafe out.value) {
                if f.has_meta("skip") {
                    default_into(&mut f.value);
                }
            }
            r.leave();
            return Ok(unsafe out.value);
        }
    }

    return reflect_decode_json_slow(r, &mut out, spec_matched, first_json_field, failed);
}

/// Decode any reflectable struct (up to 256 fields), tuple, or unit enum from binary reader `r`.
///
/// Errors: returns [`WireError`] and drops all partially initialized fields on failure.
pub fn reflect_decode_bin<'a, T>(r: &mut BinReader<'a>) Result<T, WireError> {
    check_wire_safe::<T>();
    let ti = Reflect::type_info::<T>();
    if ti.kind == TypeTag::Enum {
        // Unit enum: read the u32 variant index and store its matching discriminant tag.
        static_assert(!enum_has_payload::<T>(), "derived Decode covers structs, tuples, and unit enums; implement Decode manually for payload enums");
        let start = r.offset();
        let idx = r.read_u32()?;
        let mut out = Uninit::<T> { none: 0 };
        let mut matched = false;
        inline for var in Reflect::variants(&unsafe out.value) {
            if !matched && var.index as u32 == idx {
                write_unit_enum_tag(&mut out, var.tag);
                matched = true;
            }
        }
        if !matched {
            return Err(WireError::new(WireErrorKind::UnknownVariant, start));
        }
        return Ok(unsafe out.value);
    }
    r.enter()?;
    let mut out = Uninit::<T> { none: 0 };
    let mut bits = FieldBits::new();
    let mut failed: Option<WireError> = None;
    // Struct/tuple: decode fields sequentially in declaration order, dropping initialized slots on error.
    static_assert(Reflect::type_info::<T>().fields.len <= MAX_STRUCT_FIELDS, "derived Decode supports structs with at most 256 fields");
    inline for f in Reflect::fields(&mut unsafe out.value) {
        if failed.is_none() {
            if f.has_meta("skip") {
                default_into(&mut f.value);
                bits.set(f.index);
            } else {
                switch decode_bin_into(&mut f.value, r) {
                    Ok(_) => bits.set(f.index),
                    Err(e) => failed = Some(e),
                }
            }
        }
    }
    if let Some(e) = failed {
        drop_marked_fields(&mut out, &bits);
        r.leave();
        return Err(e);
    }
    r.leave();
    return Ok(unsafe out.value);
}

extend bool as Encode {
    @always_inline
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        w.write_bool(*self);
    }

    fn encode_bin(self: &Self, w: &mut BinWriter) {
        w.write_bool(*self);
    }
}

extend bool as Decode {
    @always_inline
    fn decode_json<'a>(r: &mut JsonReader<'a>) Result<Self, WireError> {
        return r.read_bool();
    }

    fn decode_bin<'a>(r: &mut BinReader<'a>) Result<Self, WireError> {
        return r.read_bool();
    }
}

extend i8 as Encode {
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        w.write_i64(*self);
    }

    fn encode_bin(self: &Self, w: &mut BinWriter) {
        w.write_i8(*self);
    }
}

extend i8 as Decode {
    fn decode_json<'a>(r: &mut JsonReader<'a>) Result<Self, WireError> {
        let start = r.offset();
        let v = r.read_i64()?;
        if v < i8::MIN as i64 || v > i8::MAX as i64 {
            return Err(WireError::new(WireErrorKind::IntegerOverflow, start));
        }
        return Ok(v as i8);
    }

    fn decode_bin<'a>(r: &mut BinReader<'a>) Result<Self, WireError> {
        return r.read_i8();
    }
}

extend i16 as Encode {
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        w.write_i64(*self);
    }

    fn encode_bin(self: &Self, w: &mut BinWriter) {
        w.write_i16(*self);
    }
}

extend i16 as Decode {
    fn decode_json<'a>(r: &mut JsonReader<'a>) Result<Self, WireError> {
        let start = r.offset();
        let v = r.read_i64()?;
        if v < i16::MIN as i64 || v > i16::MAX as i64 {
            return Err(WireError::new(WireErrorKind::IntegerOverflow, start));
        }
        return Ok(v as i16);
    }

    fn decode_bin<'a>(r: &mut BinReader<'a>) Result<Self, WireError> {
        return r.read_i16();
    }
}

extend i32 as Encode {
    @always_inline
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        w.write_i64(*self);
    }

    fn encode_bin(self: &Self, w: &mut BinWriter) {
        w.write_i32(*self);
    }
}

extend i32 as Decode {
    @always_inline
    fn decode_json<'a>(r: &mut JsonReader<'a>) Result<Self, WireError> {
        let start = r.offset();
        let v = r.read_i64()?;
        if v < i32::MIN as i64 || v > i32::MAX as i64 {
            return Err(WireError::new(WireErrorKind::IntegerOverflow, start));
        }
        return Ok(v as i32);
    }

    fn decode_bin<'a>(r: &mut BinReader<'a>) Result<Self, WireError> {
        return r.read_i32();
    }
}

extend i64 as Encode {
    @always_inline
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        w.write_i64(*self);
    }

    fn encode_bin(self: &Self, w: &mut BinWriter) {
        w.write_i64(*self);
    }
}

extend i64 as Decode {
    @always_inline
    fn decode_json<'a>(r: &mut JsonReader<'a>) Result<Self, WireError> {
        return r.read_i64();
    }

    fn decode_bin<'a>(r: &mut BinReader<'a>) Result<Self, WireError> {
        return r.read_i64();
    }
}

extend isize as Encode {
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        w.write_i64((*self) as i64);
    }

    fn encode_bin(self: &Self, w: &mut BinWriter) {
        w.write_i64((*self) as i64);
    }
}

extend isize as Decode {
    fn decode_json<'a>(r: &mut JsonReader<'a>) Result<Self, WireError> {
        let start = r.offset();
        let v = r.read_i64()?;
        if v < isize::MIN as i64 || v > isize::MAX as i64 {
            return Err(WireError::new(WireErrorKind::IntegerOverflow, start));
        }
        return Ok(v as isize);
    }

    fn decode_bin<'a>(r: &mut BinReader<'a>) Result<Self, WireError> {
        let start = r.offset();
        let v = r.read_i64()?;
        if v < isize::MIN as i64 || v > isize::MAX as i64 {
            return Err(WireError::new(WireErrorKind::IntegerOverflow, start));
        }
        return Ok(v as isize);
    }
}

extend u8 as Encode {
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        w.write_u64(*self);
    }

    fn encode_bin(self: &Self, w: &mut BinWriter) {
        w.write_u8(*self);
    }
}

extend u8 as Decode {
    fn decode_json<'a>(r: &mut JsonReader<'a>) Result<Self, WireError> {
        let start = r.offset();
        let v = r.read_u64()?;
        if v > u8::MAX as u64 {
            return Err(WireError::new(WireErrorKind::IntegerOverflow, start));
        }
        return Ok(v as u8);
    }

    fn decode_bin<'a>(r: &mut BinReader<'a>) Result<Self, WireError> {
        return r.read_u8();
    }
}

extend u16 as Encode {
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        w.write_u64(*self);
    }

    fn encode_bin(self: &Self, w: &mut BinWriter) {
        w.write_u16(*self);
    }
}

extend u16 as Decode {
    fn decode_json<'a>(r: &mut JsonReader<'a>) Result<Self, WireError> {
        let start = r.offset();
        let v = r.read_u64()?;
        if v > u16::MAX as u64 {
            return Err(WireError::new(WireErrorKind::IntegerOverflow, start));
        }
        return Ok(v as u16);
    }

    fn decode_bin<'a>(r: &mut BinReader<'a>) Result<Self, WireError> {
        return r.read_u16();
    }
}

extend u32 as Encode {
    @always_inline
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        w.write_u64(*self);
    }

    fn encode_bin(self: &Self, w: &mut BinWriter) {
        w.write_u32(*self);
    }
}

extend u32 as Decode {
    @always_inline
    fn decode_json<'a>(r: &mut JsonReader<'a>) Result<Self, WireError> {
        let start = r.offset();
        let v = r.read_u64()?;
        if v > u32::MAX as u64 {
            return Err(WireError::new(WireErrorKind::IntegerOverflow, start));
        }
        return Ok(v as u32);
    }

    fn decode_bin<'a>(r: &mut BinReader<'a>) Result<Self, WireError> {
        return r.read_u32();
    }
}

extend u64 as Encode {
    @always_inline
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        w.write_u64(*self);
    }

    fn encode_bin(self: &Self, w: &mut BinWriter) {
        w.write_u64(*self);
    }
}

extend u64 as Decode {
    @always_inline
    fn decode_json<'a>(r: &mut JsonReader<'a>) Result<Self, WireError> {
        return r.read_u64();
    }

    fn decode_bin<'a>(r: &mut BinReader<'a>) Result<Self, WireError> {
        return r.read_u64();
    }
}

extend usize as Encode {
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        w.write_u64((*self) as u64);
    }

    fn encode_bin(self: &Self, w: &mut BinWriter) {
        w.write_u64((*self) as u64);
    }
}

extend usize as Decode {
    fn decode_json<'a>(r: &mut JsonReader<'a>) Result<Self, WireError> {
        let start = r.offset();
        let v = r.read_u64()?;
        if v > usize::MAX as u64 {
            return Err(WireError::new(WireErrorKind::IntegerOverflow, start));
        }
        return Ok(v as usize);
    }

    fn decode_bin<'a>(r: &mut BinReader<'a>) Result<Self, WireError> {
        let start = r.offset();
        let v = r.read_u64()?;
        if v > usize::MAX as u64 {
            return Err(WireError::new(WireErrorKind::IntegerOverflow, start));
        }
        return Ok(v as usize);
    }
}

extend f32 as Encode {
    @always_inline
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        w.write_f32(*self);
    }

    fn encode_bin(self: &Self, w: &mut BinWriter) {
        w.write_f32(*self);
    }
}

extend f32 as Decode {
    @always_inline
    fn decode_json<'a>(r: &mut JsonReader<'a>) Result<Self, WireError> {
        return r.read_f32();
    }

    fn decode_bin<'a>(r: &mut BinReader<'a>) Result<Self, WireError> {
        return r.read_f32();
    }
}

extend f64 as Encode {
    @always_inline
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        w.write_f64(*self);
    }

    fn encode_bin(self: &Self, w: &mut BinWriter) {
        w.write_f64(*self);
    }
}

extend f64 as Decode {
    @always_inline
    fn decode_json<'a>(r: &mut JsonReader<'a>) Result<Self, WireError> {
        return r.read_f64();
    }

    fn decode_bin<'a>(r: &mut BinReader<'a>) Result<Self, WireError> {
        return r.read_f64();
    }
}

extend str as Encode {
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        w.write_str(*self);
    }

    fn encode_bin(self: &Self, w: &mut BinWriter) {
        w.write_str(*self);
    }
}

extend String as Encode {
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        w.write_str(self.as_str());
    }

    fn encode_bin(self: &Self, w: &mut BinWriter) {
        w.write_str(self.as_str());
    }
}

extend String as Decode {
    fn decode_json<'a>(r: &mut JsonReader<'a>) Result<Self, WireError> {
        return r.read_string();
    }

    fn decode_bin<'a>(r: &mut BinReader<'a>) Result<Self, WireError> {
        return r.read_string();
    }
}

extend<T: Encode> Option<T> as Encode {
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        switch self {
            Some(v) => v.encode_json(w),
            None => w.write_null(),
        }
    }

    fn encode_bin(self: &Self, w: &mut BinWriter) {
        switch self {
            Some(v) => {
                w.write_u8(1);
                v.encode_bin(w);
            },
            None => w.write_u8(0),
        }
    }
}

extend<T: Decode> Option<T> as Decode {
    fn decode_json<'a>(r: &mut JsonReader<'a>) Result<Self, WireError> {
        if r.try_read_null() {
            return Ok(Option::<T>::None);
        }
        let v = T::decode_json(r)?;
        return Ok(Some(v));
    }

    fn decode_bin<'a>(r: &mut BinReader<'a>) Result<Self, WireError> {
        let start = r.offset();
        let tag = r.read_u8()?;
        if tag == 0 {
            return Ok(Option::<T>::None);
        }
        if tag == 1 {
            let v = T::decode_bin(r)?;
            return Ok(Some(v));
        }
        return Err(WireError::new(WireErrorKind::UnknownVariant, start));
    }
}

extend<T: Encode, E: Encode> Result<T, E> as Encode {
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        w.write_byte(b'{');
        switch self {
            Ok(v) => {
                w.write_key("Ok");
                v.encode_json(w);
            },
            Err(e) => {
                w.write_key("Err");
                e.encode_json(w);
            },
        }
        w.write_byte(b'}');
    }

    fn encode_bin(self: &Self, w: &mut BinWriter) {
        switch self {
            Ok(v) => {
                w.write_u8(0);
                v.encode_bin(w);
            },
            Err(e) => {
                w.write_u8(1);
                e.encode_bin(w);
            },
        }
    }
}

extend<T: Decode, E: Decode> Result<T, E> as Decode {
    fn decode_json<'a>(r: &mut JsonReader<'a>) Result<Self, WireError> {
        r.enter()?;
        if let Err(e) = r.expect_byte(b'{') {
            r.leave();
            return Err(e);
        }
        let kstart = r.offset();
        let key = switch r.read_string() {
            Ok(k) => k,
            Err(e) => {
                r.leave();
                return Err(e);
            },
        };
        if let Err(e) = r.expect_byte(b':') {
            r.leave();
            return Err(e);
        }
        if key.as_str() == "Ok" {
            let v = switch T::decode_json(r) {
                Ok(x) => x,
                Err(e) => {
                    r.leave();
                    return Err(e);
                },
            };
            if let Err(e) = r.expect_byte(b'}') {
                r.leave();
                return Err(e);
            }
            r.leave();
            return Ok(Result::<T, E>::Ok(v));
        }
        if key.as_str() == "Err" {
            let ev = switch E::decode_json(r) {
                Ok(x) => x,
                Err(e) => {
                    r.leave();
                    return Err(e);
                },
            };
            if let Err(e) = r.expect_byte(b'}') {
                r.leave();
                return Err(e);
            }
            r.leave();
            return Ok(Result::<T, E>::Err(ev));
        }
        r.leave();
        return Err(WireError::new(WireErrorKind::UnknownVariant, kstart));
    }

    fn decode_bin<'a>(r: &mut BinReader<'a>) Result<Self, WireError> {
        let start = r.offset();
        let tag = r.read_u8()?;
        if tag == 0 {
            let v = T::decode_bin(r)?;
            return Ok(Result::<T, E>::Ok(v));
        }
        if tag == 1 {
            let ev = E::decode_bin(r)?;
            return Ok(Result::<T, E>::Err(ev));
        }
        return Err(WireError::new(WireErrorKind::UnknownVariant, start));
    }
}

extend<T: Encode> Box<T> as Encode {
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        (**self).encode_json(w);
    }

    fn encode_bin(self: &Self, w: &mut BinWriter) {
        (**self).encode_bin(w);
    }
}

extend<T: Decode> Box<T> as Decode {
    fn decode_json<'a>(r: &mut JsonReader<'a>) Result<Self, WireError> {
        let v = T::decode_json(r)?;
        return Ok(Box::new(v));
    }

    fn decode_bin<'a>(r: &mut BinReader<'a>) Result<Self, WireError> {
        let v = T::decode_bin(r)?;
        return Ok(Box::new(v));
    }
}

extend<T: Encode> Slice<T> as Encode {
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        let len = self.len();
        if len == 0 {
            w.ensure_room(2);
            let pos = w.out_len;
            unsafe ptr::write_unaligned::<u16>(w.out_ptr + pos, 0x5D5Bu16);
            w.out_len = pos.wrapping_add(2);
            return;
        }
        let ti = Reflect::type_info::<T>();
        if ti.kind == TypeTag::Struct && ti.fields.len > 0 {
            let dummy = Uninit::<T> { none: 0 };
            let mut all_fast_prim = true;
            let mut has_non_skip = false;
            let mut max_row_bytes: usize = 16;
            let mut est_row_bytes: usize = 4;
            inline for f in Reflect::fields(&unsafe dummy.value) {
                if !f.has_meta("skip") {
                    has_non_skip = true;
                    let fname = if f.has_meta("rename") {
                        f.meta_str("rename")
                    } else {
                        f.name
                    };
                    if !is_fast_prim_val(&f.value) || !s1::is_clean_json_key(fname) {
                        all_fast_prim = false;
                    }
                    max_row_bytes = max_row_bytes.wrapping_add(fname.len()).wrapping_add(4).wrapping_add(
                        fast_prim_max_bytes(&f.value),
                    );
                    est_row_bytes = est_row_bytes.wrapping_add(fname.len()).wrapping_add(4).wrapping_add(
                        fast_prim_est_bytes(&f.value),
                    );
                }
            }
            if all_fast_prim && has_non_skip && !w.pretty {
                let init_need = len.wrapping_mul(est_row_bytes).wrapping_add(max_row_bytes).wrapping_add(48);
                w.reserve(init_need);
                let mut dst = w.out_ptr;
                let mut off = w.out_len;
                let mut cap = w.out_cap;
                let src_ptr: *const T = self.ptr;
                unsafe *(dst + off) = b'[';
                off = off.wrapping_add(1);
                // Emit row 0 starting with `{"k0":...` (closing `}` merged into next row's `},{"k0":` or final `}]`).
                {
                    let elem0: &T = unsafe &*src_ptr;
                    let mut first = true;
                    inline for f in Reflect::fields(elem0) {
                        if !f.has_meta("skip") {
                            let fname = if f.has_meta("rename") {
                                f.meta_str("rename")
                            } else {
                                f.name
                            };
                            if first {
                                off = unsafe write_open_brace_key_clean_at(dst, off, fname);
                            } else {
                                off = unsafe write_comma_key_clean_at(dst, off, fname);
                            }
                            first = false;
                            off = unsafe encode_fast_prim_at(&f.value, dst, off);
                        }
                    }
                }
                let mut i: usize = 1;
                while i < len {
                    let guard = max_row_bytes.wrapping_add(32);
                    if unlikely(off.wrapping_add(guard) > cap) {
                        w.out_len = off;
                        let rem = len.wrapping_sub(i);
                        let grow_need = rem.wrapping_mul(est_row_bytes).wrapping_add(guard);
                        w.grow_slow(grow_need);
                        dst = w.out_ptr;
                        off = w.out_len;
                        cap = w.out_cap;
                    }
                    let room = cap.wrapping_sub(off).wrapping_sub(32);
                    let batch = room / max_row_bytes;
                    let mut end = i.wrapping_add(batch);
                    if end > len {
                        end = len;
                    }
                    while i < end {
                        let elem: &T = unsafe &*(src_ptr + i);
                        let mut first = true;
                        inline for f in Reflect::fields(elem) {
                            if !f.has_meta("skip") {
                                let fname = if f.has_meta("rename") {
                                    f.meta_str("rename")
                                } else {
                                    f.name
                                };
                                if first {
                                    off = unsafe write_brace_comma_brace_key_clean_at(dst, off, fname);
                                } else {
                                    off = unsafe write_comma_key_clean_at(dst, off, fname);
                                }
                                first = false;
                                off = unsafe encode_fast_prim_at(&f.value, dst, off);
                            }
                        }
                        i = i.wrapping_add(1);
                    }
                }
                unsafe ptr::write_unaligned::<u16>(dst + off, 0x5D7Du16);
                w.out_len = off.wrapping_add(2);
                return;
            }
        }
        let est_per = sizeof(T) * 2 + 24;
        w.reserve(len * est_per + 2);
        w.write_byte(b'[');
        for i in 0..len {
            if i > 0 {
                w.write_byte(b',');
            }
            self[i].encode_json(w);
        }
        w.write_byte(b']');
    }

    fn encode_bin(self: &Self, w: &mut BinWriter) {
        w.write_u64(self.len() as u64);
        for i in 0..self.len() {
            self[i].encode_bin(w);
        }
    }
}

extend<T: Encode> Vector<T> as Encode {
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        self.as_slice().encode_json(w);
    }

    fn encode_bin(self: &Self, w: &mut BinWriter) {
        self.as_slice().encode_bin(w);
    }
}

extend<T: Decode> Vector<T> as Decode {
    fn decode_json<'a>(r: &mut JsonReader<'a>) Result<Self, WireError> {
        r.enter()?;
        if let Err(e) = r.expect_byte(b'[') {
            r.leave();
            return Err(e);
        }
        if r.peek() == Some(b']') {
            let _ = r.expect_byte(b']');
            r.leave();
            return Ok(Vector::<T>::new());
        }
        let mut out = if r.depth == 1 {
            let rem = r.src.len().wrapping_sub(r.pos);
            let est_per = if sizeof(T) > 8 {
                sizeof(T) + 24
            } else {
                16
            };
            let est = rem / est_per;
            if est > 4 {
                Vector::<T>::with_capacity(est)
            } else {
                Vector::<T>::with_capacity(4)
            }
        } else {
            Vector::<T>::with_capacity(4)
        };
        let dummy_elem = Uninit::<T> { none: 0 };
        if is_fast_prim_val(&unsafe dummy_elem.value) {
            let p_in = r.src.ptr();
            let n_in = r.src.len();
            if likely(n_in >= 32) {
                let safe_end = n_in.wrapping_sub(32);
                let mut pos = r.pos;
                let mut out_ptr = out.as_mut_ptr();
                let mut out_len: usize = 0;
                let mut out_cap = out.capacity();
                while pos <= safe_end {
                    if unlikely(out_len == out_cap) {
                        unsafe out.set_len(out_len);
                        out.reserve(out_cap);
                        out_ptr = out.as_mut_ptr();
                        out_cap = out.capacity();
                    }
                    let dst_elem: &mut T = unsafe &mut *(out_ptr + out_len);
                    let (ok, end_cur) = unsafe decode_fast_prim_at(dst_elem, p_in, pos);
                    if unlikely(!ok) {
                        break;
                    }
                    out_len = out_len.wrapping_add(1);
                    let sep_b = unsafe *(p_in + end_cur);
                    if likely(sep_b == b',') {
                        pos = end_cur.wrapping_add(1);
                        continue;
                    }
                    if sep_b == b']' {
                        unsafe out.set_len(out_len);
                        r.pos = end_cur.wrapping_add(1);
                        r.leave();
                        return Ok(out);
                    }
                    unsafe out.set_len(out_len);
                    r.pos = end_cur;
                    let sep2 = r.consume_array_sep();
                    if likely(sep2 == 1u8) {
                        pos = r.pos;
                        continue;
                    }
                    if sep2 == 2u8 {
                        r.leave();
                        return Ok(out);
                    }
                    r.leave();
                    return Err(WireError::new(WireErrorKind::UnexpectedToken, r.offset()));
                }
                unsafe out.set_len(out_len);
                r.pos = pos;
            }
        }
        if is_fast_prim_struct::<T>() && r.depth < MAX_DEPTH {
            let p_in = r.src.ptr();
            let n_in = r.src.len();
            let max_struct_bytes = fast_prim_struct_max_bytes::<T>();
            if likely(n_in >= max_struct_bytes) {
                let safe_end = n_in.wrapping_sub(max_struct_bytes);
                let mut pos = r.pos;
                let mut out_ptr = out.as_mut_ptr();
                let mut out_len: usize = 0;
                let mut out_cap = out.capacity();
                if likely(pos <= safe_end && unsafe *(p_in + pos) == b'{') {
                    let mut cur = pos.wrapping_add(1);
                    loop {
                        if unlikely(out_len == out_cap) {
                            unsafe out.set_len(out_len);
                            out.reserve(out_cap);
                            out_ptr = out.as_mut_ptr();
                            out_cap = out.capacity();
                        }
                        let dst_elem: &mut T = unsafe &mut *(out_ptr + out_len);
                        let (ok, end_cur) = unsafe decode_fast_prim_fields_at(dst_elem, p_in, cur);
                        if unlikely(!ok) {
                            break;
                        }
                        let tail = unsafe ptr::read_unaligned::<u32>(p_in + end_cur);
                        if likely((tail & 0x00FF_FFFFu32) == 0x007B_2C7Du32) {
                            out_len = out_len.wrapping_add(1);
                            pos = end_cur.wrapping_add(2);
                            if likely(pos <= safe_end) {
                                cur = end_cur.wrapping_add(3);
                                continue;
                            }
                            break;
                        }
                        if unlikely(tail as u8 != b'}') {
                            break;
                        }
                        out_len = out_len.wrapping_add(1);
                        let after_brace = end_cur.wrapping_add(1);
                        let sep = (tail >> 8u32) as u8;
                        if sep == b']' {
                            unsafe out.set_len(out_len);
                            r.pos = after_brace.wrapping_add(1);
                            r.leave();
                            return Ok(out);
                        }
                        unsafe out.set_len(out_len);
                        r.pos = after_brace;
                        let sep2 = r.consume_array_sep();
                        if likely(sep2 == 1u8) {
                            pos = r.pos;
                            if likely(pos <= safe_end && unsafe *(p_in + pos) == b'{') {
                                cur = pos.wrapping_add(1);
                                continue;
                            }
                            break;
                        }
                        if sep2 == 2u8 {
                            r.leave();
                            return Ok(out);
                        }
                        r.leave();
                        return Err(WireError::new(WireErrorKind::UnexpectedToken, r.offset()));
                    }
                }
                unsafe out.set_len(out_len);
                r.pos = pos;
            }
        }
        loop {
            let elem = switch T::decode_json(r) {
                Ok(v) => v,
                Err(e) => {
                    r.leave();
                    return Err(e);
                },
            };
            out.push(elem);
            let sep = r.consume_array_sep();
            if likely(sep == 1u8) {
                continue;
            }
            if sep == 2u8 {
                r.leave();
                return Ok(out);
            }
            r.leave();
            return Err(WireError::new(WireErrorKind::UnexpectedToken, r.offset()));
        }
    }

    fn decode_bin<'a>(r: &mut BinReader<'a>) Result<Self, WireError> {
        r.enter()?;
        let start = r.offset();
        let count_u64 = switch r.read_u64() {
            Ok(n) => n,
            Err(e) => {
                r.leave();
                return Err(e);
            },
        };
        if count_u64 > usize::MAX as u64 {
            r.leave();
            return Err(WireError::new(WireErrorKind::IntegerOverflow, start));
        }
        let n = count_u64 as usize;
        let mut out = Vector::<T>::new();
        for _ in 0..n {
            let elem = switch T::decode_bin(r) {
                Ok(v) => v,
                Err(e) => {
                    r.leave();
                    return Err(e);
                },
            };
            out.push(elem);
        }
        r.leave();
        return Ok(out);
    }
}

extend<T: Encode, const N: usize> Array<T, N> as Encode {
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        w.write_byte(b'[');
        for i in 0..N {
            if i > 0 {
                w.write_byte(b',');
            }
            self[i].encode_json(w);
        }
        w.write_byte(b']');
    }

    fn encode_bin(self: &Self, w: &mut BinWriter) {
        for i in 0..N {
            self[i].encode_bin(w);
        }
    }
}

extend<T: Decode, const N: usize> Array<T, N> as Decode {
    fn decode_json<'a>(r: &mut JsonReader<'a>) Result<Self, WireError> {
        r.enter()?;
        if let Err(e) = r.expect_byte(b'[') {
            r.leave();
            return Err(e);
        }
        let mut raw = Uninit::<Array<T, N>> { none: 0 };
        let base = ((&mut unsafe raw.value) as *mut Array<T, N>) as *mut T;
        let mut init: usize = 0;
        let mut failed: Option<WireError> = None;
        for i in 0..N {
            if i > 0 {
                if let Err(e) = r.expect_byte(b',') {
                    failed = Some(e);
                    break;
                }
            }
            switch T::decode_json(r) {
                Ok(v) => {
                    unsafe ptr::write_unaligned::<T>((base + i) as *mut u8, v);
                    init += 1;
                },
                Err(e) => {
                    failed = Some(e);
                    break;
                },
            }
        }
        if let Some(e) = failed {
            for k in 0..init {
                let _ = unsafe ptr::read_unaligned::<T>((base + k) as *const u8);
            }
            r.leave();
            return Err(e);
        }
        if let Err(e) = r.expect_byte(b']') {
            for k in 0..init {
                let _ = unsafe ptr::read_unaligned::<T>((base + k) as *const u8);
            }
            r.leave();
            return Err(e);
        }
        r.leave();
        return Ok(unsafe raw.value);
    }

    fn decode_bin<'a>(r: &mut BinReader<'a>) Result<Self, WireError> {
        r.enter()?;
        let mut raw = Uninit::<Array<T, N>> { none: 0 };
        let base = ((&mut unsafe raw.value) as *mut Array<T, N>) as *mut T;
        let mut init: usize = 0;
        let mut failed: Option<WireError> = None;
        for i in 0..N {
            switch T::decode_bin(r) {
                Ok(v) => {
                    unsafe ptr::write_unaligned::<T>((base + i) as *mut u8, v);
                    init += 1;
                },
                Err(e) => {
                    failed = Some(e);
                    break;
                },
            }
        }
        if let Some(e) = failed {
            for k in 0..init {
                let _ = unsafe ptr::read_unaligned::<T>((base + k) as *const u8);
            }
            r.leave();
            return Err(e);
        }
        r.leave();
        return Ok(unsafe raw.value);
    }
}

extend Unit as Encode {
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        w.write_null();
    }

    fn encode_bin(self: &Self, _w: &mut BinWriter) {}
}

extend Unit as Decode {
    fn decode_json<'a>(r: &mut JsonReader<'a>) Result<Self, WireError> {
        r.expect_lit("null")?;
        return Ok(Unit {});
    }

    fn decode_bin<'a>(_r: &mut BinReader<'a>) Result<Self, WireError> {
        return Ok(Unit {});
    }
}

extend<V: Encode, const N: usize, A: Allocator, S: BuildHasher> smap::SmallMap<String, V, N, A, S> as Encode {
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        w.write_byte(b'{');
        let mut first = true;
        let mut it = self.iter();
        while let Some((k, v)) = it.next() {
            if !first {
                w.write_byte(b',');
            }
            first = false;
            w.write_key(k.as_str());
            v.encode_json(w);
        }
        w.write_byte(b'}');
    }

    fn encode_bin(self: &Self, w: &mut BinWriter) {
        w.write_u64(self.len() as u64);
        let mut it = self.iter();
        while let Some((k, v)) = it.next() {
            w.write_str(k.as_str());
            v.encode_bin(w);
        }
    }
}

extend<V: Encode, const N: usize, A: Allocator, S: BuildHasher> smap::SmallMap<str, V, N, A, S> as Encode {
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        w.write_byte(b'{');
        let mut first = true;
        let mut it = self.iter();
        while let Some((k, v)) = it.next() {
            if !first {
                w.write_byte(b',');
            }
            first = false;
            w.write_key(*k);
            v.encode_json(w);
        }
        w.write_byte(b'}');
    }

    fn encode_bin(self: &Self, w: &mut BinWriter) {
        w.write_u64(self.len() as u64);
        let mut it = self.iter();
        while let Some((k, v)) = it.next() {
            w.write_str(*k);
            v.encode_bin(w);
        }
    }
}

extend<V: Decode, const N: usize, A: Allocator + Default, S: BuildHasher + Default> smap::SmallMap<String, V, N, A, S> as Decode {
    fn decode_json<'a>(r: &mut JsonReader<'a>) Result<Self, WireError> {
        r.enter()?;
        if let Err(e) = r.expect_byte(b'{') {
            r.leave();
            return Err(e);
        }
        let mut out = smap::SmallMap::<String, V, N, A, S>::new();
        if r.peek() == Some(b'}') {
            let _ = r.expect_byte(b'}');
            r.leave();
            return Ok(out);
        }
        loop {
            let key = switch r.read_string() {
                Ok(k) => k,
                Err(e) => {
                    r.leave();
                    return Err(e);
                },
            };
            if let Err(e) = r.expect_byte(b':') {
                r.leave();
                return Err(e);
            }
            let val = switch V::decode_json(r) {
                Ok(v) => v,
                Err(e) => {
                    r.leave();
                    return Err(e);
                },
            };
            out.insert(key, val);
            let next = r.peek();
            if next == Some(b',') {
                let _ = r.expect_byte(b',');
                continue;
            }
            if next == Some(b'}') {
                let _ = r.expect_byte(b'}');
                r.leave();
                return Ok(out);
            }
            r.leave();
            return Err(WireError::new(WireErrorKind::UnexpectedToken, r.offset()));
        }
    }

    fn decode_bin<'a>(r: &mut BinReader<'a>) Result<Self, WireError> {
        r.enter()?;
        let start = r.offset();
        let count_u64 = switch r.read_u64() {
            Ok(n) => n,
            Err(e) => {
                r.leave();
                return Err(e);
            },
        };
        if count_u64 > usize::MAX as u64 {
            r.leave();
            return Err(WireError::new(WireErrorKind::IntegerOverflow, start));
        }
        let mut out = smap::SmallMap::<String, V, N, A, S>::new();
        for _ in 0..count_u64 as usize {
            let key = switch r.read_string() {
                Ok(k) => k,
                Err(e) => {
                    r.leave();
                    return Err(e);
                },
            };
            let val = switch V::decode_bin(r) {
                Ok(v) => v,
                Err(e) => {
                    r.leave();
                    return Err(e);
                },
            };
            out.insert(key, val);
        }
        r.leave();
        return Ok(out);
    }
}

extend<V: Encode, A: Allocator, S: BuildHasher> Map<String, V, A, S> as Encode {
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        w.write_byte(b'{');
        let mut first = true;
        let mut it = self.iter();
        while let Some((k, v)) = it.next() {
            if !first {
                w.write_byte(b',');
            }
            first = false;
            w.write_key(k.as_str());
            v.encode_json(w);
        }
        w.write_byte(b'}');
    }

    fn encode_bin(self: &Self, w: &mut BinWriter) {
        w.write_u64(self.len() as u64);
        let mut it = self.iter();
        while let Some((k, v)) = it.next() {
            w.write_str(k.as_str());
            v.encode_bin(w);
        }
    }
}

extend<V: Encode, A: Allocator, S: BuildHasher> Map<str, V, A, S> as Encode {
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        w.write_byte(b'{');
        let mut first = true;
        let mut it = self.iter();
        while let Some((k, v)) = it.next() {
            if !first {
                w.write_byte(b',');
            }
            first = false;
            w.write_key(*k);
            v.encode_json(w);
        }
        w.write_byte(b'}');
    }

    fn encode_bin(self: &Self, w: &mut BinWriter) {
        w.write_u64(self.len() as u64);
        let mut it = self.iter();
        while let Some((k, v)) = it.next() {
            w.write_str(*k);
            v.encode_bin(w);
        }
    }
}

extend<V: Decode, A: Allocator + Default, S: BuildHasher + Default> Map<String, V, A, S> as Decode {
    fn decode_json<'a>(r: &mut JsonReader<'a>) Result<Self, WireError> {
        r.enter()?;
        if let Err(e) = r.expect_byte(b'{') {
            r.leave();
            return Err(e);
        }
        let mut out = Map::<String, V, A, S>::new();
        if r.peek() == Some(b'}') {
            let _ = r.expect_byte(b'}');
            r.leave();
            return Ok(out);
        }
        loop {
            let key = switch r.read_string() {
                Ok(k) => k,
                Err(e) => {
                    r.leave();
                    return Err(e);
                },
            };
            if let Err(e) = r.expect_byte(b':') {
                r.leave();
                return Err(e);
            }
            let val = switch V::decode_json(r) {
                Ok(v) => v,
                Err(e) => {
                    r.leave();
                    return Err(e);
                },
            };
            out.insert(key, val);
            let next = r.peek();
            if next == Some(b',') {
                let _ = r.expect_byte(b',');
                continue;
            }
            if next == Some(b'}') {
                let _ = r.expect_byte(b'}');
                r.leave();
                return Ok(out);
            }
            r.leave();
            return Err(WireError::new(WireErrorKind::UnexpectedToken, r.offset()));
        }
    }

    fn decode_bin<'a>(r: &mut BinReader<'a>) Result<Self, WireError> {
        r.enter()?;
        let start = r.offset();
        let count_u64 = switch r.read_u64() {
            Ok(n) => n,
            Err(e) => {
                r.leave();
                return Err(e);
            },
        };
        if count_u64 > usize::MAX as u64 {
            r.leave();
            return Err(WireError::new(WireErrorKind::IntegerOverflow, start));
        }
        let mut out = Map::<String, V, A, S>::new();
        for _ in 0..count_u64 as usize {
            let key = switch r.read_string() {
                Ok(k) => k,
                Err(e) => {
                    r.leave();
                    return Err(e);
                },
            };
            let val = switch V::decode_bin(r) {
                Ok(v) => v,
                Err(e) => {
                    r.leave();
                    return Err(e);
                },
            };
            out.insert(key, val);
        }
        r.leave();
        return Ok(out);
    }
}

extend<V: Encode, A: Allocator> btree::BTreeMap<String, V, A> as Encode {
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        w.write_byte(b'{');
        let mut first = true;
        let mut it = self.iter();
        while let Some((k, v)) = it.next() {
            if !first {
                w.write_byte(b',');
            }
            first = false;
            w.write_key(k.as_str());
            v.encode_json(w);
        }
        w.write_byte(b'}');
    }

    fn encode_bin(self: &Self, w: &mut BinWriter) {
        w.write_u64(self.len() as u64);
        let mut it = self.iter();
        while let Some((k, v)) = it.next() {
            w.write_str(k.as_str());
            v.encode_bin(w);
        }
    }
}

extend<V: Encode, A: Allocator> btree::BTreeMap<str, V, A> as Encode {
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        w.write_byte(b'{');
        let mut first = true;
        let mut it = self.iter();
        while let Some((k, v)) = it.next() {
            if !first {
                w.write_byte(b',');
            }
            first = false;
            w.write_key(*k);
            v.encode_json(w);
        }
        w.write_byte(b'}');
    }

    fn encode_bin(self: &Self, w: &mut BinWriter) {
        w.write_u64(self.len() as u64);
        let mut it = self.iter();
        while let Some((k, v)) = it.next() {
            w.write_str(*k);
            v.encode_bin(w);
        }
    }
}

extend<V: Decode, A: Allocator + Default> btree::BTreeMap<String, V, A> as Decode {
    fn decode_json<'a>(r: &mut JsonReader<'a>) Result<Self, WireError> {
        r.enter()?;
        if let Err(e) = r.expect_byte(b'{') {
            r.leave();
            return Err(e);
        }
        let mut out = btree::BTreeMap::<String, V, A>::new();
        if r.peek() == Some(b'}') {
            let _ = r.expect_byte(b'}');
            r.leave();
            return Ok(out);
        }
        loop {
            let key = switch r.read_string() {
                Ok(k) => k,
                Err(e) => {
                    r.leave();
                    return Err(e);
                },
            };
            if let Err(e) = r.expect_byte(b':') {
                r.leave();
                return Err(e);
            }
            let val = switch V::decode_json(r) {
                Ok(v) => v,
                Err(e) => {
                    r.leave();
                    return Err(e);
                },
            };
            let _ = out.insert(key, val);
            let next = r.peek();
            if next == Some(b',') {
                let _ = r.expect_byte(b',');
                continue;
            }
            if next == Some(b'}') {
                let _ = r.expect_byte(b'}');
                r.leave();
                return Ok(out);
            }
            r.leave();
            return Err(WireError::new(WireErrorKind::UnexpectedToken, r.offset()));
        }
    }

    fn decode_bin<'a>(r: &mut BinReader<'a>) Result<Self, WireError> {
        r.enter()?;
        let start = r.offset();
        let count_u64 = switch r.read_u64() {
            Ok(n) => n,
            Err(e) => {
                r.leave();
                return Err(e);
            },
        };
        if count_u64 > usize::MAX as u64 {
            r.leave();
            return Err(WireError::new(WireErrorKind::IntegerOverflow, start));
        }
        let mut out = btree::BTreeMap::<String, V, A>::new();
        for _ in 0..count_u64 as usize {
            let key = switch r.read_string() {
                Ok(k) => k,
                Err(e) => {
                    r.leave();
                    return Err(e);
                },
            };
            let val = switch V::decode_bin(r) {
                Ok(v) => v,
                Err(e) => {
                    r.leave();
                    return Err(e);
                },
            };
            let _ = out.insert(key, val);
        }
        r.leave();
        return Ok(out);
    }
}

extend<T: Hash + Eq + Encode, A: Allocator, S: BuildHasher> Set<T, A, S> as Encode {
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        w.write_byte(b'[');
        let mut first = true;
        let mut it = self.iter();
        while let Some(elem) = it.next() {
            if !first {
                w.write_byte(b',');
            }
            first = false;
            elem.encode_json(w);
        }
        w.write_byte(b']');
    }

    fn encode_bin(self: &Self, w: &mut BinWriter) {
        w.write_u64(self.len() as u64);
        let mut it = self.iter();
        while let Some(elem) = it.next() {
            elem.encode_bin(w);
        }
    }
}

extend<T: Hash + Eq + Decode, A: Allocator + Default, S: BuildHasher + Default> Set<T, A, S> as Decode {
    fn decode_json<'a>(r: &mut JsonReader<'a>) Result<Self, WireError> {
        r.enter()?;
        if let Err(e) = r.expect_byte(b'[') {
            r.leave();
            return Err(e);
        }
        let mut out = Set::<T, A, S>::new();
        if r.peek() == Some(b']') {
            let _ = r.expect_byte(b']');
            r.leave();
            return Ok(out);
        }
        loop {
            let elem = switch T::decode_json(r) {
                Ok(v) => v,
                Err(e) => {
                    r.leave();
                    return Err(e);
                },
            };
            out.insert(elem);
            let next = r.peek();
            if next == Some(b',') {
                let _ = r.expect_byte(b',');
                continue;
            }
            if next == Some(b']') {
                let _ = r.expect_byte(b']');
                r.leave();
                return Ok(out);
            }
            r.leave();
            return Err(WireError::new(WireErrorKind::UnexpectedToken, r.offset()));
        }
    }

    fn decode_bin<'a>(r: &mut BinReader<'a>) Result<Self, WireError> {
        r.enter()?;
        let start = r.offset();
        let count_u64 = switch r.read_u64() {
            Ok(n) => n,
            Err(e) => {
                r.leave();
                return Err(e);
            },
        };
        if count_u64 > usize::MAX as u64 {
            r.leave();
            return Err(WireError::new(WireErrorKind::IntegerOverflow, start));
        }
        let mut out = Set::<T, A, S>::new();
        for _ in 0..count_u64 as usize {
            let elem = switch T::decode_bin(r) {
                Ok(v) => v,
                Err(e) => {
                    r.leave();
                    return Err(e);
                },
            };
            out.insert(elem);
        }
        r.leave();
        return Ok(out);
    }
}

extend<T: Ord + Encode, A: Allocator> btree::BTreeSet<T, A> as Encode {
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        w.write_byte(b'[');
        let mut first = true;
        let mut it = self.iter();
        while let Some(elem) = it.next() {
            if !first {
                w.write_byte(b',');
            }
            first = false;
            elem.encode_json(w);
        }
        w.write_byte(b']');
    }

    fn encode_bin(self: &Self, w: &mut BinWriter) {
        w.write_u64(self.len() as u64);
        let mut it = self.iter();
        while let Some(elem) = it.next() {
            elem.encode_bin(w);
        }
    }
}

extend<T: Ord + Decode, A: Allocator + Default> btree::BTreeSet<T, A> as Decode {
    fn decode_json<'a>(r: &mut JsonReader<'a>) Result<Self, WireError> {
        r.enter()?;
        if let Err(e) = r.expect_byte(b'[') {
            r.leave();
            return Err(e);
        }
        let mut out = btree::BTreeSet::<T, A>::new();
        if r.peek() == Some(b']') {
            let _ = r.expect_byte(b']');
            r.leave();
            return Ok(out);
        }
        loop {
            let elem = switch T::decode_json(r) {
                Ok(v) => v,
                Err(e) => {
                    r.leave();
                    return Err(e);
                },
            };
            let _ = out.insert(elem);
            let next = r.peek();
            if next == Some(b',') {
                let _ = r.expect_byte(b',');
                continue;
            }
            if next == Some(b']') {
                let _ = r.expect_byte(b']');
                r.leave();
                return Ok(out);
            }
            r.leave();
            return Err(WireError::new(WireErrorKind::UnexpectedToken, r.offset()));
        }
    }

    fn decode_bin<'a>(r: &mut BinReader<'a>) Result<Self, WireError> {
        r.enter()?;
        let start = r.offset();
        let count_u64 = switch r.read_u64() {
            Ok(n) => n,
            Err(e) => {
                r.leave();
                return Err(e);
            },
        };
        if count_u64 > usize::MAX as u64 {
            r.leave();
            return Err(WireError::new(WireErrorKind::IntegerOverflow, start));
        }
        let mut out = btree::BTreeSet::<T, A>::new();
        for _ in 0..count_u64 as usize {
            let elem = switch T::decode_bin(r) {
                Ok(v) => v,
                Err(e) => {
                    r.leave();
                    return Err(e);
                },
            };
            let _ = out.insert(elem);
        }
        r.leave();
        return Ok(out);
    }
}

extend jval::Value as Encode {
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        if unlikely(w.pretty) {
            if w.pending_nl {
                w.emit_pending_nl();
            }
            w.flush();
            self.dump_pretty_into(&mut w.buf, w.indent as usize, w.depth as usize);
            return;
        }
        w.flush();
        self.dump_into(&mut w.buf);
    }

    fn encode_bin(self: &Self, w: &mut BinWriter) {
        switch self {
            jval::Value::Null => w.write_u8(0),
            jval::Value::Bool(b) => {
                w.write_u8(1);
                w.write_bool(*b);
            },
            jval::Value::Int(i) => {
                w.write_u8(2);
                w.write_i64(*i);
            },
            jval::Value::Uint(u) => {
                w.write_u8(3);
                w.write_u64(*u);
            },
            jval::Value::Float(f) => {
                w.write_u8(4);
                w.write_f64(*f);
            },
            jval::Value::Str(s) => {
                w.write_u8(5);
                w.write_str(s.as_str());
            },
            jval::Value::Array(arr) => {
                w.write_u8(6);
                let a = &**arr;
                w.write_u64(a.len() as u64);
                for i in 0..a.len() {
                    a[i].encode_bin(w);
                }
            },
            jval::Value::Object(obj) => {
                w.write_u8(7);
                w.write_u64((**obj).len() as u64);
                let mut it = (**obj).iter();
                while let Some((k, v)) = it.next() {
                    w.write_str(k.as_str());
                    v.encode_bin(w);
                }
            },
        }
    }
}

fn encode_arena_val_bin(v: jval::ArenaValue, w: &mut BinWriter) {
    switch v {
        jval::ArenaValue::Null => w.write_u8(0),
        jval::ArenaValue::Bool(b) => {
            w.write_u8(1);
            w.write_bool(b);
        },
        jval::ArenaValue::Int(i) => {
            w.write_u8(2);
            w.write_i64(i);
        },
        jval::ArenaValue::Uint(u) => {
            w.write_u8(3);
            w.write_u64(u);
        },
        jval::ArenaValue::Float(f) => {
            w.write_u8(4);
            w.write_f64(f);
        },
        jval::ArenaValue::Str(s) => {
            w.write_u8(5);
            w.write_str(s.as_str());
        },
        jval::ArenaValue::Array(arr) => {
            w.write_u8(6);
            w.write_u64(arr.len() as u64);
            let mut it = arr.iter();
            while let Some(elem) = it.next() {
                encode_arena_val_bin(elem, w);
            }
        },
        jval::ArenaValue::Object(obj) => {
            w.write_u8(7);
            w.write_u64(obj.len() as u64);
            let mut it = obj.iter();
            while let Some((k, ev)) = it.next() {
                w.write_str(k);
                encode_arena_val_bin(ev, w);
            }
        },
    }
}

extend jval::ArenaDoc as Encode {
    fn encode_json(self: &Self, w: &mut JsonWriter) {
        if unlikely(w.pretty) {
            if w.pending_nl {
                w.emit_pending_nl();
            }
            w.flush();
            self.dump_pretty_into(&mut w.buf, w.indent as usize, w.depth as usize);
            return;
        }
        w.flush();
        self.dump_into(&mut w.buf);
    }

    fn encode_bin(self: &Self, w: &mut BinWriter) {
        encode_arena_val_bin(self.root(), w);
    }
}

extend jval::Value as Decode {
    fn decode_json<'a>(r: &mut JsonReader<'a>) Result<Self, WireError> {
        let b = switch r.peek() {
            Some(c) => c,
            None => {
                return Err(WireError::new(WireErrorKind::UnexpectedEof, r.offset()));
            },
        };
        if b == b'n' {
            r.expect_lit("null")?;
            return Ok(jval::Value::Null);
        }
        if b == b't' || b == b'f' {
            let v = r.read_bool()?;
            return Ok(jval::Value::Bool(v));
        }
        if b == b'"' {
            let s = r.read_string()?;
            return Ok(jval::Value::Str(jval::CompactStr::from_str(&s)));
        }
        if b == b'[' {
            let arr = Vector::<jval::Value>::decode_json(r)?;
            return Ok(jval::Value::Array(Box::new(arr)));
        }
        if b == b'{' {
            r.enter()?;
            if let Err(e) = r.expect_byte(b'{') {
                r.leave();
                return Err(e);
            }
            let mut obj = smap::SmallMap::<jval::CompactStr, jval::Value, 6>::new();
            if r.peek() == Some(b'}') {
                let _ = r.expect_byte(b'}');
                r.leave();
                return Ok(jval::Value::Object(Box::new(obj)));
            }
            loop {
                let key = switch r.read_string() {
                    Ok(k) => jval::CompactStr::from_str(&k),
                    Err(e) => {
                        r.leave();
                        return Err(e);
                    },
                };
                if let Err(e) = r.expect_byte(b':') {
                    r.leave();
                    return Err(e);
                }
                let val = switch jval::Value::decode_json(r) {
                    Ok(v) => v,
                    Err(e) => {
                        r.leave();
                        return Err(e);
                    },
                };
                let _ = obj.insert(key, val);
                let next = r.peek();
                if next == Some(b',') {
                    let _ = r.expect_byte(b',');
                    continue;
                }
                if next == Some(b'}') {
                    let _ = r.expect_byte(b'}');
                    r.leave();
                    return Ok(jval::Value::Object(Box::new(obj)));
                }
                r.leave();
                return Err(WireError::new(WireErrorKind::UnexpectedToken, r.offset()));
            }
        }
        let (s, e) = r.scan_number_slice()?;
        let tok = r.src.slice(s, e);
        let mut is_float = false;
        for i in 0..tok.len() {
            let ch = tok.byte_at(i);
            if ch == b'.' || ch == b'e' || ch == b'E' {
                is_float = true;
                break;
            }
        }
        if !is_float {
            if let Some(iv) = jnum::parse_json_i64(tok) {
                return Ok(jval::Value::Int(iv));
            }
            if tok.byte_at(0) != b'-' {
                if let Some(uv) = jnum::parse_json_u64(tok) {
                    return Ok(jval::Value::Uint(uv));
                }
            }
        }
        return switch jnum::parse_json_f64(tok) {
            Some(fv) => if fv.is_finite() {
                Ok(jval::Value::Float(fv))
            } else {
                Err(WireError::new(WireErrorKind::InvalidNumber, s))
            },
            None => Err(WireError::new(WireErrorKind::InvalidNumber, s)),
        };
    }

    fn decode_bin<'a>(r: &mut BinReader<'a>) Result<Self, WireError> {
        let start = r.offset();
        let tag = r.read_u8()?;
        if tag == 0 {
            return Ok(jval::Value::Null);
        }
        if tag == 1 {
            return Ok(jval::Value::Bool(r.read_bool()?));
        }
        if tag == 2 {
            return Ok(jval::Value::Int(r.read_i64()?));
        }
        if tag == 3 {
            return Ok(jval::Value::Uint(r.read_u64()?));
        }
        if tag == 4 {
            return Ok(jval::Value::Float(r.read_f64()?));
        }
        if tag == 5 {
            let s = r.read_string()?;
            return Ok(jval::Value::Str(jval::CompactStr::from_str(&s)));
        }
        if tag == 6 {
            let arr = Vector::<jval::Value>::decode_bin(r)?;
            return Ok(jval::Value::Array(Box::new(arr)));
        }
        if tag == 7 {
            r.enter()?;
            let count_u64 = switch r.read_u64() {
                Ok(n) => n,
                Err(e) => {
                    r.leave();
                    return Err(e);
                },
            };
            if count_u64 > usize::MAX as u64 {
                r.leave();
                return Err(WireError::new(WireErrorKind::IntegerOverflow, start));
            }
            let count = count_u64 as usize;
            let mut obj = smap::SmallMap::<jval::CompactStr, jval::Value, 6>::new();
            for _ in 0..count {
                let key = switch r.read_string() {
                    Ok(k) => jval::CompactStr::from_str(&k),
                    Err(e) => {
                        r.leave();
                        return Err(e);
                    },
                };
                let val = switch jval::Value::decode_bin(r) {
                    Ok(v) => v,
                    Err(e) => {
                        r.leave();
                        return Err(e);
                    },
                };
                let _ = obj.insert(key, val);
            }
            r.leave();
            return Ok(jval::Value::Object(Box::new(obj)));
        }
        return Err(WireError::new(WireErrorKind::UnknownVariant, start));
    }
}

fn push_indent_spaces(out: &mut String, count: usize) {
    for _ in 0..count {
        out.push_byte(b' ');
    }
}

/// Format compact RFC 8259 JSON `compact` with `indent` spaces per nesting level into `out`.
pub fn format_json_pretty(compact: str, indent: usize, out: &mut String) {
    let p = compact.ptr();
    let n = compact.len();
    out.reserve(n + (n >> 2));
    let mut i: usize = 0;
    let mut depth: usize = 0;
    while i < n {
        let b = unsafe *(p + i);
        if b == b'"' {
            let start = i;
            i += 1;
            while i < n {
                let hit = s1::find_string_special(p, i, n);
                if hit >= n {
                    i = n;
                    break;
                }
                let hb = unsafe *(p + hit);
                if hb == b'"' {
                    i = hit + 1;
                    break;
                }
                if hb == b'\\' {
                    i = if hit + 2 <= n {
                        hit + 2
                    } else {
                        n
                    };
                } else {
                    i = hit + 1;
                }
            }
            out.push_str(unsafe str::from_raw(p + start, i - start));
        } else if b == b'{' || b == b'[' {
            out.push_byte(b);
            i += 1;
            let close = if b == b'{' {
                b'}'
            } else {
                b']'
            };
            if i < n && unsafe *(p + i) == close {
                out.push_byte(close);
                i += 1;
            } else {
                depth += 1;
                out.push_byte(b'\n');
                push_indent_spaces(out, depth * indent);
            }
        } else if b == b'}' || b == b']' {
            if depth > 0 {
                depth -= 1;
            }
            out.push_byte(b'\n');
            push_indent_spaces(out, depth * indent);
            out.push_byte(b);
            i += 1;
        } else if b == b',' {
            out.push_byte(b',');
            out.push_byte(b'\n');
            push_indent_spaces(out, depth * indent);
            i += 1;
        } else if b == b':' {
            out.push_str(": ");
            i += 1;
        } else {
            out.push_byte(b);
            i += 1;
        }
    }
}

/// Serialize `v` into a pretty-printed UTF-8 JSON `String` indented by `indent` spaces per level
/// in a single pass directly through [`JsonWriter`].
pub fn to_json_pretty<T: Encode>(v: &T, indent: usize) String {
    let mut w = JsonWriter::new_pretty(indent);
    v.encode_json(&mut w);
    return w.into_string();
}

/// Append the pretty-printed UTF-8 JSON encoding of `v` indented by `indent` spaces per level
/// directly into `out` in a single pass.
pub fn encode_json_pretty_into<T: Encode>(v: &T, indent: usize, out: &mut String) {
    let mut w = JsonWriter::from_string_pretty(replace(out, String::new()), indent);
    v.encode_json(&mut w);
    *out = w.into_string();
}

/// Serialize `v` into a compact UTF-8 JSON `String`.
///
/// ```superc
/// # import std::wire as *;
/// # @derive(Eq, Encode, Decode)
/// # struct Point { x: i32, y: i32 }
/// # fn main() i32 {
/// let p = Point { x: 3, y: -4 };
/// let json = to_json(&p);
/// assert(json.as_str() == "{\"x\":3,\"y\":-4}");
/// let back = from_json::<Point>(json.as_str()).unwrap();
/// assert(back == p);
/// # return 0;
/// # }
/// ```
pub fn to_json<T: Encode>(v: &T) String {
    let mut w = JsonWriter::new();
    v.encode_json(&mut w);
    return w.into_string();
}

/// Append the compact UTF-8 JSON encoding of `v` into `out`.
pub fn encode_json_into<T: Encode>(v: &T, out: &mut String) {
    let mut w = JsonWriter::from_string(replace(out, String::new()));
    v.encode_json(&mut w);
    *out = w.into_string();
}

/// Deserialize a `T` from JSON `s`, rejecting trailing non-whitespace tokens.
///
/// Errors: returns [`WireError`] with the failure category and byte offset.
pub fn from_json<T: Decode>(s: str) Result<T, WireError> {
    let mut r = JsonReader::new(s);
    let val = T::decode_json(&mut r)?;
    r.expect_eof()?;
    return Ok(val);
}

/// Serialize `v` into the compact little-endian binary wire format.
///
/// ```superc
/// # import std::wire as *;
/// # @derive(Eq, Encode, Decode)
/// # struct Pair { a: u16, b: bool }
/// # fn main() i32 {
/// let v = Pair { a: 513, b: true };
/// let bytes = to_bytes(&v);
/// let back = from_bytes::<Pair>(&bytes).unwrap();
/// assert(back == v);
/// # return 0;
/// # }
/// ```
pub fn to_bytes<T: Encode>(v: &T) Vector<u8> {
    let mut w = BinWriter::new();
    v.encode_bin(&mut w);
    return w.into_bytes();
}

/// Append the compact little-endian binary wire encoding of `v` into `out`.
pub fn encode_bytes_into<T: Encode>(v: &T, out: &mut Vector<u8>) {
    let mut w = BinWriter::from_vec(replace(out, Vector::<u8>::new()));
    v.encode_bin(&mut w);
    *out = w.into_bytes();
}

/// Deserialize a `T` from binary wire bytes `data`, rejecting trailing unread bytes.
///
/// Errors: returns [`WireError`] with the failure category and byte offset.
pub fn from_bytes<T: Decode>(data: []u8) Result<T, WireError> {
    let mut r = BinReader::new(data);
    let val = T::decode_bin(&mut r)?;
    r.expect_eof()?;
    return Ok(val);
}
