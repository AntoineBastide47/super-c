// Compact owned dynamically-typed JSON DOM (`Value`, `JsonObject`, `CompactStr`) and
// arena-backed key-interned DOM (`ValueArena`, `ArenaDoc`, `ArenaValue`, `ArenaStr`).
// - `sizeof(CompactStr) == 8` (thin heap pointer `[u32 len][utf8 bytes]`, `null` = empty `""` with 0 allocs).
// - `sizeof(Value) == 16` (2x smaller than 32-byte `String`/`Vector` enums; every payload <= 8 bytes).
// - `JsonObject` is `SmallMap<CompactStr, Value, 6>` (~184 B vs ~488 B previously, 2.65x smaller,
//   storing up to 6 key-value pairs inline with zero secondary hash slab and spilling cleanly to a
//   16-byte SIMD-probed Swiss-table slab).
// - `ValueArena` / `ArenaDoc` deduplicates repeated object keys via an open-addressed `KeyInterner`
//   and bump-allocates strings, arrays, and objects in contiguous `Arena` chunks (single `free` per
//   chunk on drop, `sizeof(ArenaValue) == 16`).
// Key lookups use heterogeneous `SmallMap::get_by(&str)` without allocating a `CompactStr`.
import std::alloc::arena as arena;
import std::collections::small_map as smap;
import std::json::num as jnum;
import std::json::stage1 as s1;
import std::json::tape as tape;
import std::mem::ptr;
import std::spec::seq as *;
import std::json::utf8 as utf8;
import std::json::value_arena as *;
import stdlib;

extern "C" {
    fn memset(dst: *mut void, value: i32, n: usize) *mut void;
}

const fn alloc_compact_bytes(total: usize) *mut u8 {
    let p = (unsafe stdlib::malloc(total)) as *mut u8;
    if p == null {
        stdlib::abort();
    }
    return p;
}

/// Thin 8-byte owned UTF-8 string (`null` for `""` with zero heap allocation; non-empty stores
/// `[u32 len][utf8 bytes]` in one exact-sized heap block).
pub struct CompactStr {
    @owned
    raw: *mut u8,
}

extend CompactStr {
    @trusted
    pub spec fn view(self: &Self) Seq<u8>;

    /// Construct an empty [`CompactStr`] with zero heap allocation.
    @always_inline
    @trusted
    pub const fn new() CompactStr
        ensures |r| r.view() == Seq::<u8>::empty()
    {
        return CompactStr { raw: null };
    }

    /// Construct a [`CompactStr`] from a borrowed UTF-8 `str`.
    @trusted
    pub fn from_str(s: str) CompactStr
        panics if s.len() > 0xFFFF_FFFFusize
        ensures |r| r.view() == s.view()
    {
        let n = s.len();
        if n == 0 {
            return CompactStr { raw: null };
        }
        assert(n <= 0xFFFF_FFFFusize, "CompactStr: string exceeds 4 GiB");
        let total = 4usize.wrapping_add(n);
        let p = alloc_compact_bytes(total);
        unsafe {
            ptr::write_unaligned::<u32>(p, n as u32);
            ptr::copy_nonoverlapping(s.ptr(), p + 4, n);
        }
        return CompactStr { raw: p };
    }

    @always_inline
    pub const fn len(self: &Self) usize {
        if self.raw == null {
            return 0;
        }
        return (unsafe ptr::read_unaligned::<u32>(self.raw)) as usize;
    }

    @always_inline
    pub const fn is_empty(self: &Self) bool {
        return self.raw == null;
    }

    @always_inline
    @trusted
    pub const fn as_str(self: &Self) str
        ensures |r| r.view() == self.view()
    {
        if self.raw == null {
            return "";
        }
        let n = (unsafe ptr::read_unaligned::<u32>(self.raw)) as usize;
        return unsafe str::from_raw(self.raw + 4, n);
    }

    pub fn to_string(self: &Self) String {
        return String::from_str(self.as_str());
    }
}

extend CompactStr as Free {
    pub fn free(self: &mut Self) {
        if self.raw != null {
            unsafe stdlib::free(self.raw);
            self.raw = null;
        }
    }
}

extend CompactStr as Default {
    pub const fn default() CompactStr {
        return CompactStr::new();
    }
}

extend CompactStr as Clone {
    pub fn clone(self: &Self) CompactStr {
        return CompactStr::from_str(self.as_str());
    }
}

extend CompactStr as Eq {
    spec fn equiv(self: &Self, other: &Self) bool {
        return self.view() == other.view();
    }

    pub fn eq(self: &Self, other: &Self) bool {
        return self.as_str() == other.as_str();
    }

    lemma equiv_refl(a: &Self) {}

    lemma equiv_sym(a: &Self, b: &Self) {}

    lemma equiv_trans(a: &Self, b: &Self, c: &Self) {}
}

extend CompactStr as Hash {
    spec fn hash_chunks(self: &Self) Seq<Seq<u8>> {
        return Seq::<Seq<u8>>::empty().push(self.view()).push(Seq::<u8>::empty().push(0xFF));
    }

    lemma hash_equiv(a: &Self, b: &Self) {}

    pub fn hash_into<H: Hasher>(self: &Self, h: &mut H) {
        self.as_str().hash_into(h);
    }
}

extend str as Equivalent<CompactStr> {
    pub const fn equivalent(self: &str, key: &CompactStr) bool {
        return *self == key.as_str();
    }
}

/// Owned JSON object backed by [`SmallMap`] (6 inline slots + SIMD Swiss-table spill, ~184 B).
pub type JsonObject = smap::SmallMap<CompactStr, Value, 6>;

/// Compact 16-byte owned dynamically-typed JSON value with exact `i64`/`u64`/`f64` numbers and
/// `SmallMap` objects.
pub enum Value {
    Null,
    Bool(bool),
    Int(i64),
    Uint(u64),
    Float(f64),
    Str(CompactStr),
    Array(Box<Vector<Value>>),
    Object(Box<smap::SmallMap<CompactStr, Value, 6>>),
}

extend Value {
    /// Construct an empty JSON array.
    pub fn array() Value {
        return Array(Box::new(Vector::<Value>::new()));
    }

    /// Construct an empty JSON object backed by `SmallMap<CompactStr, Value, 6>`.
    pub fn object() Value {
        return Object(Box::new(smap::SmallMap::<CompactStr, Value, 6>::new()));
    }

    /// Construct a JSON string from borrowed `s`.
    pub fn from_str(s: str) Value {
        return Str(CompactStr::from_str(s));
    }

    /// Materialize an owned [`Value`] tree from a [`tape::TapeRef`].
    pub fn from_tape(r: tape::TapeRef) Value {
        return switch r.kind() {
            tape::JsonKind::Null => Null,
            tape::JsonKind::Bool => Bool(r.as_bool().unwrap()),
            tape::JsonKind::Int64 => Int(r.as_i64().unwrap()),
            tape::JsonKind::Uint64 => Uint(r.as_u64().unwrap()),
            tape::JsonKind::Double => Float(r.as_f64().unwrap()),
            tape::JsonKind::String => Str(CompactStr::from_str(r.as_str().unwrap())),
            tape::JsonKind::Array => {
                let arr = r.as_array().unwrap();
                let mut out = Vector::<Value>::with_capacity(arr.len());
                let mut it = arr.iter();
                while let Some(elem) = it.next() {
                    out.push(Value::from_tape(elem));
                }
                Array(Box::new(out))
            },
            tape::JsonKind::Object => {
                let obj = r.as_object().unwrap();
                let n = obj.len();
                let mut map = smap::SmallMap::<CompactStr, Value, 6>::new();
                if n > 6 {
                    map.reserve(n);
                }
                let mut it = obj.iter();
                while let Some((k, v)) = it.next() {
                    map.insert(CompactStr::from_str(k), Value::from_tape(v));
                }
                Object(Box::new(map))
            },
        };
    }

    pub const fn kind(self: &Self) tape::JsonKind {
        return switch self {
            Null => tape::JsonKind::Null,
            Bool(_) => tape::JsonKind::Bool,
            Int(_) => tape::JsonKind::Int64,
            Uint(_) => tape::JsonKind::Uint64,
            Float(_) => tape::JsonKind::Double,
            Str(_) => tape::JsonKind::String,
            Array(_) => tape::JsonKind::Array,
            Object(_) => tape::JsonKind::Object,
        };
    }

    pub const fn is_null(self: &Self) bool {
        return switch self {
            Null => true,
            _ => false,
        };
    }

    pub const fn as_bool(self: &Self) Option<bool> {
        return switch self {
            Bool(b) => Some(*b),
            _ => None,
        };
    }

    pub const fn as_i64(self: &Self) Option<i64> {
        return switch self {
            Int(v) => Some(*v),
            Uint(u) => if *u <= 0x7FFF_FFFF_FFFF_FFFFu64 {
                Some((*u) as i64)
            } else {
                None
            },
            _ => None,
        };
    }

    pub const fn as_u64(self: &Self) Option<u64> {
        return switch self {
            Uint(u) => Some(*u),
            Int(v) => if *v >= 0 {
                Some((*v) as u64)
            } else {
                None
            },
            _ => None,
        };
    }

    pub const fn as_f64(self: &Self) Option<f64> {
        return switch self {
            Float(f) => Some(*f),
            Int(v) => Some((*v) as f64),
            Uint(u) => Some((*u) as f64),
            _ => None,
        };
    }

    pub const fn as_str(self: &Self) Option<str> {
        return switch self {
            Str(s) => Some(s.as_str()),
            _ => None,
        };
    }

    pub const fn as_array(self: &Self) Option<&Vector<Value>> {
        return switch self {
            Array(a) => Some(&**a),
            _ => None,
        };
    }

    pub const fn as_array_mut(self: &mut Self) Option<&mut Vector<Value>> {
        return switch self {
            Array(a) => Some(&mut **a),
            _ => None,
        };
    }

    pub const fn as_object(self: &Self) Option<&smap::SmallMap<CompactStr, Value, 6>> {
        return switch self {
            Object(m) => Some(&**m),
            _ => None,
        };
    }

    pub const fn as_object_mut(self: &mut Self) Option<&mut smap::SmallMap<CompactStr, Value, 6>> {
        return switch self {
            Object(m) => Some(&mut **m),
            _ => None,
        };
    }

    /// Zero-allocation key lookup on a JSON object via `SmallMap::get_by(&key)`.
    pub fn get(self: &Self, key: str) Option<&Value> {
        return switch self {
            Object(m) => (**m).get_by(&key),
            _ => None,
        };
    }

    /// Zero-allocation mutable key lookup on a JSON object via `SmallMap::get_mut_by(&key)`.
    pub fn get_mut(self: &mut Self, key: str) Option<&mut Value> {
        return switch self {
            Object(m) => (**m).get_mut_by(&key),
            _ => None,
        };
    }

    /// Return `true` if `self` is an object containing `key` (zero allocation).
    pub fn contains_key(self: &Self, key: str) bool {
        return switch self {
            Object(m) => (**m).contains_key_by(&key),
            _ => false,
        };
    }

    /// Index an array value safely.
    pub const fn at(self: &Self, index: usize) Option<&Value> {
        return switch self {
            Array(a) => (**a).get(index),
            _ => None,
        };
    }

    /// Mutably index an array value safely.
    pub const fn at_mut(self: &mut Self, index: usize) Option<&mut Value> {
        return switch self {
            Array(a) => {
                if index < (**a).len() {
                    Some(&mut (**a)[index])
                } else {
                    None
                }
            },
            _ => None,
        };
    }

    /// Insert or replace `key` in an object value (returns `false` if `self` is not an object).
    pub fn insert(self: &mut Self, key: str, val: Value) bool {
        if let Object(m) = self {
            (**m).insert(CompactStr::from_str(key), val);
            return true;
        }
        return false;
    }

    /// Append `val` to an array value (returns `false` if `self` is not an array).
    pub fn push(self: &mut Self, val: Value) bool {
        if let Array(a) = self {
            (**a).push(val);
            return true;
        }
        return false;
    }

    /// Number of elements in an array or entries in an object (`0` for scalars).
    pub const fn len(self: &Self) usize {
        return switch self {
            Array(a) => (**a).len(),
            Object(m) => (**m).len(),
            _ => 0,
        };
    }

    fn dump_into_buf(self: &Self, b: &mut tape::DomBuf) {
        switch self {
            Null => b.write_null(),
            Bool(v) => b.write_bool(*v),
            Int(v) => b.write_i64(*v),
            Uint(u) => b.write_u64(*u),
            Float(f) => b.write_f64(*f),
            Str(s) => b.write_escaped_str(s.as_str()),
            Array(a) => {
                b.write_byte(b'[');
                let arr = &**a;
                for i in 0..arr.len() {
                    if i > 0 {
                        b.write_byte(b',');
                    }
                    arr[i].dump_into_buf(b);
                }
                b.write_byte(b']');
            },
            Object(m) => {
                b.write_byte(b'{');
                let mut first = true;
                let mut it = (**m).iter();
                while let Some((k, v)) = it.next() {
                    if !first {
                        b.write_byte(b',');
                    }
                    first = false;
                    b.write_escaped_str(k.as_str());
                    b.write_byte(b':');
                    v.dump_into_buf(b);
                }
                b.write_byte(b'}');
            },
        }
    }

    /// Serialize `self` as compact RFC 8259 JSON into `out` using direct-pointer writes.
    pub fn dump_into(self: &Self, out: &mut String) {
        let mut b = tape::DomBuf::from_string(replace(out, String::new()));
        self.dump_into_buf(&mut b);
        *out = b.into_string();
    }

    /// Serialize `self` as indented pretty-printed JSON into `out`.
    pub fn dump_pretty_into(self: &Self, out: &mut String, indent: usize, level: usize) {
        switch self {
            Null => out.push_str("null"),
            Bool(true) => out.push_str("true"),
            Bool(false) => out.push_str("false"),
            Int(v) => jnum::format_i64_into(*v, out),
            Uint(u) => jnum::format_u64_into(*u, out),
            Float(f) => jnum::format_f64_into(*f, out),
            Str(s) => s1::write_escaped_str(s.as_str(), out),
            Array(a) => {
                let arr = &**a;
                if arr.len() == 0 {
                    out.push_str("[]");
                    return;
                }
                out.push_str("[\n");
                for i in 0..arr.len() {
                    if i > 0 {
                        out.push_str(",\n");
                    }
                    push_spaces(out, (level + 1) * indent);
                    arr[i].dump_pretty_into(out, indent, level + 1);
                }
                out.push_byte(b'\n');
                push_spaces(out, level * indent);
                out.push_byte(b']');
            },
            Object(m) => {
                if (**m).len() == 0 {
                    out.push_str("{}");
                    return;
                }
                out.push_str("{\n");
                let mut first = true;
                let mut it = (**m).iter();
                while let Some((k, v)) = it.next() {
                    if !first {
                        out.push_str(",\n");
                    }
                    first = false;
                    push_spaces(out, (level + 1) * indent);
                    s1::write_escaped_str(k.as_str(), out);
                    out.push_str(": ");
                    v.dump_pretty_into(out, indent, level + 1);
                }
                out.push_byte(b'\n');
                push_spaces(out, level * indent);
                out.push_byte(b'}');
            },
        }
    }

    pub fn to_string(self: &Self) String {
        let mut out = String::with_capacity(64);
        self.dump_into(&mut out);
        return out;
    }

    pub fn to_string_pretty(self: &Self, indent: usize) String {
        let mut out = String::with_capacity(128);
        self.dump_pretty_into(&mut out, indent, 0);
        return out;
    }
}

pub(module) fn push_spaces(out: &mut String, count: usize) {
    for _ in 0..count {
        out.push_byte(b' ');
    }
}

extend Value as Default {
    pub fn default() Value {
        return Null;
    }
}

extend Value as Clone {
    pub fn clone(self: &Self) Value {
        return switch self {
            Null => Null,
            Bool(b) => Bool(*b),
            Int(i) => Int(*i),
            Uint(u) => Uint(*u),
            Float(f) => Float(*f),
            Str(s) => Str(s.clone()),
            Array(arr) => {
                let n = (**arr).len();
                let mut out = Vector::<Value>::with_capacity(n);
                for i in 0..n {
                    out.push((**arr)[i].clone());
                }
                Array(Box::new(out))
            },
            Object(obj) => {
                let mut out = smap::SmallMap::<CompactStr, Value, 6>::new();
                let mut it = (**obj).iter();
                while let Some((k, v)) = it.next() {
                    out.insert(k.clone(), v.clone());
                }
                Object(Box::new(out))
            },
        };
    }
}

extend Value {
    /// Structural JSON equality against another owned [`Value`] (cross-matches non-negative `Int`/`Uint`).
    pub fn equals(self: &Self, other: &Self) bool {
        return switch (self, other) {
            (Null, Null) => true,
            (Bool(a), Bool(b)) => *a == *b,
            (Int(a), Int(b)) => *a == *b,
            (Uint(a), Uint(b)) => *a == *b,
            (Int(a), Uint(b)) => *a >= 0i64 && (*a) as u64 == *b,
            (Uint(a), Int(b)) => *b >= 0i64 && *a == (*b) as u64,
            (Float(a), Float(b)) => *a == *b,
            (Str(a), Str(b)) => a.as_str() == b.as_str(),
            (Array(a), Array(b)) => {
                let na = (**a).len();
                if na != (**b).len() {
                    return false;
                }
                for i in 0..na {
                    if !(**a)[i].equals(&(**b)[i]) {
                        return false;
                    }
                }
                true
            },
            (Object(a), Object(b)) => {
                if (**a).len() != (**b).len() {
                    return false;
                }
                let mut it = (**a).iter();
                while let Some((k, va)) = it.next() {
                    if let Some(vb) = (**b).get(k) {
                        if !va.equals(vb) {
                            return false;
                        }
                    } else {
                        return false;
                    }
                }
                true
            },
            _ => false,
        };
    }
}

// Single-pass direct `Value` parser: builds `Value`, `CompactStr`, and `SmallMap` directly
// from a UTF-8 JSON buffer with zero intermediate Tape allocation.
struct DirectValueParser {
    p: *const u8,
    n: usize,
    pos: usize,
    str_buf: Vector<u8>,
}

extend DirectValueParser {
    @always_inline
    const fn skip_ws(self: &mut Self) {
        let pos = self.pos;
        if likely(pos < self.n && unsafe *(self.p + pos) > 0x20u8) {
            return;
        }
        self.pos = s1::skip_ws_fast(self.p, pos, self.n);
    }

    fn parse_string_compact(self: &mut Self) Result<CompactStr, tape::JsonError> {
        let p = self.p;
        let n = self.n;
        let body = self.pos.wrapping_add(1);
        if likely(body.wrapping_add(16) <= n) {
            let w0 = unsafe ptr::read_unaligned::<u64>(p + body);
            let m0 = s1::find_string_special_u64(w0);
            if likely(m0 != 0u64) {
                let off = m0.trailing_zeros() >> 3;
                let hit = body.wrapping_add(off);
                if likely(unsafe *(p + hit) == b'"') {
                    self.pos = hit.wrapping_add(1);
                    return Ok(CompactStr::from_str(unsafe str::from_raw(p + body, off)));
                }
                return self.parse_string_escaped(body, hit);
            }
            let w1 = unsafe ptr::read_unaligned::<u64>(p + body.wrapping_add(8));
            let m1 = s1::find_string_special_u64(w1);
            if likely(m1 != 0u64) {
                let off = 8usize.wrapping_add(m1.trailing_zeros() >> 3);
                let hit = body.wrapping_add(off);
                if likely(unsafe *(p + hit) == b'"') {
                    self.pos = hit.wrapping_add(1);
                    return Ok(CompactStr::from_str(unsafe str::from_raw(p + body, off)));
                }
                return self.parse_string_escaped(body, hit);
            }
            let hit = s1::find_string_special(p, body.wrapping_add(16), n);
            if unlikely(hit >= n) {
                return Err(tape::JsonError::new(tape::JsonErrorKind::UnclosedString, body));
            }
            if likely(unsafe *(p + hit) == b'"') {
                self.pos = hit.wrapping_add(1);
                return Ok(CompactStr::from_str(unsafe str::from_raw(p + body, hit.wrapping_sub(body))));
            }
            return self.parse_string_escaped(body, hit);
        }
        let hit = s1::find_string_special(p, body, n);
        if unlikely(hit >= n) {
            return Err(tape::JsonError::new(tape::JsonErrorKind::UnclosedString, body));
        }
        if likely(unsafe *(p + hit) == b'"') {
            self.pos = hit.wrapping_add(1);
            return Ok(CompactStr::from_str(unsafe str::from_raw(p + body, hit.wrapping_sub(body))));
        }
        return self.parse_string_escaped(body, hit);
    }

    @noinline
    fn parse_string_escaped(self: &mut Self, body: usize, first_hit: usize) Result<CompactStr, tape::JsonError> {
        let p = self.p;
        let n = self.n;
        if unlikely(unsafe *(p + first_hit) != b'\\') {
            return Err(tape::JsonError::new(tape::JsonErrorKind::UnescapedControlChar, first_hit));
        }
        self.str_buf.clear();
        let prefix = first_hit.wrapping_sub(body);
        if prefix > 0 {
            self.str_buf.reserve(prefix + 32);
            unsafe {
                ptr::copy_nonoverlapping(p + body, self.str_buf.as_mut_ptr(), prefix);
                self.str_buf.set_len(prefix);
            }
        }
        let end_pos = switch s1::unescape_into_vec(p, first_hit, n, &mut self.str_buf) {
            Some(ep) => ep,
            None => {
                return Err(tape::JsonError::new(tape::JsonErrorKind::InvalidEscape, first_hit));
            },
        };
        self.pos = end_pos.wrapping_add(1);
        return Ok(CompactStr::from_str(unsafe str::from_raw(self.str_buf.as_ptr(), self.str_buf.len())));
    }

    fn parse_number(self: &mut Self) Result<Value, tape::JsonError> {
        let p = self.p;
        let n = self.n;
        let start = self.pos;
        if likely(start.wrapping_add(24) <= n) {
            let b0 = unsafe *(p + start);
            if likely(b0 != b'-') {
                let (ok, nv, end_pos, eb) = jnum::parse_json_u64_unchecked_15(p, start);
                if likely(ok) {
                    self.pos = end_pos;
                    if nv <= 0x7FFF_FFFF_FFFF_FFFFu64 {
                        return Ok(Int(nv as i64));
                    }
                    return Ok(Uint(nv));
                }
                let (fok, fbits, adv, _) = jnum::parse_flat_decimal_unchecked(unsafe (p + start));
                if likely(fok) {
                    self.pos = start.wrapping_add(adv);
                    return Ok(Float(f64::from_bits(fbits)));
                }
            } else {
                let (ok, nv, end_pos, _) = jnum::parse_json_u64_unchecked_15(p, start.wrapping_add(1));
                if likely(ok && nv != 0u64 && nv <= 0x8000_0000_0000_0000u64) {
                    self.pos = end_pos;
                    return Ok(Int(0u64.wrapping_sub(nv) as i64));
                }
                let (fok, fbits, adv, _) = jnum::parse_flat_decimal_unchecked(unsafe (p + start));
                if likely(fok) {
                    self.pos = start.wrapping_add(adv);
                    return Ok(Float(f64::from_bits(fbits)));
                }
            }
        }
        let mut end = start;
        while end < n {
            let b = unsafe *(p + end);
            let is_num = b.wrapping_sub(b'0') <= 9u8 || b == b'.' || b == b'e' || b == b'E' || b == b'+' || b == b'-';
            if !is_num {
                break;
            }
            end = end.wrapping_add(1);
        }
        let len = end.wrapping_sub(start);
        let base = unsafe (p + start);
        if len > 0 && len <= 21 {
            let neg = unsafe *base == b'-';
            let dstart = neg as usize;
            let dlen = len.wrapping_sub(dstart);
            if dlen >= 1 && dlen <= 20 && !(dlen > 1 && unsafe *(base + dstart) == b'0') {
                let mut acc: u64 = 0u64;
                let mut all_digits = true;
                let mut overflow = false;
                let mut k = dstart;
                while k < len {
                    let d = (unsafe *(base + k)).wrapping_sub(b'0');
                    if d > 9u8 {
                        all_digits = false;
                        break;
                    }
                    let (m10, ov1) = acc.overflowing_mul(10u64);
                    let (sum, ov2) = m10.overflowing_add(d);
                    if ov1 || ov2 {
                        overflow = true;
                    }
                    acc = sum;
                    k = k.wrapping_add(1);
                }
                if all_digits && !overflow {
                    self.pos = end;
                    if neg {
                        if acc == 0u64 {
                            return Ok(Float(f64::from_bits(0x8000_0000_0000_0000u64)));
                        }
                        if acc <= 0x8000_0000_0000_0000u64 {
                            return Ok(Int(0u64.wrapping_sub(acc) as i64));
                        }
                    } else {
                        if acc <= 0x7FFF_FFFF_FFFF_FFFFu64 {
                            return Ok(Int(acc as i64));
                        }
                        return Ok(Uint(acc));
                    }
                }
            }
        }
        let slice = unsafe str::from_raw(base, len);
        return switch jnum::parse_json_f64(slice) {
            Some(fv) => {
                if !fv.is_finite() {
                    return Err(tape::JsonError::new(tape::JsonErrorKind::InvalidNumber, start));
                }
                self.pos = end;
                Ok(Float(fv))
            },
            None => Err(tape::JsonError::new(tape::JsonErrorKind::InvalidNumber, start)),
        };
    }

    fn parse_val(self: &mut Self, depth: usize) Result<Value, tape::JsonError> {
        self.skip_ws();
        let p = self.p;
        let n = self.n;
        let pos = self.pos;
        if unlikely(pos >= n) {
            return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedEof, pos));
        }
        let b = unsafe *(p + pos);
        if b == b'"' {
            let s = self.parse_string_compact()?;
            return Ok(Str(s));
        }
        if b == b'{' {
            if unlikely(depth >= tape::TAPE_MAX_DEPTH) {
                return Err(tape::JsonError::new(tape::JsonErrorKind::DepthLimit, pos));
            }
            self.pos = pos.wrapping_add(1);
            self.skip_ws();
            let mut m = smap::SmallMap::<CompactStr, Value, 6>::new();
            if self.pos < n && unsafe *(p + self.pos) == b'}' {
                self.pos = self.pos.wrapping_add(1);
                return Ok(Object(Box::new(m)));
            }
            loop {
                if unlikely(self.pos >= n) {
                    return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedEof, self.pos));
                }
                if unlikely(unsafe *(p + self.pos) != b'"') {
                    return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedToken, self.pos));
                }
                let k = self.parse_string_compact()?;
                self.skip_ws();
                if unlikely(self.pos >= n || unsafe *(p + self.pos) != b':') {
                    return Err(tape::JsonError::new(tape::JsonErrorKind::InvalidSyntax, self.pos));
                }
                self.pos = self.pos.wrapping_add(1);
                let v = self.parse_val(depth.wrapping_add(1))?;
                let _ = m.insert(k, v);
                self.skip_ws();
                if unlikely(self.pos >= n) {
                    return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedEof, self.pos));
                }
                let sep = unsafe *(p + self.pos);
                if likely(sep == b',') {
                    self.pos = self.pos.wrapping_add(1);
                    self.skip_ws();
                    continue;
                }
                if likely(sep == b'}') {
                    self.pos = self.pos.wrapping_add(1);
                    return Ok(Object(Box::new(m)));
                }
                return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedToken, self.pos));
            }
        }
        if b == b'[' {
            if unlikely(depth >= tape::TAPE_MAX_DEPTH) {
                return Err(tape::JsonError::new(tape::JsonErrorKind::DepthLimit, pos));
            }
            self.pos = pos.wrapping_add(1);
            self.skip_ws();
            let mut arr = Vector::<Value>::new();
            if self.pos < n && unsafe *(p + self.pos) == b']' {
                self.pos = self.pos.wrapping_add(1);
                return Ok(Array(Box::new(arr)));
            }
            loop {
                let elem = self.parse_val(depth.wrapping_add(1))?;
                arr.push(elem);
                self.skip_ws();
                if unlikely(self.pos >= n) {
                    return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedEof, self.pos));
                }
                let sep = unsafe *(p + self.pos);
                if likely(sep == b',') {
                    self.pos = self.pos.wrapping_add(1);
                    continue;
                }
                if likely(sep == b']') {
                    self.pos = self.pos.wrapping_add(1);
                    return Ok(Array(Box::new(arr)));
                }
                return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedToken, self.pos));
            }
        }
        if b == b't' {
            if likely(pos.wrapping_add(4) <= n && unsafe ptr::read_unaligned::<u32>(p + pos) == 0x6575_7274u32) {
                self.pos = pos.wrapping_add(4);
                return Ok(Bool(true));
            }
            return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedToken, pos));
        }
        if b == b'f' {
            if likely(
                pos.wrapping_add(5) <= n && unsafe ptr::read_unaligned::<u32>(p + pos) == 0x736C_6166u32 && unsafe *(p + pos.wrapping_add(
                    4,
                )) == b'e',
            ) {
                self.pos = pos.wrapping_add(5);
                return Ok(Bool(false));
            }
            return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedToken, pos));
        }
        if b == b'n' {
            if likely(pos.wrapping_add(4) <= n && unsafe ptr::read_unaligned::<u32>(p + pos) == 0x6C6C_756Eu32) {
                self.pos = pos.wrapping_add(4);
                return Ok(Null);
            }
            return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedToken, pos));
        }
        if b == b'-' || b.wrapping_sub(b'0') <= 9u8 {
            return self.parse_number();
        }
        return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedToken, pos));
    }
}

/// Parse UTF-8 JSON `src` directly in a single pass into an owned `SmallMap`-backed [`Value`].
pub fn parse_value(src: str) Result<Value, tape::JsonError> {
    if unlikely(src.len() == 0) {
        return Err(tape::JsonError::new(tape::JsonErrorKind::Empty, 0));
    }
    let mut p = DirectValueParser { p: src.ptr(), n: src.len(), pos: 0, str_buf: Vector::<u8>::new() };
    p.skip_ws();
    if unlikely(p.pos >= p.n) {
        return Err(tape::JsonError::new(tape::JsonErrorKind::Empty, 0));
    }
    let root = p.parse_val(0)?;
    p.skip_ws();
    if unlikely(p.pos < p.n) {
        return Err(tape::JsonError::new(tape::JsonErrorKind::TrailingData, p.pos));
    }
    return Ok(root);
}

/// Parse raw bytes `data` (with SIMD UTF-8 validation) directly in a single pass into an owned [`Value`].
pub fn parse_value_bytes(data: []u8) Result<Value, tape::JsonError> {
    if unlikely(!utf8::validate_utf8(data)) {
        return Err(tape::JsonError::new(tape::JsonErrorKind::InvalidUtf8, 0));
    }
    return parse_value(unsafe str::from_raw(data.ptr, data.len));
}
