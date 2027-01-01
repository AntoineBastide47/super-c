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

fn push_spaces(out: &mut String, count: usize) {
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

// ============================================================================
// Arena-backed, key-interned mutable JSON DOM
// ============================================================================

const ARENA_OBJ_HASH_THRESHOLD: usize = 16;
const ARENA_MAX_DEPTH: usize = 1024;
const VAL_TAG_NULL: u8 = 0u8;
const VAL_TAG_BOOL: u8 = 1u8;
const VAL_TAG_INT: u8 = 2u8;
const VAL_TAG_UINT: u8 = 3u8;
const VAL_TAG_FLOAT: u8 = 4u8;
const VAL_TAG_STR: u8 = 5u8;
const VAL_TAG_ARRAY: u8 = 6u8;
const VAL_TAG_OBJECT: u8 = 7u8;

@always_inline
const fn arena_align_up(n: usize, align: usize) usize
    requires align > 0 && (align & align - 1) == 0 && n <= usize::MAX - (align - 1)
    ensures |r| r >= n && r <= n + (align - 1) && (r & align - 1) == 0
{
    return n + (align - 1) & ~(align - 1);
}

const fn arena_next_pow2(min_cap: usize) usize
    requires min_cap <= isize::MAX as usize
    ensures |r| r >= 16 && r >= min_cap && (r & r - 1) == 0
{
    if min_cap <= 16 {
        return 16;
    }
    let mut c: usize = 16;
    while c < min_cap
        invariant c >= 16 && (c & c - 1) == 0 && c as int <= min_cap as int * 2
        decreases min_cap as int * 2 - c as int
    {
        c = c + c;
    }
    return c;
}

@always_inline
const fn arena_str_alloc_bytes(n: usize) Option<usize>
    ensures |r| switch r {
        Some(total) => total == n + 4 && total <= isize::MAX as usize,
        None => true,
    }
{
    let max_str = if isize::MAX as usize < 0xFFFF_FFFFusize {
        isize::MAX as usize - 4usize
    } else {
        0xFFFF_FFFFusize
    };
    if n > max_str {
        return None;
    }
    return Some(n + 4);
}

@always_inline
const fn arena_array_alloc_bytes(n: usize) Option<(usize, usize)>
    ensures |r| switch r {
        Some((elems_off, total)) => elems_off >= sizeof(ArenaArrayHeader) && total >= elems_off && total <= isize::MAX as usize,
        None => true,
    }
{
    let elems_off = sizeof(ArenaArrayHeader);
    if n > (isize::MAX as usize - elems_off) / 9usize {
        return None;
    }
    return Some((elems_off, elems_off + n * 9usize));
}

@always_inline
const fn arena_obj_vals_bytes(cap: usize) Option<usize>
    ensures |r| switch r {
        Some(total) => total <= isize::MAX as usize - sizeof(ArenaObjectHeader) && (cap <= 16 && total == cap * 8 || cap > 16 && total == cap * 9),
        None => true,
    }
{
    let max_bytes = isize::MAX as usize - sizeof(ArenaObjectHeader);
    if cap <= 16 {
        return Some(cap * 8);
    }
    if cap > max_bytes / 9 {
        return None;
    }
    return Some(cap * 9);
}

@derive(Copy)
struct ArenaShapeLayout {
    sigs_off: usize,
    keys_off: usize,
    hash_cap: usize,
    hmask: usize,
    buckets_off: usize,
    total: usize,
    use_hash: bool,
}

const fn arena_shape_layout(n: usize) Option<ArenaShapeLayout>
    ensures |r| switch r {
        Some(lay) => lay.sigs_off >= sizeof(ArenaObjectShape) && lay.keys_off >= lay.sigs_off && lay.total >= lay.keys_off && lay.total <= isize::MAX as usize && (!lay.use_hash || lay.hash_cap >= 16 && lay.hash_cap <= isize::MAX as usize / sizeof(u32) && (lay.hash_cap & lay.hash_cap - 1) == 0 && lay.hmask == lay.hash_cap - 1),
        None => true,
    }
{
    let sigs_off = arena_align_up(sizeof(ArenaObjectShape), alignof(u64));
    let pair_size = sizeof(u64) + sizeof(*const u8);
    if n > (isize::MAX as usize - sigs_off) / pair_size {
        return None;
    }
    let keys_off = sigs_off + n * sizeof(u64);
    let after_keys = keys_off + n * sizeof(*const u8);
    let use_hash = n > ARENA_OBJ_HASH_THRESHOLD;
    if !use_hash {
        return Some(
            ArenaShapeLayout {
                sigs_off: sigs_off,
                keys_off: keys_off,
                hash_cap: 0,
                hmask: 0,
                buckets_off: 0,
                total: after_keys,
                use_hash: false,
            },
        );
    }
    if n > 0x3FFF_FFFFusize || n * 2 > isize::MAX as usize {
        return None;
    }
    let hash_cap = arena_next_pow2(n * 2);
    let hmask = hash_cap - 1;
    if hash_cap > (isize::MAX as usize - after_keys) / sizeof(u32) {
        return None;
    }
    let total = after_keys + hash_cap * sizeof(u32);
    return Some(
        ArenaShapeLayout {
            sigs_off: sigs_off,
            keys_off: keys_off,
            hash_cap: hash_cap,
            hmask: hmask,
            buckets_off: after_keys,
            total: total,
            use_hash: true,
        },
    );
}

// 64-bit key signature: high byte = min(len, 255), low 56 bits = first min(len, 7) bytes (zero-padded).
// Lossless and bijective for every key with `len <= 7` (even containing NUL bytes).
@always_inline
const fn arena_key_sig7(p: *const u8, n: usize) u64 {
    let clamped = if n < 255usize {
        n
    } else {
        255usize
    };
    let mut pref: u64 = 0u64;
    if n >= 7 {
        let lo = (unsafe ptr::read_unaligned::<u32>(p)) as u64;
        let hi = (unsafe ptr::read_unaligned::<u32>(p + 3)) as u64;
        pref = lo | hi >> 8u64 << 32u64;
    } else if n >= 4 {
        let lo = (unsafe ptr::read_unaligned::<u32>(p)) as u64;
        let mut hi: u64 = 0u64;
        if n == 6 {
            hi = unsafe ptr::read_unaligned::<u16>(p + 4);
        } else if n == 5 {
            hi = unsafe *(p + 4);
        }
        pref = lo | hi << 32u64;
    } else if n == 3 {
        pref = (unsafe ptr::read_unaligned::<u16>(p)) as u64 | (unsafe *(p + 2)) as u64 << 16u64;
    } else if n == 2 {
        pref = unsafe ptr::read_unaligned::<u16>(p);
    } else if n == 1 {
        pref = unsafe *p;
    }
    return clamped as u64 << 56u64 | pref;
}

@always_inline
const fn shape_lut_slot(sig: u64) usize
    ensures |r| r < 64
{
    let x = sig ^ sig >> 30u64;
    return (x.wrapping_mul(0xBF58_476D_1CE4_E5B9u64) >> 58u64) as usize;
}

@always_inline
const fn arena_hash_bytes(p: *const u8, n: usize) u64
    panics if false
{
    if n <= 8 {
        let mut w: u64 = 0u64;
        if n == 8 {
            w = unsafe ptr::read_unaligned::<u64>(p);
        } else if n >= 4 {
            let lo = (unsafe ptr::read_unaligned::<u32>(p)) as u64;
            let hi = (unsafe ptr::read_unaligned::<u32>(p + (n - 4))) as u64;
            w = lo | hi << 32u64;
        } else if n == 3 {
            w = (unsafe ptr::read_unaligned::<u16>(p)) as u64 | (unsafe *(p + 2)) as u64 << 16u64;
        } else if n == 2 {
            w = unsafe ptr::read_unaligned::<u16>(p);
        } else if n == 1 {
            w = unsafe *p;
        }
        let x = (w ^ (n as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15u64)).wrapping_mul(0xBF58_476D_1CE4_E5B9u64);
        return x ^ x >> 31u64;
    }
    if n <= 16 {
        let lo = unsafe ptr::read_unaligned::<u64>(p);
        let hi = unsafe ptr::read_unaligned::<u64>(p + (n - 8));
        let mut h = lo ^ (hi ^ hi >> 32u64).wrapping_mul(0x9E37_79B9_7F4A_7C15u64) ^ n as u64;
        h = (h ^ h >> 30u64).wrapping_mul(0xBF58_476D_1CE4_E5B9u64);
        h = (h ^ h >> 27u64).wrapping_mul(0x94D0_49BB_1331_11EBu64);
        return h ^ h >> 31u64;
    }
    let mut h: u64 = 0x517C_C1B7_2722_0A95u64 ^ n as u64;
    let mut i: usize = 0;
    while n - i >= 8
        invariant i <= n
        decreases n - i
    {
        let v = unsafe ptr::read_unaligned::<u64>(p + i);
        h = (h ^ v).wrapping_mul(0x9E37_79B9_7F4A_7C15u64);
        h ^= h >> 32u64;
        i += 8;
    }
    let tail = unsafe ptr::read_unaligned::<u64>(p + (n - 8));
    h = (h ^ tail).wrapping_mul(0xBF58_476D_1CE4_E5B9u64);
    return h ^ h >> 31u64;
}

@always_inline
const fn read_arena_str_raw<'a>(raw: *const u8) str<'a> {
    if raw == null {
        return "";
    }
    let n = (unsafe ptr::read_unaligned::<u32>(raw)) as usize;
    return unsafe str::from_raw(raw + 4, n);
}

@always_inline
const fn arena_str_eq_raw(raw: *const u8, p: *const u8, n: usize) bool
    panics if false
{
    if raw == null {
        return n == 0;
    }
    let rn = (unsafe ptr::read_unaligned::<u32>(raw)) as usize;
    if rn != n {
        return false;
    }
    let mut i: usize = 0;
    while n - i >= 8
        invariant i <= n
        decreases n - i
    {
        if unsafe ptr::read_unaligned::<u64>(raw + 4 + i) != unsafe ptr::read_unaligned::<u64>(p + i) {
            return false;
        }
        i += 8;
    }
    while i < n
        invariant i <= n
        decreases n - i
    {
        if unsafe *(raw + 4 + i) != unsafe *(p + i) {
            return false;
        }
        i += 1;
    }
    return true;
}

fn alloc_arena_str_raw<'a>(a: &mut arena::ArenaAlloc<'a, Global>, s: str) *const u8 {
    let n = s.len();
    if n == 0 {
        return null;
    }
    let total = switch arena_str_alloc_bytes(n) {
        Some(t) => t,
        None => {
            panic("ArenaStr: string exceeds maximum length");
        },
    };
    let p = (unsafe a.alloc(total, 1usize)) as *mut u8;
    unsafe {
        ptr::write_unaligned::<u32>(p, n as u32);
        ptr::copy_nonoverlapping(s.ptr(), p + 4, n);
    }
    return p;
}

// Non-lifetime mirror of `ArenaValue` stored inside arena buffers and `ArenaDoc` so
// `ArenaDoc` can hold both the arena and root without self-referential lifetimes.
@derive(Copy)
enum RawArenaValue {
    Null,
    Bool(bool),
    Int(i64),
    Uint(u64),
    Float(f64),
    Str(*const u8),
    Array(*const u8),
    Object(*const u8),
}

@always_inline
const fn pack_entry_val(v: RawArenaValue) (u8, u64) {
    return switch v {
        Null => (VAL_TAG_NULL, 0u64),
        Bool(b) => (VAL_TAG_BOOL, b as u64),
        Int(i) => (VAL_TAG_INT, i as u64),
        Uint(u) => (VAL_TAG_UINT, u),
        Float(f) => (VAL_TAG_FLOAT, f.to_bits()),
        Str(p) => (VAL_TAG_STR, (p as usize) as u64),
        Array(p) => (VAL_TAG_ARRAY, (p as usize) as u64),
        Object(p) => (VAL_TAG_OBJECT, (p as usize) as u64),
    };
}

@always_inline
const fn unpack_entry_raw(tag: u8, data: u64) RawArenaValue {
    if tag == 2u8 {
        return Int(data as i64);
    }
    if tag == 4u8 {
        return Float(f64::from_bits(data));
    }
    if tag == 5u8 {
        return Str(ptr::from_addr_mut::<u8>(data as usize));
    }
    if tag == 1u8 {
        return Bool(data != 0u64);
    }
    if tag == 3u8 {
        return Uint(data);
    }
    if tag == 7u8 {
        return Object(ptr::from_addr_mut::<u8>(data as usize));
    }
    if tag == 6u8 {
        return Array(ptr::from_addr_mut::<u8>(data as usize));
    }
    return Null;
}

@noinline
const fn unpack_entry_arena_other<'a>(tag: u8, data: u64) ArenaValue<'a>
    panics if false
{
    if tag == 5u8 {
        return Str(ArenaStr::<'a> { raw: ptr::from_addr_mut::<u8>(data as usize) });
    }
    if tag == 7u8 {
        return Object(ArenaObject::<'a> { raw: ptr::from_addr_mut::<u8>(data as usize) });
    }
    if tag == 6u8 {
        return Array(ArenaArray::<'a> { raw: ptr::from_addr_mut::<u8>(data as usize) });
    }
    if tag == 1u8 {
        return Bool(data != 0u64);
    }
    if tag == 3u8 {
        return Uint(data);
    }
    return Null;
}

@always_inline
const fn unpack_entry_arena<'a>(tag: u8, data: u64) ArenaValue<'a>
    panics if false
{
    if tag == 2u8 {
        return Int(data as i64);
    }
    if tag == 4u8 {
        return Float(f64::from_bits(data));
    }
    if tag == 1u8 {
        return Bool(data != 0u64);
    }
    return unpack_entry_arena_other::<'a>(tag, data);
}

@always_inline
const fn unpack_array_elem<'a>(tag: u8, data: u64) ArenaValue<'a>
    panics if false
{
    if tag == 4u8 {
        return Float(f64::from_bits(data));
    }
    if tag == 6u8 {
        return Array(ArenaArray::<'a> { raw: ptr::from_addr_mut::<u8>(data as usize) });
    }
    if tag == 7u8 {
        return Object(ArenaObject::<'a> { raw: ptr::from_addr_mut::<u8>(data as usize) });
    }
    if tag == 2u8 {
        return Int(data as i64);
    }
    return unpack_entry_arena_other::<'a>(tag, data);
}

@always_inline
const fn arena_val_to_raw<'a>(v: ArenaValue<'a>) RawArenaValue {
    return switch v {
        Null => RawArenaValue::Null,
        Bool(b) => Bool(b),
        Int(i) => Int(i),
        Uint(u) => Uint(u),
        Float(f) => Float(f),
        Str(s) => Str(s.raw),
        Array(a) => Array(a.raw),
        Object(o) => Object(o.raw),
    };
}

// Scratch entry used only on slow/unpredicted parse paths before finalizing into `ArenaObjectShape` + `vals`.
@derive(Copy)
struct ScratchArenaEntry {
    key: *const u8,
    key_sig: u64,
    key_hash: u64,
    val_data: u64,
    val_tag: u8,
    _pad: [u8; 7],
}

// 16-byte compact array header with tag-separated storage (`[vals: u64 * cap][tags: u8 * cap]`).
@derive(Copy)
struct ArenaArrayHeader {
    len: u32,
    cap: u32,
    vals: *mut u64,
}

// 96-byte shared immutable object schema allocated inside a `ValueArena`.
// Layout: `[ArenaObjectShape (96 B)][sigs: u64 * len][keys: (*const u8) * len][optional buckets: u32 * hash_cap]`.
// For `len <= 16` (`hash_mask == 0`), `lut` is an L1-resident 64-slot open-addressed index table (`idx + 1`, `0` = empty).
@derive(Copy)
struct ArenaObjectShape {
    len: u32,
    hash_mask: u32,
    sigs: *const u64,
    keys: *const *const u8,
    buckets: *const u32,
    lut: [u8; 64],
    all_keys_clean: bool,
}

const fn shape_all_keys_clean(keys: *const *const u8, len: usize) bool {
    for i in 0..len {
        let k = read_arena_str_raw(unsafe *(keys + i));
        if !s1::is_clean_json_key(k) {
            return false;
        }
    }
    return true;
}

// 32-byte mutable object header pointing to an immutable `ArenaObjectShape` and per-object values.
// Indices `0..16` always store their 4-bit value tag inline in `tags16`.
// When `cap > 16`, full `u8` tags for all `0..cap` live right after `vals` at `(vals as *mut u8) + cap * 8`.
@derive(Copy)
struct ArenaObjectHeader {
    shape: *const ArenaObjectShape,
    vals: *mut u64,
    tags16: u64,
    cap: u32,
    _pad: u32,
}

@always_inline
const fn obj_get_tag(hdr: &ArenaObjectHeader, idx: usize) u8
    panics if false
{
    if likely(idx < 16usize) {
        return (hdr.tags16 >> (idx << 2) as u64 & 0xFu64) as u8;
    }
    return unsafe *(hdr.vals as *const u8 + (hdr.cap as usize).wrapping_mul(8usize) + idx);
}

@always_inline
const fn obj_set_tag(hdr: &mut ArenaObjectHeader, idx: usize, tag: u8)
    panics if false
{
    if likely(idx < 16usize) {
        let sh = (idx << 2) as u64;
        hdr.tags16 = hdr.tags16 & ~(0xFu64 << sh) | (tag as u64 & 0xFu64) << sh;
    }
    if unlikely(hdr.cap > 16u32) {
        unsafe *(hdr.vals as *mut u8 + (hdr.cap as usize).wrapping_mul(8usize) + idx) = tag;
    }
}

const fn shape_populate_lut(lut: *mut u8, sigs: *const u64, len: usize)
    requires len <= 16
{
    for z in 0..64 {
        unsafe *(lut + z) = 0u8;
    }
    for i in 0..len {
        let sig = unsafe *(sigs + i);
        let mut b = shape_lut_slot(sig);
        let mut step: usize = 0;
        while step < 64usize
            invariant step <= 64 && b < 64
            decreases 64 - step
        {
            if unsafe *(lut + b) == 0u8 {
                unsafe *(lut + b) = (i + 1) as u8;
                break;
            }
            b = b.wrapping_add(1) & 63usize;
            step += 1;
        }
    }
}

const fn shape_populate_buckets(keys: *const *const u8, len: usize, buckets: *mut u32, hash_cap: usize)
    requires hash_cap >= 16 && hash_cap <= isize::MAX as usize / sizeof(u32) && (hash_cap & hash_cap - 1) == 0
{
    let hmask = hash_cap - 1;
    unsafe memset(buckets, 0, hash_cap * sizeof(u32));
    for i in 0..len {
        let kstr = read_arena_str_raw(unsafe *(keys + i));
        let h = arena_hash_bytes(kstr.ptr(), kstr.len());
        let mut b = h as usize & hmask;
        let mut step: usize = 0;
        while step < hash_cap
            invariant step <= hash_cap && b <= hmask
            decreases hash_cap - step
        {
            if unsafe *(buckets + b) == 0u32 {
                unsafe *(buckets + b) = (i + 1) as u32;
                break;
            }
            b = b.wrapping_add(1) & hmask;
            step += 1;
        }
    }
}

const fn shape_find_index(shape: &ArenaObjectShape, kp: *const u8, kn: usize, want_sig: u64) Option<usize> {
    if shape.len == 0u32 {
        return None;
    }
    if shape.hash_mask == 0u32 {
        let lut_p: *const u8 = &shape.lut[0];
        let mut b = shape_lut_slot(want_sig);
        let mut step: usize = 0;
        while step < 64usize
            invariant step <= 64 && b < 64
            decreases 64 - step
        {
            let slot = unsafe *(lut_p + b);
            if slot == 0u8 {
                return None;
            }
            let idx = (slot - 1u8) as usize;
            if unsafe *(shape.sigs + idx) == want_sig && (kn <= 7 || arena_str_eq_raw(
                unsafe *(shape.keys + idx),
                kp,
                kn,
            )) {
                return Some(idx);
            }
            b = b.wrapping_add(1) & 63usize;
            step += 1;
        }
        return None;
    }
    let hmask = shape.hash_mask as usize;
    let h = arena_hash_bytes(kp, kn);
    let mut b = h as usize & hmask;
    let mut step: usize = 0;
    loop
        invariant b <= hmask && step <= hmask
        decreases hmask - step
    {
        let slot = unsafe *(shape.buckets + b);
        if slot == 0u32 {
            return None;
        }
        let idx = (slot - 1u32) as usize;
        if unsafe *(shape.sigs + idx) == want_sig && (kn <= 7 || arena_str_eq_raw(unsafe *(shape.keys + idx), kp, kn)) {
            return Some(idx);
        }
        if step == hmask {
            break;
        }
        b = b.wrapping_add(1) & hmask;
        step += 1;
    }
    return None;
}

unsafe const fn arena_shape_hash_dedup(
    buckets: *mut u32,
    sigs: *mut u64,
    keys: *mut *const u8,
    vals: *mut u64,
    hdr: &mut ArenaObjectHeader,
    hash_cap: usize,
    hmask: usize,
    kptr: *const u8,
    ksig: u64,
    khash: u64,
    val_tag: u8,
    val_data: u64,
    actual_len: &mut usize,
)
    requires hash_cap >= 16 && hmask == hash_cap - 1 && (hash_cap & hmask) == 0
    requires *actual_len < hash_cap && *actual_len < 0xFFFF_FFFFusize
    ensures *actual_len <= old(*actual_len) + 1
{
    let mut b = khash as usize & hmask;
    let mut step: usize = 0;
    while step < hash_cap
        invariant step <= hash_cap && b <= hmask && *actual_len == old(*actual_len)
        decreases hash_cap - step
    {
        let slot = *(buckets + b);
        if slot == 0u32 {
            let idx = *actual_len;
            *(sigs + idx) = ksig;
            *(keys + idx) = kptr;
            *(vals + idx) = val_data;
            obj_set_tag(hdr, idx, val_tag);
            *actual_len += 1;
            *(buckets + b) = (*actual_len) as u32;
            return;
        }
        let existing_idx = (slot - 1u32) as usize;
        if *(keys + existing_idx) == kptr {
            *(vals + existing_idx) = val_data;
            obj_set_tag(hdr, existing_idx, val_tag);
            return;
        }
        b = b.wrapping_add(1) & hmask;
        step += 1;
    }
}

@derive(Copy)
struct KeySlot {
    ptr: *const u8,
    key_sig: u64,
    hash: u64,
}

struct KeyInterner {
    slots: Vector<KeySlot>,
    count: usize,
    has_empty: bool,
}

extend KeySlot as Default {
    const fn default() KeySlot
        panics if false
    {
        return KeySlot { ptr: null, key_sig: 0u64, hash: 0u64 };
    }
}

extend KeyInterner {
    const fn new() KeyInterner
        ensures |r| r.count == 0 && !r.has_empty
    {
        return KeyInterner { slots: Vector::<KeySlot>::new(), count: 0, has_empty: false };
    }

    fn grow_to(self: &mut Self, new_cap: usize)
        requires new_cap >= 32 && (new_cap & new_cap - 1) == 0 && new_cap as int <= Vector::<KeySlot>::max_len()
        ensures self.slots.view().len() == new_cap as int && self.count == old(self.count) && self.has_empty == old(self.has_empty)
    {
        let mut next = Vector::<KeySlot>::new();
        next.resize_default(new_cap);
        let mask = new_cap - 1;
        let old_len = self.slots.len();
        let mut i: usize = 0;
        while i < old_len
            invariant i <= old_len && old_len == self.slots.view().len() as usize && next.view().len() == new_cap as int
            decreases old_len - i
        {
            let slot = self.slots[i];
            if slot.ptr != null {
                let mut idx = slot.hash as usize & mask;
                let mut step: usize = 0;
                while step < new_cap
                    invariant step <= new_cap && idx < new_cap && next.view().len() == new_cap as int
                    decreases new_cap - step
                {
                    if next[idx].ptr == null {
                        next[idx] = slot;
                        break;
                    }
                    idx = idx.wrapping_add(1) & mask;
                    step += 1;
                }
            }
            i += 1;
        }
        self.slots = next;
    }

    @noinline
    fn ensure_cap_for_insert(self: &mut Self) {
        if self.slots.is_empty() {
            self.grow_to(64);
        } else {
            let non_empty = self.count - if self.has_empty {
                1usize
            } else {
                0usize
            };
            let cur_cap = self.slots.len();
            if non_empty >= cur_cap - cur_cap / 4 {
                assert(cur_cap >= 32 && (cur_cap & cur_cap - 1) == 0, "KeyInterner: invalid table capacity");
                assert(cur_cap <= isize::MAX as usize / sizeof(KeySlot) / 4, "KeyInterner: capacity overflow");
                let next_cap = if cur_cap < 4096 {
                    cur_cap << 2
                } else {
                    cur_cap + cur_cap
                };
                self.grow_to(next_cap);
            }
        }
    }

    fn intern<'a>(self: &mut Self, key: str, a: &mut arena::ArenaAlloc<'a, Global>) (*const u8, u64, u64) {
        let kp = key.ptr();
        let kn = key.len();
        let ksig = arena_key_sig7(kp, kn);
        let h = arena_hash_bytes(kp, kn);
        if kn == 0 {
            if !self.has_empty {
                self.has_empty = true;
                self.count = self.count.wrapping_add(1);
            }
            return null, 0u64, h;
        }
        self.ensure_cap_for_insert();
        let cap = self.slots.len();
        let mask = cap - 1;
        let mut idx = h as usize & mask;
        for _ in 0..cap {
            let slot = self.slots[idx];
            if slot.ptr == null {
                let p = alloc_arena_str_raw(a, key);
                self.slots[idx] = KeySlot { ptr: p, key_sig: ksig, hash: h };
                self.count = self.count.wrapping_add(1);
                return p, ksig, h;
            }
            if slot.key_sig == ksig && (kn <= 7 || slot.hash == h && arena_str_eq_raw(slot.ptr, kp, kn)) {
                return slot.ptr, ksig, h;
            }
            idx = idx.wrapping_add(1) & mask;
        }
        panic("KeyInterner: table full");
    }

    const fn clear(self: &mut Self)
        ensures self.count == 0 && !self.has_empty
    {
        let n = self.slots.len();
        let mut i: usize = 0;
        while i < n
            invariant i <= n && n == self.slots.view().len() as usize
            decreases n - i
        {
            self.slots[i] = KeySlot { ptr: null, key_sig: 0u64, hash: 0u64 };
            i += 1;
        }
        self.count = 0;
        self.has_empty = false;
    }

    // Frees the probe table once an `ArenaDoc` finishes parsing while keeping `count`.
    fn release_table(self: &mut Self) {
        self.slots = Vector::<KeySlot>::new();
    }
}

/// Thin borrowed UTF-8 string stored inside a [`ValueArena`] (`null` for `""` with zero arena
/// bytes; non-empty points to `[u32 len][utf8 bytes]`).
@derive(Copy)
pub struct ArenaStr<'a> {
    raw: *const u8,
}

extend<'a> ArenaStr<'a> {
    @trusted
    pub spec fn view(self: &Self) Seq<u8>;

    /// Construct an empty [`ArenaStr`] with zero arena allocation.
    @always_inline
    @trusted
    pub const fn new() ArenaStr<'a>
        ensures |r| r.view() == Seq::<u8>::empty()
    {
        return ArenaStr::<'a> { raw: null };
    }

    @always_inline
    pub const fn len(self: Self) usize {
        if self.raw == null {
            return 0;
        }
        return (unsafe ptr::read_unaligned::<u32>(self.raw)) as usize;
    }

    @always_inline
    pub const fn is_empty(self: Self) bool {
        return self.raw == null;
    }

    @always_inline
    @trusted
    pub const fn as_str(self: &Self) str<'a>
        ensures |r| r.view() == self.view()
    {
        return read_arena_str_raw(self.raw);
    }

    /// Canonical arena address of this string (`null` for `""`); interned keys share one pointer.
    @always_inline
    pub const fn raw_ptr(self: Self) *const u8 {
        return self.raw;
    }

    /// Copy into an owned [`CompactStr`].
    pub fn to_compact_str(self: Self) CompactStr {
        return CompactStr::from_str(self.as_str());
    }

    /// Copy into an owned `String`.
    pub fn to_string(self: Self) String {
        return String::from_str(self.as_str());
    }
}

extend<'a> ArenaStr<'a> as Eq {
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

extend<'a> ArenaStr<'a> as Hash {
    spec fn hash_chunks(self: &Self) Seq<Seq<u8>> {
        return Seq::<Seq<u8>>::empty().push(self.view()).push(Seq::<u8>::empty().push(0xFF));
    }

    lemma hash_equiv(a: &Self, b: &Self) {}

    pub fn hash_into<H: Hasher>(self: &Self, h: &mut H) {
        self.as_str().hash_into(h);
    }
}

extend<'a> str as Equivalent<ArenaStr<'a>> {
    pub const fn equivalent(self: &str, key: &ArenaStr<'a>) bool {
        return *self == key.as_str();
    }
}

@always_inline
const fn raw_to_arena_value<'a>(v: RawArenaValue) ArenaValue<'a> {
    return switch v {
        RawArenaValue::Null => Null,
        RawArenaValue::Bool(b) => Bool(b),
        RawArenaValue::Int(i) => Int(i),
        RawArenaValue::Uint(u) => Uint(u),
        RawArenaValue::Float(f) => Float(f),
        RawArenaValue::Str(p) => Str(ArenaStr::<'a> { raw: p }),
        RawArenaValue::Array(p) => Array(ArenaArray::<'a> { raw: p }),
        RawArenaValue::Object(p) => Object(ArenaObject::<'a> { raw: p }),
    };
}

/// Borrowed handle to a contiguous JSON array allocated inside a [`ValueArena`].
@derive(Copy)
pub struct ArenaArray<'a> {
    raw: *const u8,
}

extend<'a> ArenaArray<'a> {
    /// Construct an empty array handle (`[]`) with zero arena allocation.
    @always_inline
    pub const fn empty() ArenaArray<'a> {
        return ArenaArray::<'a> { raw: null };
    }

    @always_inline
    pub const fn len(self: Self) usize {
        if self.raw == null {
            return 0;
        }
        return (unsafe (*(self.raw as *const ArenaArrayHeader)).len) as usize;
    }

    @always_inline
    pub const fn is_empty(self: Self) bool {
        return self.len() == 0;
    }

    /// Return the element at `index`, or `None` if out of bounds.
    @always_inline
    pub const fn at(self: Self, index: usize) Option<ArenaValue<'a>> {
        if self.raw == null {
            return None;
        }
        let hdr = unsafe *(self.raw as *const ArenaArrayHeader);
        if index >= hdr.len as usize {
            return None;
        }
        let val = unsafe *(hdr.vals + index);
        let tag = unsafe *(hdr.vals as *const u8 + (hdr.cap as usize << 3) + index);
        return Some(unpack_array_elem::<'a>(tag, val));
    }

    @always_inline
    pub const fn iter(self: Self) ArenaArrayIter<'a> {
        if self.raw == null {
            return ArenaArrayIter::<'a> { vals: null, tags: null, idx: 0, len: 0 };
        }
        let hdr = unsafe *(self.raw as *const ArenaArrayHeader);
        let tags = unsafe (hdr.vals as *const u8 + (hdr.cap as usize << 3));
        return ArenaArrayIter::<'a> { vals: hdr.vals, tags: tags, idx: 0, len: hdr.len as usize };
    }
}

/// Iterator yielding [`ArenaValue`] elements of an [`ArenaArray`].
pub struct ArenaArrayIter<'a>
    invariant self.idx <= self.len
{
    vals: *const u64,
    tags: *const u8,
    idx: usize,
    len: usize,
}

extend<'a> ArenaArrayIter<'a> as Iterator<ArenaValue<'a>> {
    @always_inline
    pub fn next(self: &mut Self) Option<ArenaValue<'a>> {
        if self.idx >= self.len {
            return None;
        }
        let i = self.idx;
        self.idx = i + 1;
        let val = unsafe *(self.vals + i);
        let tag = unsafe *(self.tags + i);
        return Some(unpack_array_elem::<'a>(tag, val));
    }

    pub fn size_hint(self: &Self) (usize, Option<usize>) {
        let rem = self.len - self.idx;
        return rem, Some(rem);
    }
}

/// Borrowed handle to a mutable JSON object allocated inside a [`ValueArena`].
///
/// Shares an immutable [`ArenaObjectShape`] schema across structurally identical objects for
/// compact storage and O(1) L1-resident key lookup while storing per-object values contiguously.
@derive(Copy)
pub struct ArenaObject<'a> {
    raw: *const u8,
}

@noinline
@cold
const fn arena_object_get_lut_slow<'a>(
    shape_ptr: *const ArenaObjectShape,
    hdr_ptr: *const ArenaObjectHeader,
    kp: *const u8,
    kn: usize,
    want_sig: u64,
    start_b: usize,
) Option<ArenaValue<'a>> {
    let shape = unsafe &*shape_ptr;
    let lut_p: *const u8 = &shape.lut[0];
    let mut b = start_b & 63usize;
    let mut step: usize = 0;
    while step < 63usize
        invariant step <= 63 && b < 64
        decreases 63 - step
    {
        let slot = unsafe *(lut_p + b);
        if slot == 0u8 {
            return None;
        }
        let idx = (slot - 1u8) as usize;
        if unsafe *(shape.sigs + idx) == want_sig && (kn <= 7 || arena_str_eq_raw(unsafe *(shape.keys + idx), kp, kn)) {
            let hdr = unsafe &*hdr_ptr;
            let tag = (hdr.tags16 >> ((idx & 15usize) << 2) as u64 & 0xFu64) as u8;
            return Some(unpack_entry_arena::<'a>(tag, unsafe *(hdr.vals + idx)));
        }
        b = b.wrapping_add(1) & 63usize;
        step += 1;
    }
    return None;
}

@noinline
const fn arena_object_get_hashed<'a>(
    shape_ptr: *const ArenaObjectShape,
    hdr_ptr: *const ArenaObjectHeader,
    kp: *const u8,
    kn: usize,
    want_sig: u64,
) Option<ArenaValue<'a>> {
    let shape = unsafe &*shape_ptr;
    let hmask = shape.hash_mask as usize;
    let h = arena_hash_bytes(kp, kn);
    let mut b = h as usize & hmask;
    let mut step: usize = 0;
    loop
        invariant b <= hmask && step <= hmask
        decreases hmask - step
    {
        let slot = unsafe *(shape.buckets + b);
        if slot == 0u32 {
            return None;
        }
        let idx = (slot - 1u32) as usize;
        if unsafe *(shape.sigs + idx) == want_sig && (kn <= 7 || arena_str_eq_raw(unsafe *(shape.keys + idx), kp, kn)) {
            let hdr = unsafe &*hdr_ptr;
            let tag = obj_get_tag(hdr, idx);
            return Some(unpack_entry_arena::<'a>(tag, unsafe *(hdr.vals + idx)));
        }
        if step == hmask {
            break;
        }
        b = b.wrapping_add(1) & hmask;
        step += 1;
    }
    return None;
}

extend<'a> ArenaObject<'a> {
    /// Construct an empty object handle (`{}`) with zero arena allocation.
    @always_inline
    pub const fn empty() ArenaObject<'a> {
        return ArenaObject::<'a> { raw: null };
    }

    @always_inline
    pub const fn len(self: Self) usize {
        if self.raw == null {
            return 0;
        }
        let shape = unsafe (*(self.raw as *const ArenaObjectHeader)).shape;
        if shape == null {
            return 0;
        }
        return (unsafe (*shape).len) as usize;
    }

    @always_inline
    pub const fn is_empty(self: Self) bool {
        return self.len() == 0;
    }

    /// Look up `key` without allocating in O(1) time via the shared [`ArenaObjectShape`] index.
    @always_inline
    pub const fn get(self: Self, key: str) Option<ArenaValue<'a>> {
        if unlikely(self.raw == null) {
            return None;
        }
        let hdr_ptr = self.raw as *const ArenaObjectHeader;
        let hdr = unsafe &*hdr_ptr;
        let shape_ptr = hdr.shape;
        if unlikely(shape_ptr == null) {
            return None;
        }
        let shape = unsafe &*shape_ptr;
        let kp = key.ptr();
        let kn = key.len();
        let want_sig = arena_key_sig7(kp, kn);
        if likely(shape.hash_mask == 0u32) {
            let b = shape_lut_slot(want_sig);
            let lut_p: *const u8 = &shape.lut[0];
            let slot = unsafe *(lut_p + b);
            if likely(slot != 0u8) {
                let idx = (slot - 1u8) as usize;
                if likely(
                    unsafe *(shape.sigs + idx) == want_sig && (kn <= 7 || arena_str_eq_raw(
                        unsafe *(shape.keys + idx),
                        kp,
                        kn,
                    )),
                ) {
                    let tag = (hdr.tags16 >> ((idx & 15usize) << 2) as u64 & 0xFu64) as u8;
                    return Some(unpack_entry_arena::<'a>(tag, unsafe *(hdr.vals + idx)));
                }
                return arena_object_get_lut_slow::<'a>(
                    shape_ptr,
                    hdr_ptr,
                    kp,
                    kn,
                    want_sig,
                    b.wrapping_add(1) & 63usize,
                );
            }
            return None;
        }
        return arena_object_get_hashed::<'a>(shape_ptr, hdr_ptr, kp, kn, want_sig);
    }

    /// Return `true` if `self` contains `key`.
    @always_inline
    pub const fn contains_key(self: Self, key: str) bool {
        return self.get(key).is_some();
    }

    /// Return the `(key, value)` entry at `index` in insertion order, exposing the interned [`ArenaStr`].
    @always_inline
    pub const fn entry_at(self: Self, index: usize) Option<(ArenaStr<'a>, ArenaValue<'a>)> {
        if self.raw == null {
            return None;
        }
        let hdr = unsafe &*(self.raw as *const ArenaObjectHeader);
        let shape_ptr = hdr.shape;
        if shape_ptr == null {
            return None;
        }
        let shape = unsafe &*shape_ptr;
        if index >= shape.len as usize {
            return None;
        }
        let tag = obj_get_tag(hdr, index);
        return Some(
            (
                ArenaStr::<'a> { raw: unsafe *(shape.keys + index) },
                unpack_entry_arena::<'a>(tag, unsafe *(hdr.vals + index))
            ),
        );
    }

    @always_inline
    pub const fn iter(self: Self) ArenaObjectIter<'a> {
        if self.raw == null {
            return ArenaObjectIter::<'a> { hdr: null, keys: null, idx: 0, len: 0 };
        }
        let hdr_ptr = self.raw as *const ArenaObjectHeader;
        let shape_ptr = unsafe (*hdr_ptr).shape;
        if shape_ptr == null {
            return ArenaObjectIter::<'a> { hdr: null, keys: null, idx: 0, len: 0 };
        }
        let shape = unsafe &*shape_ptr;
        return ArenaObjectIter::<'a> { hdr: hdr_ptr, keys: shape.keys, idx: 0, len: shape.len as usize };
    }
}

/// Iterator yielding `(str, ArenaValue)` pairs of an [`ArenaObject`] in insertion order.
pub struct ArenaObjectIter<'a>
    invariant self.idx <= self.len
{
    hdr: *const ArenaObjectHeader,
    keys: *const *const u8,
    idx: usize,
    len: usize,
}

extend<'a> ArenaObjectIter<'a> as Iterator<(str<'a>, ArenaValue<'a>)> {
    @always_inline
    pub fn next(self: &mut Self) Option<(str<'a>, ArenaValue<'a>)> {
        if self.idx >= self.len {
            return None;
        }
        let i = self.idx;
        self.idx = i + 1;
        let hdr = unsafe &*self.hdr;
        let tag = obj_get_tag(hdr, i);
        return Some(
            (read_arena_str_raw(unsafe *(self.keys + i)), unpack_entry_arena::<'a>(tag, unsafe *(hdr.vals + i))),
        );
    }

    pub fn size_hint(self: &Self) (usize, Option<usize>) {
        let rem = self.len - self.idx;
        return rem, Some(rem);
    }
}

/// Compact 16-byte `Copy` dynamically-typed JSON value backed by a [`ValueArena`].
@derive(Copy)
pub enum ArenaValue<'a> {
    Null,
    Bool(bool),
    Int(i64),
    Uint(u64),
    Float(f64),
    Str(ArenaStr<'a>),
    Array(ArenaArray<'a>),
    Object(ArenaObject<'a>),
}

extend<'a> ArenaValue<'a> {
    pub const fn kind(self: Self) tape::JsonKind {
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

    @always_inline
    pub const fn is_null(self: Self) bool {
        return switch self {
            Null => true,
            _ => false,
        };
    }

    @always_inline
    pub const fn as_bool(self: Self) Option<bool> {
        return switch self {
            Bool(b) => Some(b),
            _ => None,
        };
    }

    @always_inline
    pub const fn as_i64(self: Self) Option<i64> {
        return switch self {
            Int(v) => Some(v),
            Uint(u) => if u <= 0x7FFF_FFFF_FFFF_FFFFu64 {
                Some(u as i64)
            } else {
                None
            },
            _ => None,
        };
    }

    @always_inline
    pub const fn as_u64(self: Self) Option<u64> {
        return switch self {
            Uint(u) => Some(u),
            Int(v) => if v >= 0 {
                Some(v as u64)
            } else {
                None
            },
            _ => None,
        };
    }

    @always_inline
    pub const fn as_f64(self: Self) Option<f64> {
        return switch self {
            Float(f) => Some(f),
            Int(v) => Some(v as f64),
            Uint(u) => Some(u as f64),
            _ => None,
        };
    }

    @always_inline
    pub const fn as_str(self: Self) Option<str<'a>> {
        return switch self {
            Str(s) => Some(s.as_str()),
            _ => None,
        };
    }

    @always_inline
    pub const fn as_arena_str(self: Self) Option<ArenaStr<'a>> {
        return switch self {
            Str(s) => Some(s),
            _ => None,
        };
    }

    @always_inline
    pub const fn as_array(self: Self) Option<ArenaArray<'a>> {
        return switch self {
            Array(a) => Some(a),
            _ => None,
        };
    }

    @always_inline
    pub const fn as_object(self: Self) Option<ArenaObject<'a>> {
        return switch self {
            Object(m) => Some(m),
            _ => None,
        };
    }

    /// Look up `key` on a JSON object without allocating.
    @always_inline
    pub const fn get(self: Self, key: str) Option<ArenaValue<'a>> {
        return switch self {
            Object(m) => m.get(key),
            _ => None,
        };
    }

    /// Return `true` if `self` is an object containing `key`.
    @always_inline
    pub const fn contains_key(self: Self, key: str) bool {
        return switch self {
            Object(m) => m.contains_key(key),
            _ => false,
        };
    }

    /// Index an array value safely.
    @always_inline
    pub const fn at(self: Self, index: usize) Option<ArenaValue<'a>> {
        return switch self {
            Array(a) => a.at(index),
            _ => None,
        };
    }

    /// Number of elements in an array or entries in an object (`0` for scalars).
    @always_inline
    pub const fn len(self: Self) usize {
        return switch self {
            Array(a) => a.len(),
            Object(m) => m.len(),
            _ => 0,
        };
    }

    fn dump_into_buf(self: Self, b: &mut tape::DomBuf) {
        switch self {
            Null => b.write_null(),
            Bool(v) => b.write_bool(v),
            Int(v) => b.write_i64(v),
            Uint(u) => b.write_u64(u),
            Float(f) => b.write_f64(f),
            Str(s) => b.write_escaped_str(s.as_str()),
            Array(a) => {
                b.write_byte(b'[');
                let mut it = a.iter();
                let mut first = true;
                while let Some(elem) = it.next() {
                    if !first {
                        b.write_byte(b',');
                    }
                    first = false;
                    elem.dump_into_buf(b);
                }
                b.write_byte(b']');
            },
            Object(m) => {
                b.write_byte(b'{');
                let all_clean = m.raw != null && unsafe {
                    let sh = (*(m.raw as *const ArenaObjectHeader)).shape;
                    sh != null && (*sh).all_keys_clean
                };
                let mut it = m.iter();
                let mut first = true;
                while let Some((k, v)) = it.next() {
                    if !first {
                        b.write_byte(b',');
                    }
                    first = false;
                    if likely(all_clean) {
                        b.write_clean_key_colon(k);
                    } else {
                        b.write_escaped_str(k);
                        b.write_byte(b':');
                    }
                    v.dump_into_buf(b);
                }
                b.write_byte(b'}');
            },
        }
    }

    /// Serialize `self` as compact RFC 8259 JSON into `out` using direct-pointer writes and
    /// schema-cached clean-key blits.
    pub fn dump_into(self: Self, out: &mut String) {
        let mut b = tape::DomBuf::from_string(replace(out, String::new()));
        self.dump_into_buf(&mut b);
        *out = b.into_string();
    }

    /// Serialize `self` as indented pretty-printed JSON into `out`.
    pub fn dump_pretty_into(self: Self, out: &mut String, indent: usize, level: usize) {
        switch self {
            Null => out.push_str("null"),
            Bool(true) => out.push_str("true"),
            Bool(false) => out.push_str("false"),
            Int(v) => jnum::format_i64_into(v, out),
            Uint(u) => jnum::format_u64_into(u, out),
            Float(f) => jnum::format_f64_into(f, out),
            Str(s) => s1::write_escaped_str(s.as_str(), out),
            Array(a) => {
                if a.is_empty() {
                    out.push_str("[]");
                    return;
                }
                out.push_str("[\n");
                let mut it = a.iter();
                let mut first = true;
                while let Some(elem) = it.next() {
                    if !first {
                        out.push_str(",\n");
                    }
                    first = false;
                    push_spaces(out, (level + 1) * indent);
                    elem.dump_pretty_into(out, indent, level + 1);
                }
                out.push_byte(b'\n');
                push_spaces(out, level * indent);
                out.push_byte(b']');
            },
            Object(m) => {
                if m.is_empty() {
                    out.push_str("{}");
                    return;
                }
                out.push_str("{\n");
                let mut it = m.iter();
                let mut first = true;
                while let Some((k, v)) = it.next() {
                    if !first {
                        out.push_str(",\n");
                    }
                    first = false;
                    push_spaces(out, (level + 1) * indent);
                    s1::write_escaped_str(k, out);
                    out.push_str(": ");
                    v.dump_pretty_into(out, indent, level + 1);
                }
                out.push_byte(b'\n');
                push_spaces(out, level * indent);
                out.push_byte(b'}');
            },
        }
    }

    pub fn to_string(self: Self) String {
        let mut out = String::with_capacity(64);
        self.dump_into(&mut out);
        return out;
    }

    pub fn to_string_pretty(self: Self, indent: usize) String {
        let mut out = String::with_capacity(128);
        self.dump_pretty_into(&mut out, indent, 0);
        return out;
    }

    /// Deep-copy into an independently owned heap [`Value`] tree.
    pub fn to_value(self: Self) Value {
        return switch self {
            Null => Value::Null,
            Bool(b) => Bool(b),
            Int(v) => Int(v),
            Uint(u) => Uint(u),
            Float(f) => Float(f),
            Str(s) => Str(s.to_compact_str()),
            Array(a) => {
                let mut out = Vector::<Value>::with_capacity(a.len());
                let mut it = a.iter();
                while let Some(elem) = it.next() {
                    out.push(elem.to_value());
                }
                Array(Box::new(out))
            },
            Object(m) => {
                let n = m.len();
                let mut map = smap::SmallMap::<CompactStr, Value, 6>::new();
                if n > 6 {
                    map.reserve(n);
                }
                let mut it = m.iter();
                while let Some((k, v)) = it.next() {
                    map.insert(CompactStr::from_str(k), v.to_value());
                }
                Object(Box::new(map))
            },
        };
    }

    /// Structural JSON equality against another [`ArenaValue`].
    pub const fn equals(self: Self, other: ArenaValue<'a>) bool {
        return switch (self, other) {
            (Null, Null) => true,
            (Bool(a), Bool(b)) => a == b,
            (Int(a), Int(b)) => a == b,
            (Uint(a), Uint(b)) => a == b,
            (Float(a), Float(b)) => a == b,
            (Str(a), Str(b)) => a.as_str() == b.as_str(),
            (Array(a), Array(b)) => {
                if a.len() != b.len() {
                    return false;
                }
                let mut ia = a.iter();
                let mut ib = b.iter();
                while let Some(va) = ia.next() {
                    let vb = ib.next().unwrap();
                    if !va.equals(vb) {
                        return false;
                    }
                }
                true
            },
            (Object(a), Object(b)) => {
                if a.len() != b.len() {
                    return false;
                }
                let mut it = a.iter();
                while let Some((k, va)) = it.next() {
                    if let Some(vb) = b.get(k) {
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

    /// Structural JSON equality against an owned [`Value`].
    pub fn equals_value(self: Self, other: &Value) bool {
        return switch (self, other) {
            (Null, Value::Null) => true,
            (Bool(a), Value::Bool(b)) => a == *b,
            (Int(a), Value::Int(b)) => a == *b,
            (Uint(a), Value::Uint(b)) => a == *b,
            (Float(a), Value::Float(b)) => a == *b,
            (Str(a), Value::Str(b)) => a.as_str() == b.as_str(),
            (Array(a), Value::Array(b)) => {
                let barr = &**b;
                if a.len() != barr.len() {
                    return false;
                }
                for i in 0..barr.len() {
                    if !a.at(i).unwrap().equals_value(&barr[i]) {
                        return false;
                    }
                }
                true
            },
            (Object(a), Value::Object(b)) => {
                let bmap = &**b;
                if a.len() != bmap.len() {
                    return false;
                }
                let mut it = a.iter();
                while let Some((k, va)) = it.next() {
                    if let Some(vb) = bmap.get_by(&k) {
                        if !va.equals_value(vb) {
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

fn alloc_raw_from_tape<'a, 't>(r: tape::TapeRef<'t>, a: &mut arena::ArenaAlloc<'a, Global>, interner: &mut KeyInterner) RawArenaValue {
    return switch r.kind() {
        tape::JsonKind::Null => Null,
        tape::JsonKind::Bool => Bool(r.as_bool().unwrap()),
        tape::JsonKind::Int64 => Int(r.as_i64().unwrap()),
        tape::JsonKind::Uint64 => Uint(r.as_u64().unwrap()),
        tape::JsonKind::Double => Float(r.as_f64().unwrap()),
        tape::JsonKind::String => Str(alloc_arena_str_raw(a, r.as_str().unwrap())),
        tape::JsonKind::Array => {
            let arr = r.as_array().unwrap();
            let n = arr.len();
            if n == 0 {
                return Array(null);
            }
            let (elems_off, total) = switch arena_array_alloc_bytes(n) {
                Some(pair) => pair,
                None => {
                    panic("ArenaArray: capacity overflow");
                },
            };
            let base = (unsafe a.alloc(total, alignof(u64))) as *mut u8;
            let vals = (unsafe (base + elems_off)) as *mut u64;
            let tags = unsafe (vals as *mut u8 + (n << 3));
            unsafe *(base as *mut ArenaArrayHeader) = ArenaArrayHeader { len: n as u32, cap: n as u32, vals: vals };
            let mut it = arr.iter();
            let mut i: usize = 0;
            while let Some(elem) = it.next() {
                let (et, ed) = pack_entry_val(alloc_raw_from_tape(elem, a, interner));
                unsafe {
                    *(vals + i) = ed;
                    *(tags + i) = et;
                }
                i += 1;
            }
            Array(base)
        },
        tape::JsonKind::Object => {
            let obj = r.as_object().unwrap();
            let n = obj.len();
            if n == 0 {
                return Object(null);
            }
            let lay = switch arena_shape_layout(n) {
                Some(l) => l,
                None => {
                    panic("ArenaObject: capacity overflow");
                },
            };
            let vals_bytes = switch arena_obj_vals_bytes(n) {
                Some(vb) => vb,
                None => {
                    panic("ArenaObject: capacity overflow");
                },
            };
            let shape_base = (unsafe a.alloc(lay.total, alignof(u64))) as *mut u8;
            let sigs = (unsafe (shape_base + lay.sigs_off)) as *mut u64;
            let keys = (unsafe (shape_base + lay.keys_off)) as *mut *const u8;
            let obj_total = sizeof(ArenaObjectHeader).wrapping_add(vals_bytes);
            let obj_base = (unsafe a.alloc(obj_total, alignof(u64))) as *mut u8;
            let vals = (unsafe (obj_base + sizeof(ArenaObjectHeader))) as *mut u64;
            let hdr = unsafe &mut *(obj_base as *mut ArenaObjectHeader);
            hdr.shape = shape_base as *const ArenaObjectShape;
            hdr.vals = vals;
            hdr.tags16 = 0u64;
            hdr.cap = n as u32;
            hdr._pad = 0u32;

            let mut actual_len: usize = 0;
            if lay.use_hash {
                let buckets = (unsafe (shape_base + lay.buckets_off)) as *mut u32;
                unsafe memset(buckets, 0, lay.hash_cap * sizeof(u32));
                let mut it = obj.iter();
                while let Some((k, v)) = it.next() {
                    let (kptr, ksig, khash) = interner.intern(k, a);
                    let val = alloc_raw_from_tape(v, a, interner);
                    let (vtag, vdata) = pack_entry_val(val);
                    if actual_len < lay.hash_cap && actual_len < 0xFFFF_FFFFusize {
                        unsafe arena_shape_hash_dedup(
                            buckets,
                            sigs,
                            keys,
                            vals,
                            hdr,
                            lay.hash_cap,
                            lay.hmask,
                            kptr,
                            ksig,
                            khash,
                            vtag,
                            vdata,
                            &mut actual_len,
                        );
                    }
                }
                let sh = unsafe &mut *(shape_base as *mut ArenaObjectShape);
                sh.len = actual_len as u32;
                sh.hash_mask = lay.hmask as u32;
                sh.sigs = sigs;
                sh.keys = keys;
                sh.buckets = buckets;
                sh.all_keys_clean = shape_all_keys_clean(keys, actual_len);
                for z in 0..64 {
                    sh.lut[z] = 0u8;
                }
            } else {
                let mut it = obj.iter();
                while let Some((k, v)) = it.next() {
                    let (kptr, ksig, _) = interner.intern(k, a);
                    let val = alloc_raw_from_tape(v, a, interner);
                    let (vtag, vdata) = pack_entry_val(val);
                    let mut replaced = false;
                    for j in 0..actual_len {
                        if unsafe *(keys + j) == kptr {
                            unsafe *(vals + j) = vdata;
                            obj_set_tag(hdr, j, vtag);
                            replaced = true;
                            break;
                        }
                    }
                    if !replaced {
                        unsafe {
                            *(sigs + actual_len) = ksig;
                            *(keys + actual_len) = kptr;
                            *(vals + actual_len) = vdata;
                        }
                        obj_set_tag(hdr, actual_len, vtag);
                        actual_len += 1;
                    }
                }
                let sh = unsafe &mut *(shape_base as *mut ArenaObjectShape);
                sh.len = actual_len as u32;
                sh.hash_mask = 0u32;
                sh.sigs = sigs;
                sh.keys = keys;
                sh.buckets = null;
                sh.all_keys_clean = shape_all_keys_clean(keys, actual_len);
                if actual_len <= 16 {
                    shape_populate_lut(&mut sh.lut[0], sigs, actual_len);
                }
            }
            Object(obj_base)
        },
    };
}

// ============================================================================
// Direct single-pass SWAR + shape-sharing Arena DOM parser
// ============================================================================

@derive(Copy)
struct KeyPredMask {
    w0: u64,
    mask0: u64,
    w1: u64,
    mask1: u64,
}

extend KeyPredMask {
    @always_inline
    const fn empty() KeyPredMask {
        return KeyPredMask { w0: 0u64, mask0: 0u64, w1: 0u64, mask1: 0u64 };
    }
}

@derive(Copy)
struct KeyPredTable {
    len: usize,
    shape: *const ArenaObjectShape,
    flat_tags16: u64,
    is_flat: bool,
    masks: [KeyPredMask; 16],
    raw_lens: [u8; 16],
    flat_kinds: [u8; 16],
}

extend KeyPredTable {
    const fn new() KeyPredTable {
        return KeyPredTable {
            len: 0,
            shape: null,
            flat_tags16: 0u64,
            is_flat: false,
            masks: [KeyPredMask::empty(); 16],
            raw_lens: [0u8; 16],
            flat_kinds: [0u8; 16],
        };
    }
}

@derive(Copy)
struct ArenaScalarStep {
    tag: u8,
    next_b: u8,
    data: u64,
    pos: usize,
}

struct ArenaSlab<'a> {
    alloc: arena::ArenaAlloc<'a, Global>,
    acur: *mut u8,
    aend: *mut u8,
    slab_cap: usize,
}

// Maximum per-slab request that stays inside the runtime's 64 KiB warm medium-slab pool
// (`65520 + 15 = 65535 <= 65536 = MED_MAX_BLOCK`), eliminating `mmap`/`munmap` and page faults.
const ARENA_WARM_SLAB_MAX: usize = 65520usize;

extend<'a> ArenaSlab<'a> {
    fn init(mut a: arena::ArenaAlloc<'a, Global>, input_len: usize) ArenaSlab<'a> {
        let mut est = input_len.wrapping_mul(2usize).wrapping_add(input_len >> 3).wrapping_add(4096usize);
        if est < 4096usize {
            est = 4096usize;
        }
        if est > ARENA_WARM_SLAB_MAX {
            est = ARENA_WARM_SLAB_MAX;
        }
        est = arena_align_up(est, 16usize);
        let slab = (unsafe a.alloc(est, 16usize)) as *mut u8;
        let end = unsafe (slab + est);
        return ArenaSlab::<'a> { alloc: a, acur: slab, aend: end, slab_cap: est };
    }

    @always_inline
    const fn release_tail(self: &mut Self) {
        let cur = self.acur as usize;
        let end = self.aend as usize;
        if end > cur {
            unsafe self.alloc.reclaim_tail(self.acur, end - cur);
            self.aend = self.acur;
        }
    }

    @always_inline
    fn bump(self: &mut Self, bytes: usize) *mut u8 {
        let aligned = bytes.wrapping_add(7usize) & ~7usize;
        let cur = self.acur;
        let end = self.aend as usize;
        let avail = if end >= cur as usize {
            end - cur as usize
        } else {
            0usize
        };
        if likely(aligned <= avail) {
            self.acur = unsafe (cur + aligned);
            return cur;
        }
        return self.bump_slow(aligned);
    }

    @noinline
    fn refill(self: &mut Self, min_bytes: usize) {
        self.release_tail();
        let aligned = min_bytes.wrapping_add(7usize) & ~7usize;
        if aligned > isize::MAX as usize - 16usize {
            panic("ValueArena: allocation size overflow");
        }
        let mut next = self.slab_cap.wrapping_mul(2usize);
        if next > ARENA_WARM_SLAB_MAX {
            next = ARENA_WARM_SLAB_MAX;
        }
        if next < aligned {
            next = arena_align_up(aligned, 16usize);
        }
        if next > isize::MAX as usize {
            panic("ValueArena: allocation size overflow");
        }
        let slab = (unsafe self.alloc.alloc(next, 16usize)) as *mut u8;
        self.acur = slab;
        self.aend = unsafe (slab + next);
        self.slab_cap = next;
    }

    @noinline
    fn bump_slow(self: &mut Self, aligned: usize) *mut u8 {
        self.release_tail();
        if aligned > isize::MAX as usize - 16usize {
            panic("ValueArena: allocation size overflow");
        }
        let mut next = self.slab_cap.wrapping_mul(2usize);
        if next > ARENA_WARM_SLAB_MAX {
            next = ARENA_WARM_SLAB_MAX;
        }
        if next < aligned {
            next = arena_align_up(aligned, 16usize);
        }
        if next > isize::MAX as usize {
            panic("ValueArena: allocation size overflow");
        }
        let slab = (unsafe self.alloc.alloc(next, 16usize)) as *mut u8;
        self.acur = unsafe (slab + aligned);
        self.aend = unsafe (slab + next);
        self.slab_cap = next;
        return slab;
    }
}

struct DirectArenaParser<'a> {
    p: *const u8,
    n: usize,
    safe16_end: usize,
    pos: usize,
    slab: ArenaSlab<'a>,
    interner: *mut KeyInterner,
    entry_stack: Vector<ScratchArenaEntry>,
    val_data: Vector<u64>,
    val_tags: Vector<u8>,
    str_buf: Vector<u8>,
    preds: [KeyPredTable; 4],
    preds_alt: [KeyPredTable; 4],
    alt_is_prefix: [bool; 4],
}

@always_inline
const fn arena_byte_mask_u64(len: usize) u64 {
    if len >= 8 {
        return 0xFFFF_FFFF_FFFF_FFFFu64;
    }
    return (1u64 << (len << 3) as u64).wrapping_sub(1u64);
}

extend<'a> DirectArenaParser<'a> {
    fn init(st: &'a mut ValueArenaState, p: *const u8, n: usize) DirectArenaParser<'a> {
        let a = st.arena.allocator();
        let slab = ArenaSlab::<'a>::init(a, n);
        let mut init_val_cap = n >> 6;
        if init_val_cap < 64 {
            init_val_cap = 64;
        }
        if init_val_cap > 4096 {
            init_val_cap = 4096;
        }
        return DirectArenaParser::<'a> {
            p: p,
            n: n,
            safe16_end: if n >= 16 {
                n - 15
            } else {
                0
            },
            pos: 0,
            slab: slab,
            interner: &mut st.interner,
            entry_stack: Vector::<ScratchArenaEntry>::with_capacity(32),
            val_data: Vector::<u64>::with_capacity(init_val_cap),
            val_tags: Vector::<u8>::with_capacity(init_val_cap),
            str_buf: Vector::<u8>::new(),
            preds: [KeyPredTable::new(); 4],
            preds_alt: [KeyPredTable::new(); 4],
            alt_is_prefix: [false; 4],
        };
    }

    @always_inline
    fn push_val(self: &mut Self, tag: u8, data: u64) {
        self.val_data.push(data);
        self.val_tags.push(tag);
    }

    @always_inline
    unsafe const fn trunc_vals(self: &mut Self, base_v: usize) {
        self.val_data.set_len(base_v);
        self.val_tags.set_len(base_v);
    }

    @always_inline
    const fn release_slab_tail(self: &mut Self) {
        self.slab.release_tail();
    }

    @always_inline
    fn bump(self: &mut Self, bytes: usize) *mut u8 {
        return self.slab.bump(bytes);
    }

    @always_inline
    fn alloc_str_bytes(self: &mut Self, src: *const u8, len: usize) *const u8 {
        if len == 0 {
            return null;
        }
        let total = switch arena_str_alloc_bytes(len) {
            Some(t) => t,
            None => {
                panic("ArenaStr: string exceeds maximum length");
            },
        };
        let dst = self.bump(total);
        unsafe {
            ptr::write_unaligned::<u32>(dst, len as u32);
            if likely(len <= 16) {
                if len >= 8 {
                    let tail = len.wrapping_sub(8);
                    ptr::write_unaligned::<u64>(dst + 4, ptr::read_unaligned::<u64>(src));
                    ptr::write_unaligned::<u64>(dst + 4 + tail, ptr::read_unaligned::<u64>(src + tail));
                } else if len >= 4 {
                    let tail = len.wrapping_sub(4);
                    ptr::write_unaligned::<u32>(dst + 4, ptr::read_unaligned::<u32>(src));
                    ptr::write_unaligned::<u32>(dst + 4 + tail, ptr::read_unaligned::<u32>(src + tail));
                } else {
                    *(dst + 4) = *src;
                    if len >= 2 {
                        *(dst + 5) = *(src + 1);
                    }
                    if len == 3 {
                        *(dst + 6) = *(src + 2);
                    }
                }
            } else {
                ptr::copy_nonoverlapping(src, dst + 4, len);
            }
        }
        return dst;
    }

    fn intern_key_bytes(self: &mut Self, kp: *const u8, kn: usize) (*const u8, u64, u64, bool) {
        let ksig = arena_key_sig7(kp, kn);
        let h = arena_hash_bytes(kp, kn);
        let interner = unsafe &mut *self.interner;
        if unlikely(kn == 0) {
            let is_new = !interner.has_empty;
            if is_new {
                interner.has_empty = true;
                interner.count = interner.count.wrapping_add(1);
            }
            return null, 0u64, h, is_new;
        }
        let mut cap = interner.slots.len();
        if unlikely(cap == 0 || interner.count >= cap.wrapping_sub(cap >> 2)) {
            interner.ensure_cap_for_insert();
            cap = interner.slots.len();
        }
        let mask = cap - 1;
        let sl = interner.slots.as_mut_slice();
        let sp = sl.ptr;
        let mut idx = h as usize & mask;
        for _ in 0..cap {
            let slot = unsafe *(sp + idx);
            if slot.ptr == null {
                let p = self.alloc_str_bytes(kp, kn);
                unsafe *(sp + idx) = KeySlot { ptr: p, key_sig: ksig, hash: h };
                interner.count = interner.count.wrapping_add(1);
                return p, ksig, h, true;
            }
            if slot.key_sig == ksig && (kn <= 7 || slot.hash == h && arena_str_eq_raw(slot.ptr, kp, kn)) {
                return slot.ptr, ksig, h, false;
            }
            idx = idx.wrapping_add(1) & mask;
        }
        panic("KeyInterner: table full");
    }

    @always_inline
    const fn skip_ws(self: &mut Self) {
        let pos = self.pos;
        if likely(pos < self.n && unsafe *(self.p + pos) > 0x20u8) {
            return;
        }
        self.pos = s1::skip_ws_fast(self.p, pos, self.n);
    }

    @noinline
    fn parse_string_escaped(self: &mut Self, body: usize, first_hit: usize) Result<*const u8, tape::JsonError> {
        let p = self.p;
        let n = self.n;
        let b = unsafe *(p + first_hit);
        if b != b'\\' {
            return Err(tape::JsonError::new(tape::JsonErrorKind::UnescapedControlChar, first_hit));
        }
        // Fast direct-to-slab unescape when slab has room and input has >= 8 trailing bytes.
        let avail = if self.slab.aend as usize >= self.slab.acur as usize {
            (self.slab.aend as usize).wrapping_sub(self.slab.acur as usize)
        } else {
            0usize
        };
        let rem = n.wrapping_sub(body);
        if likely(avail >= 160 && rem >= 16) {
            let max_chunk = if avail.wrapping_sub(24) < rem.wrapping_sub(8) {
                avail.wrapping_sub(24)
            } else {
                rem.wrapping_sub(8)
            };
            let safe_end = body.wrapping_add(max_chunk);
            if likely(first_hit < safe_end) {
                let dst = self.slab.acur;
                if let Some((close_pos, slen)) = unsafe s1::unescape_into_raw_at(p, body, first_hit, safe_end, dst + 4) {
                    self.pos = close_pos.wrapping_add(1);
                    if slen == 0 {
                        return Ok(null);
                    }
                    unsafe ptr::write_unaligned::<u32>(dst, slen as u32);
                    let aligned = slen.wrapping_add(4).wrapping_add(7) & ~7usize;
                    self.slab.acur = unsafe (dst + aligned);
                    return Ok(dst);
                }
            }
        }
        self.str_buf.clear();
        let prefix_len = first_hit.wrapping_sub(body);
        if prefix_len > 0 {
            self.str_buf.reserve(prefix_len + 32);
            let dst = self.str_buf.as_mut_ptr();
            unsafe ptr::copy_nonoverlapping(p + body, dst, prefix_len);
            unsafe self.str_buf.set_len(prefix_len);
        }
        let end_pos = switch s1::unescape_into_vec(p, first_hit, n, &mut self.str_buf) {
            Some(ep) => ep,
            None => {
                return Err(tape::JsonError::new(tape::JsonErrorKind::InvalidEscape, first_hit));
            },
        };
        self.pos = end_pos.wrapping_add(1);
        return Ok(self.alloc_str_bytes(self.str_buf.as_ptr(), self.str_buf.len()));
    }

    // Fast string value parse directly into arena memory; scans up to 23 bytes inline via SWAR
    // with direct register-to-slab stores (zero `memcpy`), delegating longer strings to `find_string_special`.
    @always_inline
    fn parse_string_direct(self: &mut Self) Result<*const u8, tape::JsonError> {
        let p = self.p;
        let n = self.n;
        let body = self.pos.wrapping_add(1);
        if likely(body < self.safe16_end) {
            let w = unsafe ptr::read_unaligned::<u64>(p + body);
            let m_all = s1::find_string_special_u64(w);
            if likely(m_all != 0u64) {
                let off = m_all.trailing_zeros() >> 3;
                let hit = body.wrapping_add(off);
                if likely(unsafe *(p + hit) == b'"') {
                    self.pos = hit.wrapping_add(1);
                    if off == 0 {
                        return Ok(null);
                    }
                    if off <= 4 {
                        let dst = self.bump(8usize);
                        unsafe {
                            ptr::write_unaligned::<u32>(dst, off as u32);
                            ptr::write_unaligned::<u32>(dst + 4, w as u32);
                        }
                        return Ok(dst);
                    }
                    let dst = self.bump(16usize);
                    unsafe {
                        ptr::write_unaligned::<u32>(dst, off as u32);
                        ptr::write_unaligned::<u64>(dst + 4, w);
                    }
                    return Ok(dst);
                }
                return self.parse_string_escaped(body, hit);
            }
            let w2 = unsafe ptr::read_unaligned::<u64>(p + body.wrapping_add(8));
            let m2 = s1::find_string_special_u64(w2);
            if likely(m2 != 0u64) {
                let off = 8usize.wrapping_add(m2.trailing_zeros() >> 3);
                let hit = body.wrapping_add(off);
                if likely(unsafe *(p + hit) == b'"') {
                    self.pos = hit.wrapping_add(1);
                    if off <= 12 {
                        let dst = self.bump(16usize);
                        unsafe {
                            ptr::write_unaligned::<u32>(dst, off as u32);
                            ptr::write_unaligned::<u64>(dst + 4, w);
                            ptr::write_unaligned::<u32>(dst + 12, w2 as u32);
                        }
                        return Ok(dst);
                    }
                    let dst = self.bump(24usize);
                    unsafe {
                        ptr::write_unaligned::<u32>(dst, off as u32);
                        ptr::write_unaligned::<u64>(dst + 4, w);
                        ptr::write_unaligned::<u64>(dst + 12, w2);
                    }
                    return Ok(dst);
                }
                return self.parse_string_escaped(body, hit);
            }
            if likely(body.wrapping_add(24) <= n) {
                let w3 = unsafe ptr::read_unaligned::<u64>(p + body.wrapping_add(16));
                let m3 = s1::find_string_special_u64(w3);
                if likely(m3 != 0u64) {
                    let off = 16usize.wrapping_add(m3.trailing_zeros() >> 3);
                    let hit = body.wrapping_add(off);
                    if likely(unsafe *(p + hit) == b'"') {
                        self.pos = hit.wrapping_add(1);
                        if off <= 20 {
                            let dst = self.bump(24usize);
                            unsafe {
                                ptr::write_unaligned::<u32>(dst, off as u32);
                                ptr::write_unaligned::<u64>(dst + 4, w);
                                ptr::write_unaligned::<u64>(dst + 12, w2);
                                ptr::write_unaligned::<u32>(dst + 20, w3 as u32);
                            }
                            return Ok(dst);
                        }
                        let dst = self.bump(32usize);
                        unsafe {
                            ptr::write_unaligned::<u32>(dst, off as u32);
                            ptr::write_unaligned::<u64>(dst + 4, w);
                            ptr::write_unaligned::<u64>(dst + 12, w2);
                            ptr::write_unaligned::<u64>(dst + 20, w3);
                        }
                        return Ok(dst);
                    }
                    return self.parse_string_escaped(body, hit);
                }
            }
            let scan_from = if body.wrapping_add(24) <= n {
                body.wrapping_add(24)
            } else {
                body.wrapping_add(16)
            };
            let hit = s1::find_string_special(p, scan_from, n);
            if unlikely(hit >= n) {
                return Err(tape::JsonError::new(tape::JsonErrorKind::UnclosedString, body));
            }
            if likely(unsafe *(p + hit) == b'"') {
                self.pos = hit.wrapping_add(1);
                return Ok(self.alloc_str_bytes(unsafe (p + body), hit.wrapping_sub(body)));
            }
            return self.parse_string_escaped(body, hit);
        }
        let hit = s1::find_string_special(p, body, n);
        if unlikely(hit >= n) {
            return Err(tape::JsonError::new(tape::JsonErrorKind::UnclosedString, body));
        }
        if likely(unsafe *(p + hit) == b'"') {
            self.pos = hit.wrapping_add(1);
            return Ok(self.alloc_str_bytes(unsafe (p + body), hit.wrapping_sub(body)));
        }
        return self.parse_string_escaped(body, hit);
    }

    @noinline
    fn parse_number_slow(self: &Self, start: usize) Result<ArenaScalarStep, tape::JsonError> {
        let p = self.p;
        let n = self.n;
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
        let nb = if end < n {
            unsafe *(p + end)
        } else {
            0u8
        };
        if len > 0 && len <= 21 {
            let neg = unsafe *base == b'-';
            let dstart = if neg {
                1usize
            } else {
                0usize
            };
            let dlen = len.wrapping_sub(dstart);
            if dlen >= 1 && dlen <= 20 {
                let first_d = unsafe *(base + dstart);
                if !(dlen > 1 && first_d == b'0') {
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
                        if neg {
                            if acc == 0u64 {
                                return Ok(
                                    ArenaScalarStep {
                                        tag: VAL_TAG_FLOAT,
                                        next_b: nb,
                                        data: 0x8000_0000_0000_0000u64,
                                        pos: end,
                                    },
                                );
                            }
                            if acc <= 0x8000_0000_0000_0000u64 {
                                return Ok(
                                    ArenaScalarStep {
                                        tag: VAL_TAG_INT,
                                        next_b: nb,
                                        data: 0u64.wrapping_sub(acc),
                                        pos: end,
                                    },
                                );
                            }
                        } else {
                            let tag = if acc <= 0x7FFF_FFFF_FFFF_FFFFu64 {
                                VAL_TAG_INT
                            } else {
                                VAL_TAG_UINT
                            };
                            return Ok(ArenaScalarStep { tag: tag, next_b: nb, data: acc, pos: end });
                        }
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
                Ok(ArenaScalarStep { tag: VAL_TAG_FLOAT, next_b: nb, data: fv.to_bits(), pos: end })
            },
            None => Err(tape::JsonError::new(tape::JsonErrorKind::InvalidNumber, start)),
        };
    }

    // Single-load branchless-SWAR scalar parser: handles 1..7-digit ints, 1..7-byte decimals,
    // 8..15-digit ints, `true`, `false`, and `null` directly from `src`.
    @always_inline
    fn parse_scalar_fast(self: &Self, start: usize, b0: u8) Result<ArenaScalarStep, tape::JsonError> {
        let p = self.p;
        let is_neg = b0 == b'-';
        if likely(b0.wrapping_sub(b'0') <= 9u8 || is_neg) {
            if likely(start < self.safe16_end) {
                let neg = is_neg as usize;
                let base_d = unsafe (p + start + neg);
                let w = unsafe ptr::read_unaligned::<u64>(base_d);
                let d = w ^ 0x3030_3030_3030_3030u64;
                let bad = jnum::swar_digit_mask(d);
                let tz = bad.trailing_zeros();
                let nd = tz >> 3;
                if likely(nd >= 1 && nd < 8) {
                    let nb = (w >> (nd << 3) as u64 & 0xFFu64) as u8;
                    let b_first = (w & 0xFFu64) as u8;
                    if nb != b'.' {
                        if likely((nb | 0x20u8) != b'e' && (b_first != b'0' || nd == 1)) {
                            let val = jnum::parse_eight_digits_from_d(d << (8usize.wrapping_sub(nd) << 3) as u64);
                            if unlikely(is_neg && val == 0u64) {
                                return Ok(
                                    ArenaScalarStep {
                                        tag: VAL_TAG_FLOAT,
                                        next_b: nb,
                                        data: 0x8000_0000_0000_0000u64,
                                        pos: start.wrapping_add(1).wrapping_add(nd),
                                    },
                                );
                            }
                            let sign_mask = 0u64.wrapping_sub(neg as u64);
                            let signed_val = (val ^ sign_mask).wrapping_sub(sign_mask);
                            return Ok(
                                ArenaScalarStep {
                                    tag: VAL_TAG_INT,
                                    next_b: nb,
                                    data: signed_val,
                                    pos: start.wrapping_add(neg).wrapping_add(nd),
                                },
                            );
                        }
                        return self.parse_number_slow(start);
                    }
                    if likely(
                        (b_first != b'0' || nd == 1) && start.wrapping_add(neg).wrapping_add(nd).wrapping_add(9) <= self.n,
                    ) {
                        let wf = unsafe ptr::read_unaligned::<u64>(base_d + nd.wrapping_add(1));
                        let df = wf ^ 0x3030_3030_3030_3030u64;
                        let badf = jnum::swar_digit_mask(df);
                        let nf = badf.trailing_zeros() >> 3;
                        if likely(nf >= 1 && nf < 8) {
                            let nb2 = (wf >> (nf << 3) as u64 & 0xFFu64) as u8;
                            if likely((nb2 | 0x20u8) != b'e' && nb2 != b'.') {
                                let hi = jnum::parse_eight_digits_from_d(d << (8usize.wrapping_sub(nd) << 3) as u64);
                                let lo = jnum::parse_eight_digits_from_d(df << (8usize.wrapping_sub(nf) << 3) as u64);
                                let mant = hi.wrapping_mul(jnum::swar_pow10(nf)).wrapping_add(lo);
                                let p10: *const f64 = &jnum::EXACT_POW10_F64[0];
                                let mag = mant as f64 / unsafe *(p10 + nf);
                                let bits = mag.to_bits() | neg as u64 << 63u64;
                                return Ok(
                                    ArenaScalarStep {
                                        tag: VAL_TAG_FLOAT,
                                        next_b: nb2,
                                        data: bits,
                                        pos: start.wrapping_add(neg).wrapping_add(nd).wrapping_add(1).wrapping_add(nf),
                                    },
                                );
                            }
                        }
                    }
                    return self.parse_number_slow(start);
                }
                if likely(nd == 8 && (w & 0xFFu64) != b'0' as u64 && start.wrapping_add(neg).wrapping_add(16) <= self.n) {
                    let w2 = unsafe ptr::read_unaligned::<u64>(base_d + 8);
                    let d2 = w2 ^ 0x3030_3030_3030_3030u64;
                    let bad2 = jnum::swar_digit_mask(d2);
                    let nd2 = bad2.trailing_zeros() >> 3;
                    if likely(nd2 < 8) {
                        let nb = (w2 >> (nd2 << 3) as u64 & 0xFFu64) as u8;
                        if likely(nb != b'.' && (nb | 0x20u8) != b'e') {
                            let hi = jnum::parse_eight_digits_from_d(d);
                            let lo = if nd2 == 0 {
                                0u64
                            } else {
                                jnum::parse_eight_digits_from_d(d2 << (8usize.wrapping_sub(nd2) << 3) as u64)
                            };
                            let val = hi.wrapping_mul(jnum::swar_pow10(nd2)).wrapping_add(lo);
                            let sign_mask = 0u64.wrapping_sub(neg as u64);
                            let data = (val ^ sign_mask).wrapping_sub(sign_mask);
                            return Ok(
                                ArenaScalarStep {
                                    tag: VAL_TAG_INT,
                                    next_b: nb,
                                    data: data,
                                    pos: start.wrapping_add(neg).wrapping_add(8).wrapping_add(nd2),
                                },
                            );
                        }
                    }
                }
            }
            return self.parse_number_slow(start);
        }
        let n = self.n;
        if b0 == b't' || b0 == b'f' {
            if likely(start < self.safe16_end) {
                let w = unsafe ptr::read_unaligned::<u64>(p + start);
                let is_true = w as u32 == 0x6575_7274u32;
                let is_false = (w & 0x0000_00FF_FFFF_FFFFu64) == 0x0000_0065_736C_6166u64;
                if likely(is_true || is_false) {
                    let adv = 4usize.wrapping_add(is_false as usize);
                    let nb = (w >> (adv << 3) as u64 & 0xFFu64) as u8;
                    return Ok(
                        ArenaScalarStep {
                            tag: VAL_TAG_BOOL,
                            next_b: nb,
                            data: is_true as u64,
                            pos: start.wrapping_add(adv),
                        },
                    );
                }
                return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedToken, start));
            }
            if b0 == b't' && start + 4 <= n && unsafe ptr::read_unaligned::<u32>(p + start) == 0x6575_7274u32 {
                let np = start + 4;
                let nb = if np < n {
                    unsafe *(p + np)
                } else {
                    0u8
                };
                return Ok(ArenaScalarStep { tag: VAL_TAG_BOOL, next_b: nb, data: 1u64, pos: np });
            }
            if b0 == b'f' && start + 5 <= n && unsafe ptr::read_unaligned::<u32>(p + start) == 0x736C_6166u32 && unsafe *(p + start + 4) == b'e' {
                let np = start + 5;
                let nb = if np < n {
                    unsafe *(p + np)
                } else {
                    0u8
                };
                return Ok(ArenaScalarStep { tag: VAL_TAG_BOOL, next_b: nb, data: 0u64, pos: np });
            }
            return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedToken, start));
        }
        if b0 == b'n' {
            if likely(start + 4 <= n && unsafe ptr::read_unaligned::<u32>(p + start) == 0x6C6C_756Eu32) {
                let np = start + 4;
                let nb = if np < n {
                    unsafe *(p + np)
                } else {
                    0u8
                };
                return Ok(ArenaScalarStep { tag: VAL_TAG_NULL, next_b: nb, data: 0u64, pos: np });
            }
            return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedToken, start));
        }
        return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedToken, start));
    }

    // Parse an object key on the general path (escaped or unpredicted), returning
    // `(kptr, ksig, khash, can_pred, raw_len, clean, is_new)`. Uses inline 1..2-word SWAR for keys <= 15 B.
    fn parse_key_slow(self: &mut Self) Result<(*const u8, u64, u64, bool, usize, bool, bool), tape::JsonError> {
        let p = self.p;
        let n = self.n;
        let key_start = self.pos;
        if unlikely(key_start >= n || unsafe *(p + key_start) != b'"') {
            return Err(tape::JsonError::new(tape::JsonErrorKind::InvalidSyntax, key_start));
        }
        let body = key_start.wrapping_add(1);
        let mut hit: usize = n;
        if likely(body < self.safe16_end) {
            let w0 = unsafe ptr::read_unaligned::<u64>(p + body);
            let m0 = s1::find_string_special_u64(w0);
            if m0 != 0u64 {
                hit = body.wrapping_add(m0.trailing_zeros() >> 3);
            } else {
                let w1 = unsafe ptr::read_unaligned::<u64>(p + body.wrapping_add(8));
                let m1 = s1::find_string_special_u64(w1);
                if m1 != 0u64 {
                    hit = body.wrapping_add(8).wrapping_add(m1.trailing_zeros() >> 3);
                } else {
                    hit = s1::find_string_special(p, body.wrapping_add(16), n);
                }
            }
        } else {
            hit = s1::find_string_special(p, body, n);
        }
        if unlikely(hit >= n) {
            return Err(tape::JsonError::new(tape::JsonErrorKind::UnclosedString, body));
        }
        let mut kptr: *const u8 = null;
        let mut ksig: u64 = 0u64;
        let mut khash: u64 = 0u64;
        let mut is_new = false;
        let mut had_escape = false;
        if likely(unsafe *(p + hit) == b'"') {
            let (kp, ks, kh, kn_new) = self.intern_key_bytes(unsafe (p + body), hit.wrapping_sub(body));
            kptr = kp;
            ksig = ks;
            khash = kh;
            is_new = kn_new;
            self.pos = hit.wrapping_add(1);
        } else {
            had_escape = true;
            if unsafe *(p + hit) != b'\\' {
                return Err(tape::JsonError::new(tape::JsonErrorKind::UnescapedControlChar, hit));
            }
            self.str_buf.clear();
            let prefix_len = hit.wrapping_sub(body);
            if prefix_len > 0 {
                self.str_buf.reserve(prefix_len + 32);
                unsafe {
                    ptr::copy_nonoverlapping(p + body, self.str_buf.as_mut_ptr(), prefix_len);
                    self.str_buf.set_len(prefix_len);
                }
            }
            let end_pos = switch s1::unescape_into_vec(p, hit, n, &mut self.str_buf) {
                Some(ep) => ep,
                None => {
                    return Err(tape::JsonError::new(tape::JsonErrorKind::InvalidEscape, hit));
                },
            };
            self.pos = end_pos.wrapping_add(1);
            let (kp, ks, kh, kn_new) = self.intern_key_bytes(self.str_buf.as_ptr(), self.str_buf.len());
            kptr = kp;
            ksig = ks;
            khash = kh;
            is_new = kn_new;
        }
        let mut colon_direct = false;
        if likely(self.pos < n && unsafe *(p + self.pos) == b':') {
            colon_direct = true;
            self.pos = self.pos.wrapping_add(1);
            if self.pos < n && unsafe *(p + self.pos) == b' ' {
                self.pos = self.pos.wrapping_add(1);
            }
        } else {
            self.skip_ws();
            if unlikely(self.pos >= n || unsafe *(p + self.pos) != b':') {
                return Err(tape::JsonError::new(tape::JsonErrorKind::InvalidSyntax, self.pos));
            }
            self.pos = self.pos.wrapping_add(1);
        }
        let raw_len = self.pos.wrapping_sub(key_start);
        let can_pred = !had_escape && colon_direct && raw_len >= 3 && raw_len <= 16 && key_start < self.safe16_end;
        return Ok((kptr, ksig, khash, can_pred, raw_len, !had_escape, is_new));
    }

    @noinline
    fn finalize_object_from_stack(
        self: &mut Self,
        base_e: usize,
        raw_count: usize,
        known_clean: bool,
        all_keys_fresh: bool,
    ) (*const u8, *const ArenaObjectShape) {
        let lay = switch arena_shape_layout(raw_count) {
            Some(l) => l,
            None => {
                panic("ArenaObject: capacity overflow");
            },
        };
        let vals_bytes = switch arena_obj_vals_bytes(raw_count) {
            Some(vb) => vb,
            None => {
                panic("ArenaObject: capacity overflow");
            },
        };
        let shape_base = self.bump(lay.total);
        let sigs = (unsafe (shape_base + lay.sigs_off)) as *mut u64;
        let keys = (unsafe (shape_base + lay.keys_off)) as *mut *const u8;
        let obj_total = sizeof(ArenaObjectHeader).wrapping_add(vals_bytes);
        let obj_base = self.bump(obj_total);
        let vals = (unsafe (obj_base + sizeof(ArenaObjectHeader))) as *mut u64;
        let hdr = unsafe &mut *(obj_base as *mut ArenaObjectHeader);
        hdr.shape = shape_base as *const ArenaObjectShape;
        hdr.vals = vals;
        hdr.tags16 = 0u64;
        hdr.cap = raw_count as u32;
        hdr._pad = 0u32;

        let src = self.entry_stack.as_slice().ptr;
        if unlikely(lay.use_hash) {
            let buckets = (unsafe (shape_base + lay.buckets_off)) as *mut u32;
            unsafe memset(buckets, 0, lay.hash_cap * sizeof(u32));
            let mut actual_len: usize = 0;
            if likely(all_keys_fresh && raw_count < lay.hash_cap && raw_count < 0xFFFF_FFFFusize) {
                let tags = unsafe (vals as *mut u8 + (raw_count << 3));
                let mut tags16: u64 = 0u64;
                let hmask = lay.hmask;
                for i in 0..raw_count {
                    let e = unsafe *(src + base_e + i);
                    unsafe {
                        *(sigs + i) = e.key_sig;
                        *(keys + i) = e.key;
                        *(vals + i) = e.val_data;
                        *(tags + i) = e.val_tag;
                    }
                    if i < 16 {
                        tags16 |= (e.val_tag as u64 & 0xFu64) << (i << 2) as u64;
                    }
                    let mut idx = e.key_hash as usize & hmask;
                    while unsafe *(buckets + idx) != 0u32 {
                        idx = idx.wrapping_add(1) & hmask;
                    }
                    unsafe *(buckets + idx) = i.wrapping_add(1) as u32;
                }
                hdr.tags16 = tags16;
                actual_len = raw_count;
            } else {
                for i in 0..raw_count {
                    let e = unsafe *(src + base_e + i);
                    if actual_len < lay.hash_cap && actual_len < 0xFFFF_FFFFusize {
                        unsafe arena_shape_hash_dedup(
                            buckets,
                            sigs,
                            keys,
                            vals,
                            hdr,
                            lay.hash_cap,
                            lay.hmask,
                            e.key,
                            e.key_sig,
                            e.key_hash,
                            e.val_tag,
                            e.val_data,
                            &mut actual_len,
                        );
                    }
                }
            }
            let sh = unsafe &mut *(shape_base as *mut ArenaObjectShape);
            sh.len = actual_len as u32;
            sh.hash_mask = lay.hmask as u32;
            sh.sigs = sigs;
            sh.keys = keys;
            sh.buckets = buckets;
            sh.all_keys_clean = if known_clean {
                true
            } else {
                shape_all_keys_clean(keys, actual_len)
            };
            for z in 0..64 {
                sh.lut[z] = 0u8;
            }
            return obj_base, shape_base as *const ArenaObjectShape;
        }

        let mut tags16: u64 = 0u64;
        for i in 0..raw_count {
            let e = unsafe *(src + base_e + i);
            unsafe {
                *(sigs + i) = e.key_sig;
                *(keys + i) = e.key;
                *(vals + i) = e.val_data;
            }
            tags16 |= (e.val_tag as u64 & 0xFu64) << (i << 2) as u64;
        }
        hdr.tags16 = tags16;
        let sh = unsafe &mut *(shape_base as *mut ArenaObjectShape);
        sh.len = raw_count as u32;
        sh.hash_mask = 0u32;
        sh.sigs = sigs;
        sh.keys = keys;
        sh.buckets = null;
        sh.all_keys_clean = if known_clean {
            true
        } else {
            shape_all_keys_clean(keys, raw_count)
        };
        if raw_count <= 16 {
            shape_populate_lut(&mut sh.lut[0], sigs, raw_count);
        }
        return obj_base, shape_base as *const ArenaObjectShape;
    }

    @noinline
    fn parse_object_slow_continue(
        self: &mut Self,
        depth: usize,
        pred_slot: usize,
        base_e: usize,
        init_count: usize,
        allow_train: bool,
        extend_pred_prefix: bool,
        init_hash_dedup: bool,
    ) Result<*const u8, tape::JsonError> {
        let p = self.p;
        let n = self.n;
        let mut count = init_count;
        let mut can_train_all = allow_train && init_count == 0 || extend_pred_prefix && init_count > 0 && init_count < 16;
        let mut all_flat = !extend_pred_prefix;
        let mut all_keys_clean = init_count == 0 || extend_pred_prefix;
        let mut all_keys_fresh = init_count == 0;
        let mut needs_hash_dedup = init_hash_dedup;
        let mut train_masks = [KeyPredMask::empty(); 16];
        let mut train_lens = [0u8; 16];
        let mut train_kinds = [0u8; 16];
        let mut train_tags16: u64 = 0u64;
        if extend_pred_prefix && init_count > 0 && init_count < 16 {
            let prev = self.preds[pred_slot];
            for j in 0..init_count {
                train_masks[j] = prev.masks[j];
                train_lens[j] = prev.raw_lens[j];
                train_kinds[j] = prev.flat_kinds[j];
            }
        }

        loop {
            let key_start = self.pos;
            let (kptr, ksig, khash, cp, rlen, kclean, knew) = switch self.parse_key_slow() {
                Ok(v) => v,
                Err(e) => {
                    unsafe self.entry_stack.set_len(base_e);
                    return Err(e);
                },
            };
            if unlikely(!kclean) {
                all_keys_clean = false;
            }
            if !knew {
                all_keys_fresh = false;
            }

            if unlikely(self.pos >= n) {
                unsafe self.entry_stack.set_len(base_e);
                return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedEof, self.pos));
            }
            let mut vb = unsafe *(p + self.pos);
            if unlikely(vb <= 0x20u8) {
                self.pos = s1::skip_ws_fast(p, self.pos, n);
                if unlikely(self.pos >= n) {
                    unsafe self.entry_stack.set_len(base_e);
                    return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedEof, self.pos));
                }
                vb = unsafe *(p + self.pos);
            }

            let mut vtag: u8 = VAL_TAG_NULL;
            let mut vdata: u64 = 0u64;
            let mut next_b: u8 = 0u8;
            let mut have_next_b = false;

            if likely(vb.wrapping_sub(b'0') <= 9u8 || vb == b'-' || vb == b't' || vb == b'f' || vb == b'n') {
                let st = switch self.parse_scalar_fast(self.pos, vb) {
                    Ok(s) => s,
                    Err(e) => {
                        unsafe self.entry_stack.set_len(base_e);
                        return Err(e);
                    },
                };
                vtag = st.tag;
                vdata = st.data;
                self.pos = st.pos;
                next_b = st.next_b;
                have_next_b = true;
            } else if vb == b'"' {
                all_flat = false;
                let sp = switch self.parse_string_direct() {
                    Ok(s) => s,
                    Err(e) => {
                        unsafe self.entry_stack.set_len(base_e);
                        return Err(e);
                    },
                };
                vtag = VAL_TAG_STR;
                vdata = (sp as usize) as u64;
            } else if vb == b'{' {
                all_flat = false;
                let op = switch self.parse_object(depth + 1) {
                    Ok(o) => o,
                    Err(e) => {
                        unsafe self.entry_stack.set_len(base_e);
                        return Err(e);
                    },
                };
                vtag = VAL_TAG_OBJECT;
                vdata = (op as usize) as u64;
            } else if vb == b'[' {
                all_flat = false;
                let ap = switch self.parse_array(depth + 1) {
                    Ok(a) => a,
                    Err(e) => {
                        unsafe self.entry_stack.set_len(base_e);
                        return Err(e);
                    },
                };
                vtag = VAL_TAG_ARRAY;
                vdata = (ap as usize) as u64;
            } else {
                unsafe self.entry_stack.set_len(base_e);
                return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedToken, self.pos));
            }

            let entry = ScratchArenaEntry {
                key: kptr,
                key_sig: ksig,
                key_hash: khash,
                val_data: vdata,
                val_tag: vtag,
                _pad: [0u8; 7],
            };
            let mut replaced = false;
            if !needs_hash_dedup && count <= ARENA_OBJ_HASH_THRESHOLD {
                let eptr = self.entry_stack.as_mut_ptr();
                for j in 0..count {
                    if (unsafe *(eptr + base_e + j)).key == kptr {
                        unsafe *(eptr + base_e + j) = entry;
                        replaced = true;
                        break;
                    }
                }
            }
            if !replaced {
                if can_train_all && cp && count < 16 {
                    let w0 = unsafe ptr::read_unaligned::<u64>(p + key_start);
                    let m0 = arena_byte_mask_u64(rlen);
                    let mut w1: u64 = 0u64;
                    let mut m1: u64 = 0u64;
                    if rlen > 8 {
                        m1 = arena_byte_mask_u64(rlen - 8);
                        w1 = unsafe ptr::read_unaligned::<u64>(p + key_start + 8) & m1;
                    }
                    train_masks[count] = KeyPredMask { w0: w0 & m0, mask0: m0, w1: w1, mask1: m1 };
                    train_lens[count] = rlen as u8;
                    train_kinds[count] = vtag;
                    train_tags16 |= (vtag as u64 & 0xFu64) << (count << 2) as u64;
                    if vtag == VAL_TAG_UINT {
                        all_flat = false;
                    }
                } else {
                    can_train_all = false;
                }
                self.entry_stack.push(entry);
                count = count.wrapping_add(1);
                if count > ARENA_OBJ_HASH_THRESHOLD {
                    needs_hash_dedup = true;
                    can_train_all = false;
                }
            } else {
                can_train_all = false;
            }

            if !have_next_b {
                if unlikely(self.pos >= n) {
                    unsafe self.entry_stack.set_len(base_e);
                    return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedEof, self.pos));
                }
                next_b = unsafe *(p + self.pos);
            }
            if likely(next_b == b',') {
                self.pos = self.pos.wrapping_add(1);
                if unlikely(self.pos < n && unsafe *(p + self.pos) <= 0x20u8) {
                    self.pos = s1::skip_ws_fast(p, self.pos, n);
                }
                continue;
            }
            if likely(next_b == b'}') {
                self.pos = self.pos.wrapping_add(1);
                break;
            }
            if unlikely(next_b <= 0x20u8) {
                self.pos = s1::skip_ws_fast(p, self.pos, n);
                if unlikely(self.pos >= n) {
                    unsafe self.entry_stack.set_len(base_e);
                    return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedEof, self.pos));
                }
                let d = unsafe *(p + self.pos);
                if d == b',' {
                    self.pos = self.pos.wrapping_add(1);
                    self.skip_ws();
                    continue;
                }
                if d == b'}' {
                    self.pos = self.pos.wrapping_add(1);
                    break;
                }
            }
            unsafe self.entry_stack.set_len(base_e);
            return Err(tape::JsonError::new(tape::JsonErrorKind::InvalidSyntax, self.pos));
        }

        let (obj_base, shape_ptr) = self.finalize_object_from_stack(base_e, count, all_keys_clean, all_keys_fresh);
        unsafe self.entry_stack.set_len(base_e);
        if can_train_all && count >= 1 && count <= 16 {
            if extend_pred_prefix && self.preds[pred_slot].shape != null {
                self.preds_alt[pred_slot] = self.preds[pred_slot];
                self.alt_is_prefix[pred_slot] = true;
            } else {
                self.alt_is_prefix[pred_slot] = false;
            }
            let pt = &mut self.preds[pred_slot];
            pt.len = count;
            pt.shape = shape_ptr;
            pt.flat_tags16 = train_tags16;
            pt.is_flat = all_flat;
            pt.masks = train_masks;
            pt.raw_lens = train_lens;
            pt.flat_kinds = train_kinds;
        }
        return Ok(obj_base);
    }

    @noinline
    @cold
    fn parse_object_bailout_before(
        self: &mut Self,
        depth: usize,
        pred_slot: usize,
        pred_shape: *const ArenaObjectShape,
        vals: *const u64,
        tags16: u64,
        parsed_count: usize,
        spec_base: *mut u8,
        spec_bytes: usize,
        resume_pos: usize,
    ) Result<*const u8, tape::JsonError> {
        let base_e = self.entry_stack.len();
        let sh = unsafe &*pred_shape;
        for j in 0..parsed_count {
            let tag = (tags16 >> (j << 2) as u64 & 0xFu64) as u8;
            let kptr = unsafe *(sh.keys + j);
            let kstr = read_arena_str_raw(kptr);
            self.entry_stack.push(
                ScratchArenaEntry {
                    key: kptr,
                    key_sig: unsafe *(sh.sigs + j),
                    key_hash: arena_hash_bytes(kstr.ptr(), kstr.len()),
                    val_data: unsafe *(vals + j),
                    val_tag: tag,
                    _pad: [0u8; 7],
                },
            );
        }
        if self.slab.acur == unsafe (spec_base + spec_bytes) {
            self.slab.acur = spec_base;
        }
        self.pos = resume_pos;
        if self.pos < self.n && unsafe *(self.p + self.pos) <= 0x20u8 {
            self.pos = s1::skip_ws_fast(self.p, self.pos, self.n);
        }
        return self.parse_object_slow_continue(depth, pred_slot, base_e, parsed_count, parsed_count == 0, false, false);
    }

    @noinline
    @cold
    fn parse_object_bailout_after(
        self: &mut Self,
        depth: usize,
        pred_slot: usize,
        pred_shape: *const ArenaObjectShape,
        vals: *const u64,
        tags16: u64,
        parsed_count: usize,
        spec_base: *mut u8,
        spec_bytes: usize,
        delim_pos: usize,
    ) Result<*const u8, tape::JsonError> {
        let base_e = self.entry_stack.len();
        let sh = unsafe &*pred_shape;
        for j in 0..parsed_count {
            let tag = (tags16 >> (j << 2) as u64 & 0xFu64) as u8;
            let kptr = unsafe *(sh.keys + j);
            let kstr = read_arena_str_raw(kptr);
            self.entry_stack.push(
                ScratchArenaEntry {
                    key: kptr,
                    key_sig: unsafe *(sh.sigs + j),
                    key_hash: arena_hash_bytes(kstr.ptr(), kstr.len()),
                    val_data: unsafe *(vals + j),
                    val_tag: tag,
                    _pad: [0u8; 7],
                },
            );
        }
        if self.slab.acur == unsafe (spec_base + spec_bytes) {
            self.slab.acur = spec_base;
        }
        self.pos = delim_pos;
        if self.pos < self.n && unsafe *(self.p + self.pos) <= 0x20u8 {
            self.pos = s1::skip_ws_fast(self.p, self.pos, self.n);
        }
        if unlikely(self.pos >= self.n) {
            unsafe self.entry_stack.set_len(base_e);
            return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedEof, self.pos));
        }
        let d = unsafe *(self.p + self.pos);
        if d == b'}' {
            self.pos = self.pos.wrapping_add(1);
            let (obj_base, short_shape) = self.finalize_object_from_stack(
                base_e,
                parsed_count,
                sh.all_keys_clean,
                false,
            );
            unsafe self.entry_stack.set_len(base_e);
            if parsed_count >= 1 && parsed_count < self.preds[pred_slot].len {
                let alt = &mut self.preds_alt[pred_slot];
                alt.len = parsed_count;
                alt.shape = short_shape;
                alt.is_flat = false;
                self.alt_is_prefix[pred_slot] = true;
            }
            return Ok(obj_base);
        }
        if d == b',' {
            self.pos = self.pos.wrapping_add(1);
            self.skip_ws();
            let can_ext = parsed_count == self.preds[pred_slot].len && parsed_count < 16;
            return self.parse_object_slow_continue(
                depth,
                pred_slot,
                base_e,
                parsed_count,
                false,
                can_ext,
                parsed_count > ARENA_OBJ_HASH_THRESHOLD,
            );
        }
        unsafe self.entry_stack.set_len(base_e);
        return Err(tape::JsonError::new(tape::JsonErrorKind::InvalidSyntax, self.pos));
    }

    fn parse_object(self: &mut Self, depth: usize) Result<*const u8, tape::JsonError> {
        if unlikely(depth > ARENA_MAX_DEPTH) {
            return Err(tape::JsonError::new(tape::JsonErrorKind::DepthLimit, self.pos));
        }
        let p = self.p;
        let n = self.n;
        let safe16_end = self.safe16_end;
        let mut pos = self.pos.wrapping_add(1);
        if unlikely(pos >= n) {
            self.pos = pos;
            return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedEof, pos));
        }
        let first_b = unsafe *(p + pos);
        if unlikely(first_b <= 0x20u8) {
            pos = s1::skip_ws_fast(p, pos, n);
            if unlikely(pos >= n) {
                self.pos = pos;
                return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedEof, pos));
            }
        }
        if unlikely(unsafe *(p + pos) == b'}') {
            self.pos = pos.wrapping_add(1);
            return Ok(null);
        }

        let pred_slot = if depth < 4usize {
            depth
        } else {
            3usize
        };
        let pred_ptr: *const KeyPredTable = &self.preds[pred_slot];
        let pred_shape = unsafe (*pred_ptr).shape;
        let pred_len = unsafe (*pred_ptr).len;

        if likely(pred_shape != null && pred_len >= 1 && pred_len <= 16 && pos < safe16_end) {
            let obj_bytes = sizeof(ArenaObjectHeader).wrapping_add(pred_len.wrapping_mul(8usize));
            let base = self.bump(obj_bytes);
            let vals = (unsafe (base + sizeof(ArenaObjectHeader))) as *mut u64;
            let hdr = base as *mut ArenaObjectHeader;
            unsafe {
                (*hdr).shape = pred_shape;
                (*hdr).vals = vals;
                (*hdr).cap = pred_len as u32;
                (*hdr)._pad = 0u32;
            }
            let masks_ptr: *const KeyPredMask = unsafe &(*pred_ptr).masks[0];
            let rlen_ptr: *const u8 = unsafe &(*pred_ptr).raw_lens[0];
            let mut tags16: u64 = 0u64;
            let mut i: usize = 0;

            while i < pred_len {
                let key_start = pos;
                if unlikely(pos >= safe16_end) {
                    return self.parse_object_bailout_before(
                        depth,
                        pred_slot,
                        pred_shape,
                        vals,
                        tags16,
                        i,
                        base,
                        obj_bytes,
                        key_start,
                    );
                }
                let in0 = unsafe ptr::read_unaligned::<u64>(p + pos);
                let in1 = unsafe ptr::read_unaligned::<u64>(p + pos + 8);
                let km = unsafe (masks_ptr + i);
                let diff = in0 & unsafe (*km).mask0 ^ unsafe (*km).w0 | in1 & unsafe (*km).mask1 ^ unsafe (*km).w1;
                if unlikely(diff != 0u64) {
                    return self.parse_object_bailout_before(
                        depth,
                        pred_slot,
                        pred_shape,
                        vals,
                        tags16,
                        i,
                        base,
                        obj_bytes,
                        key_start,
                    );
                }
                pos = pos.wrapping_add((unsafe *(rlen_ptr + i)) as usize);
                if unlikely(pos >= n) {
                    self.pos = pos;
                    return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedEof, pos));
                }

                let mut vb = unsafe *(p + pos);
                if unlikely(vb <= 0x20u8) {
                    pos = s1::skip_ws_fast(p, pos, n);
                    vb = if pos < n {
                        unsafe *(p + pos)
                    } else {
                        0u8
                    };
                }
                let mut vtag: u8 = VAL_TAG_NULL;
                let mut vdata: u64 = 0u64;
                let mut next_b: u8 = 0u8;

                if likely(vb != b'"' && vb != b'{' && vb != b'[') {
                    let st = self.parse_scalar_fast(pos, vb)?;
                    vtag = st.tag;
                    vdata = st.data;
                    pos = st.pos;
                    next_b = st.next_b;
                } else if vb == b'"' {
                    self.pos = pos;
                    let sp = self.parse_string_direct()?;
                    pos = self.pos;
                    vtag = VAL_TAG_STR;
                    vdata = (sp as usize) as u64;
                    next_b = if likely(pos < n) {
                        unsafe *(p + pos)
                    } else {
                        0u8
                    };
                } else if vb == b'{' {
                    self.pos = pos;
                    let op = self.parse_object(depth + 1)?;
                    pos = self.pos;
                    vtag = VAL_TAG_OBJECT;
                    vdata = (op as usize) as u64;
                    next_b = if likely(pos < n) {
                        unsafe *(p + pos)
                    } else {
                        0u8
                    };
                } else {
                    self.pos = pos;
                    let ap = self.parse_array(depth + 1)?;
                    pos = self.pos;
                    vtag = VAL_TAG_ARRAY;
                    vdata = (ap as usize) as u64;
                    next_b = if likely(pos < n) {
                        unsafe *(p + pos)
                    } else {
                        0u8
                    };
                }

                unsafe *(vals + i) = vdata;
                tags16 |= vtag as u64 << (i << 2) as u64;

                let want_delim = if i + 1 < pred_len {
                    b','
                } else {
                    b'}'
                };
                if likely(next_b == want_delim) {
                    pos = pos.wrapping_add(1);
                    i = i.wrapping_add(1);
                    if i < pred_len && unlikely(pos < n && unsafe *(p + pos) <= 0x20u8) {
                        pos = s1::skip_ws_fast(p, pos, n);
                    }
                    continue;
                }
                if next_b == b'}' && self.alt_is_prefix[pred_slot] && i + 1 == self.preds_alt[pred_slot].len {
                    let alt_len = i + 1;
                    unsafe {
                        (*hdr).shape = self.preds_alt[pred_slot].shape;
                        (*hdr).cap = alt_len as u32;
                        (*hdr).tags16 = tags16;
                    }
                    let used_bytes = sizeof(ArenaObjectHeader).wrapping_add(alt_len.wrapping_mul(8usize));
                    if self.slab.acur == unsafe (base + obj_bytes) {
                        self.slab.acur = unsafe (base + used_bytes);
                    }
                    self.pos = pos.wrapping_add(1);
                    return Ok(base);
                }
                if unlikely(next_b <= 0x20u8 && pos < n) {
                    let wp = s1::skip_ws_fast(p, pos, n);
                    if wp < n && unsafe *(p + wp) == want_delim {
                        pos = wp.wrapping_add(1);
                        i = i.wrapping_add(1);
                        if i < pred_len && pos < n && unsafe *(p + pos) <= 0x20u8 {
                            pos = s1::skip_ws_fast(p, pos, n);
                        }
                        continue;
                    }
                }
                return self.parse_object_bailout_after(
                    depth,
                    pred_slot,
                    pred_shape,
                    vals,
                    tags16,
                    i + 1,
                    base,
                    obj_bytes,
                    pos,
                );
            }

            unsafe (*hdr).tags16 = tags16;
            self.pos = pos;
            return Ok(base);
        }

        self.pos = pos;
        let base_e = self.entry_stack.len();
        return self.parse_object_slow_continue(depth, pred_slot, base_e, 0, true, false, false);
    }

    // Compact, zero-call, zero-spill fast loop for homogeneous arrays of flat objects
    // (`1..=16` scalar fields) using schema-predicted value kinds and constant-advance number
    // parsing so out-of-order CPUs speculate field boundaries across objects. Commits each object
    // only after its closing `}` is verified; any schema/type/boundary deviation breaks cleanly
    // back to `parse_array`.
    @noinline
    const fn parse_flat_object_array(self: &mut Self, pred_slot: usize) bool {
        if pred_slot >= 4usize {
            return false;
        }
        let pred_ptr: *const KeyPredTable = &self.preds[pred_slot];
        let pred_shape = unsafe (*pred_ptr).shape;
        let pred_len = unsafe (*pred_ptr).len;
        if pred_shape == null || pred_len == 0 || pred_len > 16 || !unsafe (*pred_ptr).is_flat {
            return false;
        }
        let p = self.p;
        let n = self.n;
        if n < 24usize {
            return false;
        }
        let safe24_end = unsafe (p + (n - 24usize));
        let p_end = unsafe (p + n);
        let pred_tags16 = unsafe (*pred_ptr).flat_tags16;
        let obj_bytes = sizeof(ArenaObjectHeader).wrapping_add(pred_len.wrapping_mul(8usize));
        let masks_ptr: *const KeyPredMask = unsafe &(*pred_ptr).masks[0];
        let rlen_ptr: *const u8 = unsafe &(*pred_ptr).raw_lens[0];
        let kinds_ptr: *const u8 = unsafe &(*pred_ptr).flat_kinds[0];

        let mut committed = unsafe (p + self.pos);
        let mut acur = self.slab.acur;
        let mut aend_addr = self.slab.aend as usize;
        let mut vbase = self.val_data.as_mut_ptr();
        let mut vtbase = self.val_tags.as_mut_ptr();
        let mut vlen = self.val_data.len();
        let mut vcap = if self.val_data.capacity() < self.val_tags.capacity() {
            self.val_data.capacity()
        } else {
            self.val_tags.capacity()
        };
        let mut parsed_any = false;

        loop {
            let obj_start = if parsed_any {
                if unlikely(committed as usize >= p_end as usize || unsafe *committed != b',') {
                    break;
                }
                unsafe (committed + 1)
            } else {
                committed
            };
            if unlikely(obj_start as usize > safe24_end as usize || unsafe *obj_start != b'{') {
                break;
            }
            let cur_addr = acur as usize;
            if unlikely(aend_addr < cur_addr || aend_addr - cur_addr < obj_bytes) {
                self.slab.acur = acur;
                self.slab.refill(obj_bytes);
                acur = self.slab.acur;
                aend_addr = self.slab.aend as usize;
            }
            if unlikely(vlen >= vcap) {
                unsafe self.trunc_vals(vlen);
                let grow = if vlen < 4096 {
                    4096usize
                } else {
                    vlen
                };
                self.val_data.reserve(grow);
                self.val_tags.reserve(grow);
                vbase = self.val_data.as_mut_ptr();
                vtbase = self.val_tags.as_mut_ptr();
                vcap = if self.val_data.capacity() < self.val_tags.capacity() {
                    self.val_data.capacity()
                } else {
                    self.val_tags.capacity()
                };
            }

            let base = acur;
            let vals = (unsafe (base + sizeof(ArenaObjectHeader))) as *mut u64;
            let mut cur = unsafe (obj_start + 1);
            let mut ok = true;
            let mut i: usize = 0;

            while i < pred_len {
                if unlikely(cur as usize > safe24_end as usize) {
                    ok = false;
                    break;
                }
                let in0 = unsafe ptr::read_unaligned::<u64>(cur);
                let in1 = unsafe ptr::read_unaligned::<u64>(cur + 8);
                let km = unsafe (masks_ptr + i);
                let diff = in0 & unsafe (*km).mask0 ^ unsafe (*km).w0 | in1 & unsafe (*km).mask1 ^ unsafe (*km).w1;
                if unlikely(diff != 0u64) {
                    ok = false;
                    break;
                }
                cur = unsafe (cur + (*(rlen_ptr + i)) as usize);
                if unlikely(cur as usize > safe24_end as usize) {
                    ok = false;
                    break;
                }

                let kind = unsafe *(kinds_ptr + i);
                let mut vdata: u64 = 0u64;
                let mut next_b: u8 = 0u8;

                if kind == VAL_TAG_INT {
                    if likely(unsafe *cur != b'-') {
                        let (nok, nv, adv, eb) = jnum::parse_json_u64_unchecked_15(cur, 0);
                        if unlikely(!nok || nv > 0x7FFF_FFFF_FFFF_FFFFu64) {
                            ok = false;
                            break;
                        }
                        vdata = nv;
                        cur = unsafe (cur + adv);
                        next_b = eb;
                    } else {
                        let (nok, nv, adv, eb) = jnum::parse_json_u64_unchecked_15(unsafe (cur + 1), 0);
                        if unlikely(!nok || nv == 0u64 || nv > 0x8000_0000_0000_0000u64) {
                            ok = false;
                            break;
                        }
                        vdata = 0u64.wrapping_sub(nv);
                        cur = unsafe (cur + adv.wrapping_add(1));
                        next_b = eb;
                    }
                } else if kind == VAL_TAG_FLOAT {
                    let (fok, fbits, adv, eb) = jnum::parse_flat_decimal_unchecked(cur);
                    if unlikely(!fok) {
                        ok = false;
                        break;
                    }
                    vdata = fbits;
                    cur = unsafe (cur + adv);
                    next_b = eb;
                } else if kind == VAL_TAG_BOOL {
                    let w = unsafe ptr::read_unaligned::<u64>(cur);
                    if w as u32 == 0x6575_7274u32 {
                        vdata = 1u64;
                        next_b = (w >> 32u64) as u8;
                        cur = unsafe (cur + 4);
                    } else if likely((w & 0x0000_00FF_FFFF_FFFFu64) == 0x0000_0065_736C_6166u64) {
                        vdata = 0u64;
                        next_b = (w >> 40u64) as u8;
                        cur = unsafe (cur + 5);
                    } else {
                        ok = false;
                        break;
                    }
                } else {
                    let w = unsafe ptr::read_unaligned::<u64>(cur);
                    if unlikely(w as u32 != 0x6C6C_756Eu32) {
                        ok = false;
                        break;
                    }
                    vdata = 0u64;
                    next_b = (w >> 32u64) as u8;
                    cur = unsafe (cur + 4);
                }

                unsafe *(vals + i) = vdata;
                let want_delim = if i + 1 < pred_len {
                    b','
                } else {
                    b'}'
                };
                if unlikely(next_b != want_delim) {
                    ok = false;
                    break;
                }
                cur = unsafe (cur + 1);
                i = i.wrapping_add(1);
            }

            if unlikely(!ok) {
                break;
            }

            let hdr = base as *mut ArenaObjectHeader;
            unsafe {
                (*hdr).shape = pred_shape;
                (*hdr).vals = vals;
                (*hdr).tags16 = pred_tags16;
                (*hdr).cap = pred_len as u32;
                (*hdr)._pad = 0u32;
                *(vbase + vlen) = (base as usize) as u64;
                *(vtbase + vlen) = VAL_TAG_OBJECT;
            }
            acur = unsafe (base + obj_bytes);
            vlen = vlen + 1;
            committed = cur;
            parsed_any = true;
        }

        self.pos = (committed as usize).wrapping_sub(p as usize);
        self.slab.acur = acur;
        unsafe self.trunc_vals(vlen);
        return parsed_any;
    }

    // Zero-recursion, zero-`val_stack`-bounce fast loop for homogeneous arrays of decimal pairs
    // (`[lon,lat],[lon,lat],...`). Commits each pair directly into the slab after verifying `]`.
    @noinline
    fn parse_flat_pair_array(self: &mut Self) bool {
        let p = self.p;
        let n = self.n;
        if n < 48usize {
            return false;
        }
        let safe48_end = unsafe (p + (n - 48usize));
        let p_end = unsafe (p + n);
        let elems_off = sizeof(ArenaArrayHeader);
        let pair_bytes = arena_align_up(elems_off.wrapping_add(18usize), 8usize);

        let mut committed = unsafe (p + self.pos);
        let mut acur = self.slab.acur;
        let mut aend_addr = self.slab.aend as usize;
        let mut vbase = self.val_data.as_mut_ptr();
        let mut vtbase = self.val_tags.as_mut_ptr();
        let mut vlen = self.val_data.len();
        let mut vcap = if self.val_data.capacity() < self.val_tags.capacity() {
            self.val_data.capacity()
        } else {
            self.val_tags.capacity()
        };
        let mut parsed_any = false;

        let p10: *const f64 = &jnum::EXACT_POW10_F64[0];
        loop {
            let pair_start = if parsed_any {
                if unlikely(committed as usize >= p_end as usize || unsafe *committed != b',') {
                    break;
                }
                unsafe (committed + 1)
            } else {
                committed
            };
            if unlikely(pair_start as usize > safe48_end as usize || unsafe *pair_start != b'[') {
                break;
            }
            let cur_addr = acur as usize;
            if unlikely(aend_addr < cur_addr || aend_addr - cur_addr < pair_bytes) {
                self.slab.acur = acur;
                self.slab.refill(pair_bytes);
                acur = self.slab.acur;
                aend_addr = self.slab.aend as usize;
            }
            if unlikely(vlen >= vcap) {
                unsafe self.trunc_vals(vlen);
                let grow = if vlen < 1024 {
                    1024usize
                } else {
                    vlen
                };
                self.val_data.reserve(grow);
                self.val_tags.reserve(grow);
                vbase = self.val_data.as_mut_ptr();
                vtbase = self.val_tags.as_mut_ptr();
                vcap = if self.val_data.capacity() < self.val_tags.capacity() {
                    self.val_data.capacity()
                } else {
                    self.val_tags.capacity()
                };
            }
            let c1 = unsafe (pair_start + 1);
            let (ok1, neg1, mant1, nf1, adv1, nb1) = jnum::parse_decimal_mant_unchecked(c1);
            if unlikely(!ok1 || nb1 != b',') {
                break;
            }
            let c2 = unsafe (c1 + adv1.wrapping_add(1));
            let (ok2, neg2, mant2, nf2, adv2, nb2) = jnum::parse_decimal_mant_unchecked(c2);
            if unlikely(!ok2 || nb2 != b']') {
                break;
            }
            let m1 = mant1 as f64 / unsafe *(p10 + nf1);
            let m2 = mant2 as f64 / unsafe *(p10 + nf2);
            let b1 = m1.to_bits() | neg1 as u64 << 63u64;
            let b2 = m2.to_bits() | neg2 as u64 << 63u64;
            let base = acur;
            let dst_vals = (unsafe (base + elems_off)) as *mut u64;
            let dst_tags = (unsafe (base + elems_off.wrapping_add(16usize))) as *mut u16;
            unsafe {
                *(base as *mut ArenaArrayHeader) = ArenaArrayHeader { len: 2u32, cap: 2u32, vals: dst_vals };
                *dst_vals = b1;
                *(dst_vals + 1) = b2;
                *dst_tags = 0x0404u16;
                *(vbase + vlen) = (base as usize) as u64;
                *(vtbase + vlen) = VAL_TAG_ARRAY;
            }
            acur = unsafe (base + pair_bytes);
            vlen = vlen.wrapping_add(1);
            committed = unsafe (c2 + adv2.wrapping_add(1));
            parsed_any = true;
        }

        self.pos = (committed as usize).wrapping_sub(p as usize);
        self.slab.acur = acur;
        unsafe self.trunc_vals(vlen);
        return parsed_any;
    }

    fn parse_array(self: &mut Self, depth: usize) Result<*const u8, tape::JsonError> {
        if unlikely(depth > ARENA_MAX_DEPTH) {
            return Err(tape::JsonError::new(tape::JsonErrorKind::DepthLimit, self.pos));
        }
        let p = self.p;
        let n = self.n;
        let mut pos = self.pos.wrapping_add(1);
        if unlikely(pos >= n) {
            self.pos = pos;
            return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedEof, pos));
        }
        if unlikely(unsafe *(p + pos) <= 0x20u8) {
            pos = s1::skip_ws_fast(p, pos, n);
            if unlikely(pos >= n) {
                self.pos = pos;
                return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedEof, pos));
            }
        }
        let first_b = unsafe *(p + pos);
        if unlikely(first_b == b']') {
            self.pos = pos.wrapping_add(1);
            return Ok(null);
        }

        // Fast direct-to-slab path for short numeric arrays (<= 8 scalars, e.g. `[lon,lat]`, `"seats":[100,101,...]`).
        // Writes directly into spare slab capacity (zero stack init, zero `val_stack` bounce, zero copy).
        let elems_off = sizeof(ArenaArrayHeader);
        let max_local_bytes = elems_off.wrapping_add(8usize.wrapping_mul(9usize)).wrapping_add(8usize);
        let slab_avail = if self.slab.aend as usize >= self.slab.acur as usize {
            (self.slab.aend as usize).wrapping_sub(self.slab.acur as usize)
        } else {
            0usize
        };
        if (first_b.wrapping_sub(b'0') <= 9u8 || first_b == b'-') && likely(slab_avail >= max_local_bytes) {
            let base = self.slab.acur;
            let dst = (unsafe (base + elems_off)) as *mut u64;
            let mut tags_packed: u64 = 0u64;
            let mut lcnt: usize = 0;
            let mut lpos = pos;
            let mut lb = first_b;
            let mut done_local = false;
            while lcnt < 8 {
                if unlikely(!(lb.wrapping_sub(b'0') <= 9u8 || lb == b'-' || lb == b't' || lb == b'f' || lb == b'n')) {
                    break;
                }
                let st = switch self.parse_scalar_fast(lpos, lb) {
                    Ok(s) => s,
                    Err(e) => {
                        self.pos = lpos;
                        return Err(e);
                    },
                };
                unsafe *(dst + lcnt) = st.data;
                tags_packed = tags_packed | st.tag as u64 << (lcnt << 3) as u64;
                lcnt = lcnt.wrapping_add(1);
                lpos = st.pos;
                let mut nb = st.next_b;
                if unlikely(nb <= 0x20u8 && lpos < n) {
                    lpos = s1::skip_ws_fast(p, lpos, n);
                    nb = if lpos < n {
                        unsafe *(p + lpos)
                    } else {
                        0u8
                    };
                }
                if nb == b']' {
                    self.pos = lpos.wrapping_add(1);
                    done_local = true;
                    break;
                }
                if unlikely(nb != b',') {
                    self.pos = lpos;
                    return Err(tape::JsonError::new(tape::JsonErrorKind::InvalidSyntax, lpos));
                }
                lpos = lpos.wrapping_add(1);
                if unlikely(lpos >= n) {
                    self.pos = lpos;
                    return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedEof, lpos));
                }
                lb = unsafe *(p + lpos);
                if lb == b' ' {
                    lpos = lpos.wrapping_add(1);
                    if unlikely(lpos >= n) {
                        self.pos = lpos;
                        return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedEof, lpos));
                    }
                    lb = unsafe *(p + lpos);
                } else if unlikely(lb <= 0x20u8) {
                    lpos = s1::skip_ws_fast(p, lpos, n);
                    if unlikely(lpos >= n) {
                        self.pos = lpos;
                        return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedEof, lpos));
                    }
                    lb = unsafe *(p + lpos);
                }
            }
            if likely(done_local) {
                let dst_tags = unsafe (dst as *mut u8 + (lcnt << 3));
                unsafe ptr::write_unaligned::<u64>(dst_tags, tags_packed);
                let total = arena_align_up(elems_off.wrapping_add(lcnt.wrapping_mul(9usize)), 8usize);
                unsafe *(base as *mut ArenaArrayHeader) = ArenaArrayHeader {
                    len: lcnt as u32,
                    cap: lcnt as u32,
                    vals: dst,
                };
                self.slab.acur = unsafe (base + total);
                return Ok(base);
            }
            let base_v = self.val_data.len();
            for j in 0..lcnt {
                self.push_val((tags_packed >> (j << 3) as u64 & 0xFFu64) as u8, unsafe *(dst + j));
            }
            return self.parse_array_continue(depth, lpos, base_v);
        }

        let base_v = self.val_data.len();
        return self.parse_array_continue(depth, pos, base_v);
    }

    fn parse_array_continue(self: &mut Self, depth: usize, pos0: usize, base_v: usize) Result<
        *const u8,
        tape::JsonError
    > {
        let p = self.p;
        let n = self.n;
        let mut pos = pos0;
        loop {
            let mut vb = unsafe *(p + pos);
            if unlikely(vb <= 0x20u8) {
                pos = s1::skip_ws_fast(p, pos, n);
                if unlikely(pos >= n) {
                    self.pos = pos;
                    unsafe self.trunc_vals(base_v);
                    return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedEof, pos));
                }
                vb = unsafe *(p + pos);
            }

            let mut next_b: u8 = 0u8;
            let mut have_next_b = false;

            if vb == b'{' {
                self.pos = pos;
                let op = switch self.parse_object(depth + 1) {
                    Ok(o) => o,
                    Err(e) => {
                        unsafe self.trunc_vals(base_v);
                        return Err(e);
                    },
                };
                pos = self.pos;
                self.push_val(VAL_TAG_OBJECT, (op as usize) as u64);
            } else if vb.wrapping_sub(b'0') <= 9u8 || vb == b'-' || vb == b't' || vb == b'f' || vb == b'n' {
                let st = switch self.parse_scalar_fast(pos, vb) {
                    Ok(s) => s,
                    Err(e) => {
                        self.pos = pos;
                        unsafe self.trunc_vals(base_v);
                        return Err(e);
                    },
                };
                pos = st.pos;
                next_b = st.next_b;
                have_next_b = true;
                self.push_val(st.tag, st.data);
            } else if vb == b'"' {
                self.pos = pos;
                let sp = switch self.parse_string_direct() {
                    Ok(s) => s,
                    Err(e) => {
                        unsafe self.trunc_vals(base_v);
                        return Err(e);
                    },
                };
                pos = self.pos;
                self.push_val(VAL_TAG_STR, (sp as usize) as u64);
            } else if vb == b'[' {
                self.pos = pos;
                let ap = switch self.parse_array(depth + 1) {
                    Ok(a) => a,
                    Err(e) => {
                        unsafe self.trunc_vals(base_v);
                        return Err(e);
                    },
                };
                pos = self.pos;
                self.push_val(VAL_TAG_ARRAY, (ap as usize) as u64);
            } else {
                self.pos = pos;
                unsafe self.trunc_vals(base_v);
                return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedToken, pos));
            }

            if !have_next_b {
                if unlikely(pos >= n) {
                    self.pos = pos;
                    unsafe self.trunc_vals(base_v);
                    return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedEof, pos));
                }
                next_b = unsafe *(p + pos);
            }
            if likely(next_b == b',') {
                pos = pos.wrapping_add(1);
                let child_slot = if depth + 1 < 4usize {
                    depth + 1
                } else {
                    3usize
                };
                if likely(pos < n && unsafe *(p + pos) == b'{' && self.preds[child_slot].is_flat) {
                    self.pos = pos;
                    if self.parse_flat_object_array(child_slot) {
                        pos = self.pos;
                        if unlikely(pos >= n) {
                            unsafe self.trunc_vals(base_v);
                            return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedEof, pos));
                        }
                        let after_b = unsafe *(p + pos);
                        if likely(after_b == b']') {
                            pos = pos.wrapping_add(1);
                            break;
                        }
                        if after_b == b',' {
                            pos = pos.wrapping_add(1);
                            continue;
                        }
                        if after_b <= 0x20u8 {
                            pos = s1::skip_ws_fast(p, pos, n);
                            if unlikely(pos >= n) {
                                self.pos = pos;
                                unsafe self.trunc_vals(base_v);
                                return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedEof, pos));
                            }
                            let d2 = unsafe *(p + pos);
                            if d2 == b',' {
                                pos = pos.wrapping_add(1);
                                continue;
                            }
                            if d2 == b']' {
                                pos = pos.wrapping_add(1);
                                break;
                            }
                        }
                        self.pos = pos;
                        unsafe self.trunc_vals(base_v);
                        return Err(tape::JsonError::new(tape::JsonErrorKind::InvalidSyntax, pos));
                    }
                    pos = self.pos;
                } else if pos.wrapping_add(1) < n && unsafe *(p + pos) == b'[' {
                    let nb0 = unsafe *(p + pos.wrapping_add(1));
                    if nb0 == b'-' || nb0.wrapping_sub(b'0') <= 9u8 {
                        self.pos = pos;
                        if self.parse_flat_pair_array() {
                            pos = self.pos;
                            if unlikely(pos >= n) {
                                unsafe self.trunc_vals(base_v);
                                return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedEof, pos));
                            }
                            let after_b = unsafe *(p + pos);
                            if likely(after_b == b']') {
                                pos = pos.wrapping_add(1);
                                break;
                            }
                            if after_b == b',' {
                                pos = pos.wrapping_add(1);
                                continue;
                            }
                            if after_b <= 0x20u8 {
                                pos = s1::skip_ws_fast(p, pos, n);
                                if unlikely(pos >= n) {
                                    self.pos = pos;
                                    unsafe self.trunc_vals(base_v);
                                    return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedEof, pos));
                                }
                                let d2 = unsafe *(p + pos);
                                if d2 == b',' {
                                    pos = pos.wrapping_add(1);
                                    continue;
                                }
                                if d2 == b']' {
                                    pos = pos.wrapping_add(1);
                                    break;
                                }
                            }
                            self.pos = pos;
                            unsafe self.trunc_vals(base_v);
                            return Err(tape::JsonError::new(tape::JsonErrorKind::InvalidSyntax, pos));
                        }
                        pos = self.pos;
                    }
                }
                continue;
            }
            if likely(next_b == b']') {
                pos = pos.wrapping_add(1);
                break;
            }
            if unlikely(next_b <= 0x20u8) {
                pos = s1::skip_ws_fast(p, pos, n);
                if unlikely(pos >= n) {
                    self.pos = pos;
                    unsafe self.trunc_vals(base_v);
                    return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedEof, pos));
                }
                let d = unsafe *(p + pos);
                if d == b',' {
                    pos = pos.wrapping_add(1);
                    continue;
                }
                if d == b']' {
                    pos = pos.wrapping_add(1);
                    break;
                }
            }
            self.pos = pos;
            unsafe self.trunc_vals(base_v);
            return Err(tape::JsonError::new(tape::JsonErrorKind::InvalidSyntax, pos));
        }

        self.pos = pos;
        let count = self.val_data.len().wrapping_sub(base_v);
        let (elems_off, total) = switch arena_array_alloc_bytes(count) {
            Some(pair) => pair,
            None => {
                panic("ArenaArray: capacity overflow");
            },
        };
        let base = self.bump(total);
        let dst_vals = (unsafe (base + elems_off)) as *mut u64;
        let dst_tags = unsafe (dst_vals as *mut u8 + (count << 3));
        unsafe {
            *(base as *mut ArenaArrayHeader) = ArenaArrayHeader { len: count as u32, cap: count as u32, vals: dst_vals };
            ptr::copy_nonoverlapping(self.val_data.as_ptr() + base_v, dst_vals, count);
            ptr::copy_nonoverlapping(self.val_tags.as_ptr() + base_v, dst_tags, count);
            self.trunc_vals(base_v);
        }
        return Ok(base);
    }

    fn parse_root(self: &mut Self) Result<RawArenaValue, tape::JsonError> {
        self.skip_ws();
        if unlikely(self.pos >= self.n) {
            return Err(tape::JsonError::new(tape::JsonErrorKind::Empty, self.pos));
        }
        let b = unsafe *(self.p + self.pos);
        let root = if b == b'[' {
            RawArenaValue::Array(self.parse_array(0)?)
        } else if b == b'{' {
            RawArenaValue::Object(self.parse_object(0)?)
        } else if b == b'"' {
            RawArenaValue::Str(self.parse_string_direct()?)
        } else {
            let st = self.parse_scalar_fast(self.pos, b)?;
            self.pos = st.pos;
            unpack_entry_raw(st.tag, st.data)
        };
        self.skip_ws();
        if unlikely(self.pos != self.n) {
            return Err(tape::JsonError::new(tape::JsonErrorKind::TrailingData, self.pos));
        }
        return Ok(root);
    }

    fn parse_one_value_at(self: &mut Self, b: u8) Result<RawArenaValue, tape::JsonError> {
        if b == b'{' {
            return Ok(Object(self.parse_object(1)?));
        }
        if b == b'[' {
            return Ok(Array(self.parse_array(1)?));
        }
        if b == b'"' {
            return Ok(Str(self.parse_string_direct()?));
        }
        let st = self.parse_scalar_fast(self.pos, b)?;
        self.pos = st.pos;
        return Ok(unpack_entry_raw(st.tag, st.data));
    }

    fn pack_val_stack_array(self: &mut Self, base_v: usize) RawArenaValue {
        let count = self.val_data.len().wrapping_sub(base_v);
        let (elems_off, total) = switch arena_array_alloc_bytes(count) {
            Some(pair) => pair,
            None => {
                panic("ArenaArray: capacity overflow");
            },
        };
        let base = self.bump(total);
        let dst_vals = (unsafe (base + elems_off)) as *mut u64;
        let dst_tags = unsafe (dst_vals as *mut u8 + (count << 3));
        unsafe {
            *(base as *mut ArenaArrayHeader) = ArenaArrayHeader { len: count as u32, cap: count as u32, vals: dst_vals };
            if count > 0 {
                ptr::copy_nonoverlapping(self.val_data.as_ptr() + base_v, dst_vals, count);
                ptr::copy_nonoverlapping(self.val_tags.as_ptr() + base_v, dst_tags, count);
            }
            self.trunc_vals(base_v);
        }
        return Array(base);
    }

    // Parse all non-blank newline-delimited JSON records in `p[0..n]` into a single ArenaArray.
    fn parse_jsonl_root(self: &mut Self) Result<RawArenaValue, tape::JsonError> {
        let base_v = self.val_data.len();
        let p = self.p;
        let n = self.n;
        loop {
            self.skip_ws();
            if self.pos >= n {
                break;
            }
            let b = unsafe *(p + self.pos);
            let elem = switch self.parse_one_value_at(b) {
                Ok(v) => v,
                Err(e) => {
                    unsafe self.trunc_vals(base_v);
                    return Err(e);
                },
            };
            let (et, ed) = pack_entry_val(elem);
            self.push_val(et, ed);
            // Require whitespace/newline or EOF between JSONL records.
            if self.pos < n {
                let sep = unsafe *(p + self.pos);
                if sep != b'\n' && sep != b'\r' && sep != b' ' && sep != b'\t' {
                    let err_pos = self.pos;
                    unsafe self.trunc_vals(base_v);
                    return Err(tape::JsonError::new(tape::JsonErrorKind::TrailingData, err_pos));
                }
                while self.pos < n {
                    let c = unsafe *(p + self.pos);
                    if c == b' ' || c == b'\t' || c == b'\r' {
                        self.pos += 1;
                    } else if c == b'\n' {
                        self.pos += 1;
                        break;
                    } else {
                        let err_pos = self.pos;
                        unsafe self.trunc_vals(base_v);
                        return Err(tape::JsonError::new(tape::JsonErrorKind::TrailingData, err_pos));
                    }
                }
            }
        }
        return Ok(self.pack_val_stack_array(base_v));
    }

    // Parse a comma-separated sequence of JSON values (interior of a top-level array chunk).
    fn parse_array_slice_root(self: &mut Self) Result<RawArenaValue, tape::JsonError> {
        let base_v = self.val_data.len();
        let p = self.p;
        let n = self.n;
        self.skip_ws();
        if self.pos >= n {
            return Ok(self.pack_val_stack_array(base_v));
        }
        loop {
            self.skip_ws();
            if self.pos >= n {
                unsafe self.trunc_vals(base_v);
                return Err(tape::JsonError::new(tape::JsonErrorKind::UnexpectedEof, self.pos));
            }
            let b = unsafe *(p + self.pos);
            let elem = switch self.parse_one_value_at(b) {
                Ok(v) => v,
                Err(e) => {
                    unsafe self.trunc_vals(base_v);
                    return Err(e);
                },
            };
            let (et, ed) = pack_entry_val(elem);
            self.push_val(et, ed);
            self.skip_ws();
            if self.pos >= n {
                break;
            }
            if unsafe *(p + self.pos) == b',' {
                self.pos += 1;
                continue;
            }
            let err_pos = self.pos;
            unsafe self.trunc_vals(base_v);
            return Err(tape::JsonError::new(tape::JsonErrorKind::InvalidSyntax, err_pos));
        }
        return Ok(self.pack_val_stack_array(base_v));
    }
}

fn parse_direct_into_state(st: &mut ValueArenaState, p: *const u8, n: usize) Result<RawArenaValue, tape::JsonError> {
    let mut parser = DirectArenaParser::init(st, p, n);
    let res = parser.parse_root();
    parser.release_slab_tail();
    return res;
}

struct ValueArenaState {
    arena: arena::Arena<'static, Global>,
    interner: KeyInterner,
}

/// Contiguous bump arena with key interning for zero-per-node-allocation mutable [`ArenaValue`] trees.
///
/// Repeated object keys across one or many documents are deduplicated into a single arena copy via
/// an internal hash table, and array/object backing storage is bump-allocated out of arena chunks
/// (released with one `free` per chunk on drop).
pub struct ValueArena {
    // Single-threaded interior mutability (Send, never Sync) lets callers parse and mutate multiple
    // documents inside one arena without violating borrow exclusivity; `reset` requires `&mut Self`.
    state: UnsafeCell<ValueArenaState>,
}

// Safety: `ValueArena` uniquely owns its chunks and key table; it is never `Sync`.
unsafe extend ValueArena as Send {}

fn alloc_shape_append<'a>(
    a: &mut arena::ArenaAlloc<'a, Global>,
    old_shape: *const ArenaObjectShape,
    old_len: usize,
    kptr: *const u8,
    ksig: u64,
) *const ArenaObjectShape {
    let new_len = old_len + 1;
    let lay = switch arena_shape_layout(new_len) {
        Some(l) => l,
        None => {
            panic("ArenaObject: capacity overflow");
        },
    };
    let base = (unsafe a.alloc(lay.total, alignof(u64))) as *mut u8;
    let sigs = (unsafe (base + lay.sigs_off)) as *mut u64;
    let keys = (unsafe (base + lay.keys_off)) as *mut *const u8;
    if old_len > 0 && old_shape != null {
        let osh = unsafe &*old_shape;
        unsafe {
            ptr::copy_nonoverlapping(osh.sigs, sigs, old_len);
            ptr::copy_nonoverlapping(osh.keys, keys, old_len);
        }
    }
    unsafe {
        *(sigs + old_len) = ksig;
        *(keys + old_len) = kptr;
    }
    let sh = unsafe &mut *(base as *mut ArenaObjectShape);
    sh.len = new_len as u32;
    sh.sigs = sigs;
    sh.keys = keys;
    sh.all_keys_clean = shape_all_keys_clean(keys, new_len);
    if lay.use_hash {
        let buckets = (unsafe (base + lay.buckets_off)) as *mut u32;
        sh.hash_mask = lay.hmask as u32;
        sh.buckets = buckets;
        for z in 0..64 {
            sh.lut[z] = 0u8;
        }
        shape_populate_buckets(keys, new_len, buckets, lay.hash_cap);
    } else {
        sh.hash_mask = 0u32;
        sh.buckets = null;
        if new_len <= 16 {
            shape_populate_lut(&mut sh.lut[0], sigs, new_len);
        }
    }
    return base as *const ArenaObjectShape;
}

fn alloc_shape_remove<'a>(
    a: &mut arena::ArenaAlloc<'a, Global>,
    old_shape: &ArenaObjectShape,
    old_len: usize,
    remove_idx: usize,
) *const ArenaObjectShape {
    let new_len = old_len - 1;
    if new_len == 0 {
        return null;
    }
    let lay = switch arena_shape_layout(new_len) {
        Some(l) => l,
        None => {
            panic("ArenaObject: capacity overflow");
        },
    };
    let base = (unsafe a.alloc(lay.total, alignof(u64))) as *mut u8;
    let sigs = (unsafe (base + lay.sigs_off)) as *mut u64;
    let keys = (unsafe (base + lay.keys_off)) as *mut *const u8;
    if remove_idx > 0 {
        unsafe {
            ptr::copy_nonoverlapping(old_shape.sigs, sigs, remove_idx);
            ptr::copy_nonoverlapping(old_shape.keys, keys, remove_idx);
        }
    }
    let tail = new_len - remove_idx;
    if tail > 0 {
        unsafe {
            ptr::copy_nonoverlapping(old_shape.sigs + remove_idx + 1, sigs + remove_idx, tail);
            ptr::copy_nonoverlapping(old_shape.keys + remove_idx + 1, keys + remove_idx, tail);
        }
    }
    let sh = unsafe &mut *(base as *mut ArenaObjectShape);
    sh.len = new_len as u32;
    sh.sigs = sigs;
    sh.keys = keys;
    sh.all_keys_clean = shape_all_keys_clean(keys, new_len);
    if lay.use_hash {
        let buckets = (unsafe (base + lay.buckets_off)) as *mut u32;
        sh.hash_mask = lay.hmask as u32;
        sh.buckets = buckets;
        for z in 0..64 {
            sh.lut[z] = 0u8;
        }
        shape_populate_buckets(keys, new_len, buckets, lay.hash_cap);
    } else {
        sh.hash_mask = 0u32;
        sh.buckets = null;
        if new_len <= 16 {
            shape_populate_lut(&mut sh.lut[0], sigs, new_len);
        }
    }
    return base as *const ArenaObjectShape;
}

extend ValueArena {
    /// Create an empty [`ValueArena`] without allocating until the first string, key, or container.
    pub fn new() ValueArena {
        let st = ValueArenaState {
            arena: arena::Arena::<Global>::with_max_chunk(65536usize),
            interner: KeyInterner::new(),
        };
        return ValueArena { state: UnsafeCell::<ValueArenaState>::new(st) };
    }

    /// Intern `key` inside this arena, returning its canonical [`ArenaStr`] handle.
    pub fn intern_key<'a>(self: &'a Self, key: str) ArenaStr<'a> {
        let st = unsafe &mut *self.state.get();
        let mut a = st.arena.allocator();
        let (p, _, _) = st.interner.intern(key, &mut a);
        return ArenaStr::<'a> { raw: p };
    }

    /// Copy UTF-8 `s` into this arena (empty string allocates 0 bytes).
    pub fn alloc_str<'a>(self: &'a Self, s: str) ArenaStr<'a> {
        let st = unsafe &mut *self.state.get();
        let mut a = st.arena.allocator();
        return ArenaStr::<'a> { raw: alloc_arena_str_raw(&mut a, s) };
    }

    /// Allocate a new empty mutable [`ArenaArray`] with initial capacity `cap`.
    pub fn new_array_with_capacity<'a>(self: &'a Self, cap: usize) ArenaArray<'a> {
        let c = if cap < 4 {
            4usize
        } else {
            cap
        };
        let (elems_off, total) = switch arena_array_alloc_bytes(c) {
            Some(pair) => pair,
            None => {
                panic("ArenaArray: capacity overflow");
            },
        };
        let st = unsafe &mut *self.state.get();
        let mut a = st.arena.allocator();
        let base = (unsafe a.alloc(total, alignof(u64))) as *mut u8;
        let vals = (unsafe (base + elems_off)) as *mut u64;
        unsafe *(base as *mut ArenaArrayHeader) = ArenaArrayHeader { len: 0u32, cap: c as u32, vals: vals };
        return ArenaArray::<'a> { raw: base };
    }

    /// Allocate a new empty mutable [`ArenaArray`].
    pub fn new_array<'a>(self: &'a Self) ArenaArray<'a> {
        return self.new_array_with_capacity(4);
    }

    /// Allocate a new empty mutable [`ArenaObject`] with initial entry capacity `cap`.
    pub fn new_object_with_capacity<'a>(self: &'a Self, cap: usize) ArenaObject<'a> {
        let c = if cap < 4 {
            4usize
        } else {
            cap
        };
        let vals_bytes = switch arena_obj_vals_bytes(c) {
            Some(vb) => vb,
            None => {
                panic("ArenaObject: capacity overflow");
            },
        };
        let total = sizeof(ArenaObjectHeader).wrapping_add(vals_bytes);
        let st = unsafe &mut *self.state.get();
        let mut a = st.arena.allocator();
        let base = (unsafe a.alloc(total, alignof(u64))) as *mut u8;
        let vals = (unsafe (base + sizeof(ArenaObjectHeader))) as *mut u64;
        unsafe *(base as *mut ArenaObjectHeader) = ArenaObjectHeader {
            shape: null,
            vals: vals,
            tags16: 0u64,
            cap: c as u32,
            _pad: 0u32,
        };
        return ArenaObject::<'a> { raw: base };
    }

    /// Allocate a new empty mutable [`ArenaObject`].
    pub fn new_object<'a>(self: &'a Self) ArenaObject<'a> {
        return self.new_object_with_capacity(4);
    }

    /// Overwrite element `index` of `arr` in-place; returns `false` if out of bounds.
    pub const fn array_set<'a>(self: &'a Self, arr: ArenaArray<'a>, index: usize, val: ArenaValue<'a>) bool {
        if arr.raw == null {
            return false;
        }
        let hdr = unsafe &mut *(ptr::cast_mut(arr.raw) as *mut ArenaArrayHeader);
        if index >= hdr.len as usize {
            return false;
        }
        let (vtag, vdata) = pack_entry_val(arena_val_to_raw(val));
        unsafe {
            *(hdr.vals + index) = vdata;
            *(hdr.vals as *mut u8 + (hdr.cap as usize << 3) + index) = vtag;
        }
        return true;
    }

    /// Append `val` to `arr`, growing backing storage inside this arena when full.
    ///
    /// Returns the array handle (allocating a header when `arr` is the zero-byte empty handle).
    pub fn array_push<'a>(self: &'a Self, arr: ArenaArray<'a>, val: ArenaValue<'a>) ArenaArray<'a> {
        let target = if arr.raw == null {
            self.new_array_with_capacity(4)
        } else {
            arr
        };
        let hdr = unsafe &mut *(ptr::cast_mut(target.raw) as *mut ArenaArrayHeader);
        let len = hdr.len as usize;
        let cap = hdr.cap as usize;
        if len == cap {
            let new_cap = if cap < 4 {
                4usize
            } else {
                cap.wrapping_mul(2)
            };
            if new_cap <= cap || new_cap > isize::MAX as usize / 9usize {
                panic("ArenaArray: capacity overflow");
            }
            let bytes = new_cap * 9usize;
            let st = unsafe &mut *self.state.get();
            let mut a = st.arena.allocator();
            let next_vals = (unsafe a.alloc(bytes, alignof(u64))) as *mut u64;
            let next_tags = unsafe (next_vals as *mut u8 + (new_cap << 3));
            if len > 0 {
                let old_tags = unsafe (hdr.vals as *const u8 + (cap << 3));
                unsafe {
                    ptr::copy_nonoverlapping(hdr.vals, next_vals, len);
                    ptr::copy_nonoverlapping(old_tags, next_tags, len);
                }
            }
            hdr.vals = next_vals;
            hdr.cap = new_cap as u32;
        }
        let (vtag, vdata) = pack_entry_val(arena_val_to_raw(val));
        let cur_cap = hdr.cap as usize;
        unsafe {
            *(hdr.vals + len) = vdata;
            *(hdr.vals as *mut u8 + (cur_cap << 3) + len) = vtag;
        }
        hdr.len = (len + 1) as u32;
        return target;
    }

    /// Remove and return the last element of `arr`, or `None` if empty.
    pub const fn array_pop<'a>(self: &'a Self, arr: ArenaArray<'a>) Option<ArenaValue<'a>> {
        if arr.raw == null {
            return None;
        }
        let hdr = unsafe &mut *(ptr::cast_mut(arr.raw) as *mut ArenaArrayHeader);
        if hdr.len == 0u32 {
            return None;
        }
        let last = (hdr.len - 1u32) as usize;
        hdr.len = last as u32;
        let val = unsafe *(hdr.vals + last);
        let tag = unsafe *(hdr.vals as *const u8 + (hdr.cap as usize << 3) + last);
        return Some(unpack_array_elem::<'a>(tag, val));
    }

    /// Insert or overwrite `key` in `obj`, growing and promoting to a hash index in this arena as needed.
    ///
    /// Updating an existing key writes in-place with zero allocation; adding a new key allocates a
    /// new immutable [`ArenaObjectShape`] so other objects sharing the previous shape stay unaffected.
    pub fn object_insert<'a>(self: &'a Self, obj: ArenaObject<'a>, key: str, val: ArenaValue<'a>) ArenaObject<'a> {
        let target = if obj.raw == null {
            self.new_object_with_capacity(4)
        } else {
            obj
        };
        let (vtag, vdata) = pack_entry_val(arena_val_to_raw(val));
        let hdr = unsafe &mut *(ptr::cast_mut(target.raw) as *mut ArenaObjectHeader);
        let old_shape = hdr.shape;
        let kp = key.ptr();
        let kn = key.len();
        let want_sig = arena_key_sig7(kp, kn);
        let mut len: usize = 0;

        if old_shape != null {
            let osh = unsafe &*old_shape;
            len = osh.len as usize;
            if let Some(idx) = shape_find_index(osh, kp, kn, want_sig) {
                unsafe *(hdr.vals + idx) = vdata;
                obj_set_tag(hdr, idx, vtag);
                return target;
            }
        }

        let st = unsafe &mut *self.state.get();
        let mut a = st.arena.allocator();
        let (kptr, ksig, _) = st.interner.intern(key, &mut a);

        let cap = hdr.cap as usize;
        if len == cap {
            let mut new_cap = if cap < 4 {
                4usize
            } else {
                cap.wrapping_mul(2)
            };
            if new_cap <= len {
                new_cap = len + 1;
            }
            let vals_bytes = switch arena_obj_vals_bytes(new_cap) {
                Some(vb) => vb,
                None => {
                    panic("ArenaObject: capacity overflow");
                },
            };
            let next_vals = (unsafe a.alloc(vals_bytes, alignof(u64))) as *mut u64;
            if len > 0 {
                unsafe ptr::copy_nonoverlapping(hdr.vals, next_vals, len);
                if new_cap > 16 {
                    let next_ext = unsafe (next_vals as *mut u8 + new_cap.wrapping_mul(8usize));
                    for j in 0..len {
                        unsafe *(next_ext + j) = obj_get_tag(hdr, j);
                    }
                }
            }
            hdr.vals = next_vals;
            hdr.cap = new_cap as u32;
        }

        unsafe *(hdr.vals + len) = vdata;
        obj_set_tag(hdr, len, vtag);
        hdr.shape = alloc_shape_append(&mut a, old_shape, len, kptr, ksig);
        return target;
    }

    /// Remove `key` from `obj` while preserving insertion order, returning the previous value.
    pub fn object_remove<'a>(self: &'a Self, obj: ArenaObject<'a>, key: str) Option<ArenaValue<'a>> {
        if obj.raw == null {
            return None;
        }
        let hdr = unsafe &mut *(ptr::cast_mut(obj.raw) as *mut ArenaObjectHeader);
        let old_shape = hdr.shape;
        if old_shape == null {
            return None;
        }
        let osh = unsafe &*old_shape;
        let len = osh.len as usize;
        let kp = key.ptr();
        let kn = key.len();
        let want_sig = arena_key_sig7(kp, kn);
        let found = switch shape_find_index(osh, kp, kn, want_sig) {
            Some(idx) => idx,
            None => {
                return None;
            },
        };
        let removed_val = unsafe *(hdr.vals + found);
        let removed_tag = obj_get_tag(hdr, found);
        let mut i = found;
        while i + 1 < len {
            let next_val = unsafe *(hdr.vals + i + 1);
            let next_tag = obj_get_tag(hdr, i + 1);
            unsafe *(hdr.vals + i) = next_val;
            obj_set_tag(hdr, i, next_tag);
            i += 1;
        }
        let st = unsafe &mut *self.state.get();
        let mut a = st.arena.allocator();
        hdr.shape = alloc_shape_remove(&mut a, osh, len, found);
        return Some(unpack_entry_arena::<'a>(removed_tag, removed_val));
    }

    /// Materialize a [`tape::TapeRef`] tree into this arena with key deduplication.
    pub fn from_tape<'a, 't>(self: &'a Self, r: tape::TapeRef<'t>) ArenaValue<'a> {
        return raw_to_arena_value::<'a>(self.from_tape_raw(r));
    }

    fn from_tape_raw<'t>(self: &Self, r: tape::TapeRef<'t>) RawArenaValue {
        let st = unsafe &mut *self.state.get();
        let mut a = st.arena.allocator();
        return alloc_raw_from_tape(r, &mut a, &mut st.interner);
    }

    fn parse_raw_with(self: &Self, parser: &mut tape::TapeParser, src: str) Result<RawArenaValue, tape::JsonError> {
        let root = parser.parse(src)?;
        return Ok(self.from_tape_raw(root));
    }

    fn parse_bytes_raw_with(self: &Self, parser: &mut tape::TapeParser, data: []u8) Result<
        RawArenaValue,
        tape::JsonError
    > {
        let root = parser.parse_bytes(data)?;
        return Ok(self.from_tape_raw(root));
    }

    /// Parse UTF-8 JSON `src` into this arena using a caller-supplied reusable [`tape::TapeParser`].
    pub fn parse_with<'a>(self: &'a Self, parser: &mut tape::TapeParser, src: str) Result<
        ArenaValue<'a>,
        tape::JsonError
    > {
        let raw = self.parse_raw_with(parser, src)?;
        return Ok(raw_to_arena_value::<'a>(raw));
    }

    /// Parse raw JSON bytes `data` (with SIMD UTF-8 validation) using a reusable [`tape::TapeParser`].
    pub fn parse_bytes_with<'a>(self: &'a Self, parser: &mut tape::TapeParser, data: []u8) Result<
        ArenaValue<'a>,
        tape::JsonError
    > {
        let raw = self.parse_bytes_raw_with(parser, data)?;
        return Ok(raw_to_arena_value::<'a>(raw));
    }

    /// Parse UTF-8 JSON `src` directly into this arena in a single pass.
    pub fn parse<'a>(self: &'a Self, src: str) Result<ArenaValue<'a>, tape::JsonError> {
        let st = unsafe &mut *self.state.get();
        let raw = parse_direct_into_state(st, src.ptr(), src.len())?;
        return Ok(raw_to_arena_value::<'a>(raw));
    }

    /// Parse raw JSON bytes `data` (with fused SIMD UTF-8 validation) directly into this arena.
    pub fn parse_bytes<'a>(self: &'a Self, data: []u8) Result<ArenaValue<'a>, tape::JsonError> {
        if unlikely(!utf8::validate_utf8(data)) {
            return Err(tape::JsonError::new(tape::JsonErrorKind::InvalidUtf8, 0));
        }
        let st = unsafe &mut *self.state.get();
        let raw = parse_direct_into_state(st, data.ptr, data.len)?;
        return Ok(raw_to_arena_value::<'a>(raw));
    }

    /// Rewind the arena and clear the key interner while retaining chunk and probe-table capacity.
    pub fn reset(self: &mut Self) {
        let st = unsafe &mut *self.state.get();
        st.interner.clear();
        st.arena.reset();
    }

    /// Number of unique object keys interned since construction or the last [`ValueArena::reset`].
    pub const fn interned_key_count(self: &Self) usize {
        return self.state.get_ref().interner.count;
    }

    /// Bytes handed out by the underlying bump arena since construction or the last reset.
    pub const fn bytes_used(self: &Self) usize {
        return self.state.get_ref().arena.bytes_used();
    }

    /// Total chunk bytes currently reserved by the underlying bump arena.
    pub const fn bytes_reserved(self: &Self) usize {
        return self.state.get_ref().arena.bytes_reserved();
    }

    fn release_interner_table(self: &mut Self) {
        let st = unsafe &mut *self.state.get();
        st.interner.release_table();
    }
}

extend ValueArena as Default {
    pub fn default() ValueArena {
        return ValueArena::new();
    }
}

/// Self-contained owned mutable JSON document backed by a contiguous [`ValueArena`] with interned
/// object keys and zero per-node heap allocations.
pub struct ArenaDoc {
    arena: ValueArena,
    root: UnsafeCell<RawArenaValue>,
}

// Safety: `ArenaDoc` uniquely owns its arena and root cell; never `Sync`.
unsafe extend ArenaDoc as Send {}

extend ArenaDoc {
    /// Parse UTF-8 JSON `src` directly into an owned key-interned [`ArenaDoc`].
    pub fn parse(src: str) Result<ArenaDoc, tape::JsonError> {
        let mut arena = ValueArena::new();
        let st = unsafe &mut *arena.state.get();
        let raw = parse_direct_into_state(st, src.ptr(), src.len())?;
        arena.release_interner_table();
        return Ok(ArenaDoc { arena: arena, root: UnsafeCell::<RawArenaValue>::new(raw) });
    }

    /// Parse raw JSON bytes `data` (with fused SIMD UTF-8 validation) directly into an owned [`ArenaDoc`].
    pub fn parse_bytes(data: []u8) Result<ArenaDoc, tape::JsonError> {
        if unlikely(!utf8::validate_utf8(data)) {
            return Err(tape::JsonError::new(tape::JsonErrorKind::InvalidUtf8, 0));
        }
        let mut arena = ValueArena::new();
        let st = unsafe &mut *arena.state.get();
        let raw = parse_direct_into_state(st, data.ptr, data.len)?;
        arena.release_interner_table();
        return Ok(ArenaDoc { arena: arena, root: UnsafeCell::<RawArenaValue>::new(raw) });
    }

    /// Parse all non-blank JSONL lines in `src` into one [`ArenaDoc`] whose root is an `ArenaArray`,
    /// sharing one bump arena, key interner, and object shape table across every record.
    pub fn parse_jsonl(src: str) Result<ArenaDoc, tape::JsonError> {
        let mut arena = ValueArena::new();
        let st = unsafe &mut *arena.state.get();
        let mut parser = DirectArenaParser::init(st, src.ptr(), src.len());
        let raw = parser.parse_jsonl_root()?;
        parser.release_slab_tail();
        arena.release_interner_table();
        return Ok(ArenaDoc { arena: arena, root: UnsafeCell::<RawArenaValue>::new(raw) });
    }

    // Parse a comma-separated sequence of JSON values (interior of a top-level array chunk) into an `ArenaDoc`.
    pub(package) fn parse_array_slice(src: str) Result<ArenaDoc, tape::JsonError> {
        let mut arena = ValueArena::new();
        let st = unsafe &mut *arena.state.get();
        let mut parser = DirectArenaParser::init(st, src.ptr(), src.len());
        let raw = parser.parse_array_slice_root()?;
        parser.release_slab_tail();
        arena.release_interner_table();
        return Ok(ArenaDoc { arena: arena, root: UnsafeCell::<RawArenaValue>::new(raw) });
    }

    /// Borrow the underlying [`ValueArena`] to allocate strings/containers or mutate nested nodes.
    @always_inline
    pub const fn arena(self: &Self) &ValueArena {
        return &self.arena;
    }

    /// Borrow the root [`ArenaValue`] of this document.
    @always_inline
    pub const fn root<'a>(self: &'a Self) ArenaValue<'a> {
        return raw_to_arena_value::<'a>(*self.root.get_ref());
    }

    /// Replace the root value of this document with an [`ArenaValue`] backed by `self.arena()`.
    @always_inline
    pub const fn set_root<'a>(self: &'a Self, val: ArenaValue<'a>) {
        unsafe *self.root.get() = arena_val_to_raw(val);
    }

    /// Overwrite element `index` of a root array in-place; returns `false` if not an array or OOB.
    pub const fn set_at<'a>(self: &'a Self, index: usize, val: ArenaValue<'a>) bool {
        return switch self.root() {
            Array(a) => self.arena.array_set(a, index, val),
            _ => false,
        };
    }

    /// Append `val` to a root array; returns `false` if root is not an array.
    pub fn push<'a>(self: &'a Self, val: ArenaValue<'a>) bool {
        return switch self.root() {
            Array(a) => {
                let updated = self.arena.array_push(a, val);
                unsafe *self.root.get() = Array(updated.raw);
                true
            },
            _ => false,
        };
    }

    /// Pop the last element of a root array; returns `None` if not an array or empty.
    pub const fn pop<'a>(self: &'a Self) Option<ArenaValue<'a>> {
        return switch self.root() {
            Array(a) => self.arena.array_pop(a),
            _ => None,
        };
    }

    /// Insert or overwrite `key` on a root object; returns `false` if root is not an object.
    pub fn insert<'a>(self: &'a Self, key: str, val: ArenaValue<'a>) bool {
        return switch self.root() {
            Object(o) => {
                let updated = self.arena.object_insert(o, key, val);
                unsafe *self.root.get() = Object(updated.raw);
                true
            },
            _ => false,
        };
    }

    /// Remove `key` from a root object, returning its previous value if present.
    pub fn remove<'a>(self: &'a Self, key: str) Option<ArenaValue<'a>> {
        return switch self.root() {
            Object(o) => self.arena.object_remove(o, key),
            _ => None,
        };
    }

    /// Total chunk bytes currently reserved by the backing arena.
    @always_inline
    pub const fn bytes_reserved(self: &Self) usize {
        return self.arena.bytes_reserved();
    }

    /// Number of unique object keys interned in this document.
    @always_inline
    pub const fn interned_key_count(self: &Self) usize {
        return self.arena.interned_key_count();
    }

    /// Arena bytes used by this document's values, strings, containers, and interned keys.
    @always_inline
    pub const fn bytes_used(self: &Self) usize {
        return self.arena.bytes_used();
    }

    @always_inline
    pub const fn kind(self: &Self) tape::JsonKind {
        return self.root().kind();
    }

    @always_inline
    pub const fn is_null(self: &Self) bool {
        return self.root().is_null();
    }

    @always_inline
    pub const fn as_bool(self: &Self) Option<bool> {
        return self.root().as_bool();
    }

    @always_inline
    pub const fn as_i64(self: &Self) Option<i64> {
        return self.root().as_i64();
    }

    @always_inline
    pub const fn as_u64(self: &Self) Option<u64> {
        return self.root().as_u64();
    }

    @always_inline
    pub const fn as_f64(self: &Self) Option<f64> {
        return self.root().as_f64();
    }

    @always_inline
    pub const fn as_str<'a>(self: &'a Self) Option<str<'a>> {
        return self.root().as_str();
    }

    @always_inline
    pub const fn as_array<'a>(self: &'a Self) Option<ArenaArray<'a>> {
        return self.root().as_array();
    }

    @always_inline
    pub const fn as_object<'a>(self: &'a Self) Option<ArenaObject<'a>> {
        return self.root().as_object();
    }

    @always_inline
    pub const fn get<'a>(self: &'a Self, key: str) Option<ArenaValue<'a>> {
        return self.root().get(key);
    }

    @always_inline
    pub const fn contains_key(self: &Self, key: str) bool {
        return self.root().contains_key(key);
    }

    @always_inline
    pub const fn at<'a>(self: &'a Self, index: usize) Option<ArenaValue<'a>> {
        return self.root().at(index);
    }

    @always_inline
    pub const fn len(self: &Self) usize {
        return self.root().len();
    }

    pub fn dump_into(self: &Self, out: &mut String) {
        self.root().dump_into(out);
    }

    pub fn dump_pretty_into(self: &Self, out: &mut String, indent: usize, level: usize) {
        self.root().dump_pretty_into(out, indent, level);
    }

    pub fn to_string(self: &Self) String {
        return self.root().to_string();
    }

    pub fn to_string_pretty(self: &Self, indent: usize) String {
        return self.root().to_string_pretty(indent);
    }

    pub fn to_value(self: &Self) Value {
        return self.root().to_value();
    }
}

/// Parse UTF-8 JSON `src` directly into an owned mutable key-interned [`ArenaDoc`].
pub fn parse_value_arena(src: str) Result<ArenaDoc, tape::JsonError> {
    return ArenaDoc::parse(src);
}

/// Parse raw bytes `data` (with fused SIMD UTF-8 validation) directly into an owned mutable [`ArenaDoc`].
pub fn parse_value_arena_bytes(data: []u8) Result<ArenaDoc, tape::JsonError> {
    return ArenaDoc::parse_bytes(data);
}
