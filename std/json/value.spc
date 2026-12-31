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

    /// Serialize `self` as compact RFC 8259 JSON into `out`.
    pub fn dump_into(self: &Self, out: &mut String) {
        switch self {
            Null => out.push_str("null"),
            Bool(true) => out.push_str("true"),
            Bool(false) => out.push_str("false"),
            Int(v) => jnum::format_i64_into(*v, out),
            Uint(u) => jnum::format_u64_into(*u, out),
            Float(f) => jnum::format_f64_into(*f, out),
            Str(s) => s1::write_escaped_str(s.as_str(), out),
            Array(a) => {
                out.push_byte(b'[');
                let arr = &**a;
                for i in 0..arr.len() {
                    if i > 0 {
                        out.push_byte(b',');
                    }
                    arr[i].dump_into(out);
                }
                out.push_byte(b']');
            },
            Object(m) => {
                out.push_byte(b'{');
                let mut first = true;
                let mut it = (**m).iter();
                while let Some((k, v)) = it.next() {
                    if !first {
                        out.push_byte(b',');
                    }
                    first = false;
                    s1::write_escaped_str(k.as_str(), out);
                    out.push_byte(b':');
                    v.dump_into(out);
                }
                out.push_byte(b'}');
            },
        }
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

/// Parse UTF-8 JSON `src` into an owned `SmallMap`-backed [`Value`] using the SIMD Stage 1 + Tape parser.
pub fn parse_value(src: str) Result<Value, tape::JsonError> {
    let mut p = tape::TapeParser::new();
    let root = p.parse(src)?;
    return Ok(Value::from_tape(root));
}

/// Parse raw bytes `data` (with fused SIMD UTF-8 validation) into an owned [`Value`].
pub fn parse_value_bytes(data: []u8) Result<Value, tape::JsonError> {
    let mut p = tape::TapeParser::new();
    let root = p.parse_bytes(data)?;
    return Ok(Value::from_tape(root));
}

// ============================================================================
// Arena-backed, key-interned JSON DOM
// ============================================================================

const ARENA_OBJ_HASH_THRESHOLD: usize = 16;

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
    let elems_off = arena_align_up(sizeof(ArenaArrayHeader), alignof(RawArenaValue));
    if n > (isize::MAX as usize - elems_off) / sizeof(RawArenaValue) {
        return None;
    }
    return Some((elems_off, elems_off + n * sizeof(RawArenaValue)));
}

@derive(Copy)
struct ArenaObjectLayout {
    entries_off: usize,
    hash_cap: usize,
    hmask: usize,
    buckets_off: usize,
    total: usize,
    use_hash: bool,
}

const fn arena_object_layout(n: usize) Option<ArenaObjectLayout>
    ensures |r| switch r {
        Some(lay) => lay.entries_off >= sizeof(ArenaObjectHeader) && lay.total >= lay.entries_off && lay.total <= isize::MAX as usize && (!lay.use_hash || lay.hash_cap >= 16 && (lay.hash_cap & lay.hash_cap - 1) == 0 && lay.hmask == lay.hash_cap - 1),
        None => true,
    }
{
    let entries_off = arena_align_up(sizeof(ArenaObjectHeader), alignof(RawArenaEntry));
    if n > (isize::MAX as usize - entries_off) / sizeof(RawArenaEntry) {
        return None;
    }
    let after_entries = entries_off + n * sizeof(RawArenaEntry);
    let use_hash = n > ARENA_OBJ_HASH_THRESHOLD;
    if !use_hash {
        return Some(
            ArenaObjectLayout {
                entries_off: entries_off,
                hash_cap: 0,
                hmask: 0,
                buckets_off: 0,
                total: after_entries,
                use_hash: false,
            },
        );
    }
    if n > 0x3FFF_FFFFusize || n * 2 > isize::MAX as usize {
        return None;
    }
    let hash_cap = arena_next_pow2(n * 2);
    let hmask = hash_cap - 1;
    if hash_cap > (isize::MAX as usize - after_entries) / sizeof(u32) {
        return None;
    }
    let total = after_entries + hash_cap * sizeof(u32);
    return Some(
        ArenaObjectLayout {
            entries_off: entries_off,
            hash_cap: hash_cap,
            hmask: hmask,
            buckets_off: after_entries,
            total: total,
            use_hash: true,
        },
    );
}

unsafe const fn arena_object_hash_insert(
    buckets: *mut u32,
    entries: *mut RawArenaEntry,
    hash_cap: usize,
    hmask: usize,
    kptr: *const u8,
    khash: u64,
    val: RawArenaValue,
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
            *(entries + *actual_len) = RawArenaEntry { key: kptr, val: val };
            *actual_len += 1;
            *(buckets + b) = (*actual_len) as u32;
            return;
        }
        let existing_idx = (slot - 1u32) as usize;
        if (*(entries + existing_idx)).key == kptr {
            *(entries + existing_idx) = RawArenaEntry { key: kptr, val: val };
            return;
        }
        b = b.wrapping_add(1) & hmask;
        step += 1;
    }
}

@always_inline
const fn arena_hash_str(s: str) u64 {
    let mut h = DefaultHasher::new();
    s.hash_into(&mut h);
    return h.finish();
}

@always_inline
const fn read_arena_str_raw<'a>(raw: *const u8) str<'a> {
    if raw == null {
        return "";
    }
    let n = (unsafe ptr::read_unaligned::<u32>(raw)) as usize;
    return unsafe str::from_raw(raw + 4, n);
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

@derive(Copy)
struct RawArenaEntry {
    key: *const u8,
    val: RawArenaValue,
}

@derive(Copy)
struct ArenaArrayHeader {
    len: usize,
}

@derive(Copy)
struct ArenaObjectHeader {
    len: u32,
    hash_mask: u32,
    buckets_off: usize,
}

@derive(Copy)
struct KeySlot {
    ptr: *const u8,
    hash: u64,
}

struct KeyInterner {
    slots: Vector<KeySlot>,
    count: usize,
    has_empty: bool,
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
        let mut next = Vector::<KeySlot>::with_capacity(new_cap);
        let mut init_i: usize = 0;
        while init_i < new_cap
            invariant init_i <= new_cap && next.view().len() == init_i as int
            decreases new_cap - init_i
        {
            next.push(KeySlot { ptr: null, hash: 0u64 });
            init_i += 1;
        }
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

    fn intern<'a>(self: &mut Self, key: str, a: &mut arena::ArenaAlloc<'a, Global>) (*const u8, u64) {
        let h = arena_hash_str(key);
        if key.len() == 0 {
            if !self.has_empty {
                self.has_empty = true;
                self.count = self.count.wrapping_add(1);
            }
            return null, h;
        }
        if self.slots.is_empty() {
            self.grow_to(32);
        } else {
            let non_empty = self.count - if self.has_empty {
                1usize
            } else {
                0usize
            };
            let cur_cap = self.slots.len();
            if non_empty >= cur_cap - cur_cap / 4 {
                assert(cur_cap >= 32 && (cur_cap & cur_cap - 1) == 0, "KeyInterner: invalid table capacity");
                assert(cur_cap <= isize::MAX as usize / sizeof(KeySlot) / 2, "KeyInterner: capacity overflow");
                self.grow_to(cur_cap + cur_cap);
            }
        }
        let cap = self.slots.len();
        let mask = cap - 1;
        let mut idx = h as usize & mask;
        for _ in 0..cap {
            let slot = self.slots[idx];
            if slot.ptr == null {
                let p = alloc_arena_str_raw(a, key);
                self.slots[idx] = KeySlot { ptr: p, hash: h };
                self.count = self.count.wrapping_add(1);
                return p, h;
            }
            if slot.hash == h && read_arena_str_raw(slot.ptr) == key {
                return slot.ptr, h;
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
            self.slots[i] = KeySlot { ptr: null, hash: 0u64 };
            i += 1;
        }
        self.count = 0;
        self.has_empty = false;
    }

    // Frees the probe table once an immutable `ArenaDoc` finishes parsing while keeping `count`.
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
        return unsafe (*(self.raw as *const ArenaArrayHeader)).len;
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
        let n = unsafe (*(self.raw as *const ArenaArrayHeader)).len;
        if index >= n {
            return None;
        }
        let elems_off = arena_align_up(sizeof(ArenaArrayHeader), alignof(RawArenaValue));
        let elems = (unsafe (self.raw + elems_off)) as *const RawArenaValue;
        return Some(raw_to_arena_value::<'a>(unsafe *(elems + index)));
    }

    @always_inline
    pub const fn iter(self: Self) ArenaArrayIter<'a> {
        if self.raw == null {
            return ArenaArrayIter::<'a> { elems: null, idx: 0, len: 0 };
        }
        let n = unsafe (*(self.raw as *const ArenaArrayHeader)).len;
        let elems_off = arena_align_up(sizeof(ArenaArrayHeader), alignof(RawArenaValue));
        let elems = (unsafe (self.raw + elems_off)) as *const RawArenaValue;
        return ArenaArrayIter::<'a> { elems: elems, idx: 0, len: n };
    }
}

/// Iterator yielding [`ArenaValue`] elements of an [`ArenaArray`].
pub struct ArenaArrayIter<'a>
    invariant self.idx <= self.len
{
    elems: *const RawArenaValue,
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
        return Some(raw_to_arena_value::<'a>(unsafe *(self.elems + i)));
    }

    pub fn size_hint(self: &Self) (usize, Option<usize>) {
        let rem = self.len - self.idx;
        return rem, Some(rem);
    }
}

/// Borrowed handle to a contiguous JSON object allocated inside a [`ValueArena`].
///
/// Stores entries contiguously in insertion order (`<= 16` scanned inline, `> 16` indexed by an
/// in-arena open-addressed hash table for O(1) lookup).
@derive(Copy)
pub struct ArenaObject<'a> {
    raw: *const u8,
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
        return (unsafe (*(self.raw as *const ArenaObjectHeader)).len) as usize;
    }

    @always_inline
    pub const fn is_empty(self: Self) bool {
        return self.len() == 0;
    }

    /// Look up `key` without allocating.
    pub const fn get(self: Self, key: str) Option<ArenaValue<'a>> {
        if self.raw == null {
            return None;
        }
        let hdr = unsafe *(self.raw as *const ArenaObjectHeader);
        let n = hdr.len as usize;
        let entries_off = arena_align_up(sizeof(ArenaObjectHeader), alignof(RawArenaEntry));
        let entries = (unsafe (self.raw + entries_off)) as *const RawArenaEntry;
        if hdr.hash_mask == 0u32 {
            for i in 0..n {
                let ent = unsafe *(entries + i);
                if read_arena_str_raw(ent.key) == key {
                    return Some(raw_to_arena_value::<'a>(ent.val));
                }
            }
            return None;
        }
        let buckets = (unsafe (self.raw + hdr.buckets_off)) as *const u32;
        let hmask = hdr.hash_mask as usize;
        let h = arena_hash_str(key);
        let mut b = h as usize & hmask;
        let mut step: usize = 0;
        loop
            invariant b <= hmask && step <= hmask
            decreases hmask - step
        {
            let slot = unsafe *(buckets + b);
            if slot == 0u32 {
                return None;
            }
            let ent = unsafe *(entries + (slot - 1u32) as usize);
            if read_arena_str_raw(ent.key) == key {
                return Some(raw_to_arena_value::<'a>(ent.val));
            }
            if step == hmask {
                break;
            }
            b = b.wrapping_add(1) & hmask;
            step += 1;
        }
        return None;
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
        let n = (unsafe (*(self.raw as *const ArenaObjectHeader)).len) as usize;
        if index >= n {
            return None;
        }
        let entries_off = arena_align_up(sizeof(ArenaObjectHeader), alignof(RawArenaEntry));
        let entries = (unsafe (self.raw + entries_off)) as *const RawArenaEntry;
        let ent = unsafe *(entries + index);
        return Some((ArenaStr::<'a> { raw: ent.key }, raw_to_arena_value::<'a>(ent.val)));
    }

    @always_inline
    pub const fn iter(self: Self) ArenaObjectIter<'a> {
        if self.raw == null {
            return ArenaObjectIter::<'a> { entries: null, idx: 0, len: 0 };
        }
        let n = (unsafe (*(self.raw as *const ArenaObjectHeader)).len) as usize;
        let entries_off = arena_align_up(sizeof(ArenaObjectHeader), alignof(RawArenaEntry));
        let entries = (unsafe (self.raw + entries_off)) as *const RawArenaEntry;
        return ArenaObjectIter::<'a> { entries: entries, idx: 0, len: n };
    }
}

/// Iterator yielding `(str, ArenaValue)` pairs of an [`ArenaObject`] in insertion order.
pub struct ArenaObjectIter<'a>
    invariant self.idx <= self.len
{
    entries: *const RawArenaEntry,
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
        let ent = unsafe *(self.entries + i);
        return Some((read_arena_str_raw(ent.key), raw_to_arena_value::<'a>(ent.val)));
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

    pub const fn is_null(self: Self) bool {
        return switch self {
            Null => true,
            _ => false,
        };
    }

    pub const fn as_bool(self: Self) Option<bool> {
        return switch self {
            Bool(b) => Some(b),
            _ => None,
        };
    }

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

    pub const fn as_f64(self: Self) Option<f64> {
        return switch self {
            Float(f) => Some(f),
            Int(v) => Some(v as f64),
            Uint(u) => Some(u as f64),
            _ => None,
        };
    }

    pub const fn as_str(self: Self) Option<str<'a>> {
        return switch self {
            Str(s) => Some(s.as_str()),
            _ => None,
        };
    }

    pub const fn as_arena_str(self: Self) Option<ArenaStr<'a>> {
        return switch self {
            Str(s) => Some(s),
            _ => None,
        };
    }

    pub const fn as_array(self: Self) Option<ArenaArray<'a>> {
        return switch self {
            Array(a) => Some(a),
            _ => None,
        };
    }

    pub const fn as_object(self: Self) Option<ArenaObject<'a>> {
        return switch self {
            Object(m) => Some(m),
            _ => None,
        };
    }

    /// Look up `key` on a JSON object without allocating.
    pub const fn get(self: Self, key: str) Option<ArenaValue<'a>> {
        return switch self {
            Object(m) => m.get(key),
            _ => None,
        };
    }

    /// Return `true` if `self` is an object containing `key`.
    pub const fn contains_key(self: Self, key: str) bool {
        return switch self {
            Object(m) => m.contains_key(key),
            _ => false,
        };
    }

    /// Index an array value safely.
    pub const fn at(self: Self, index: usize) Option<ArenaValue<'a>> {
        return switch self {
            Array(a) => a.at(index),
            _ => None,
        };
    }

    /// Number of elements in an array or entries in an object (`0` for scalars).
    pub const fn len(self: Self) usize {
        return switch self {
            Array(a) => a.len(),
            Object(m) => m.len(),
            _ => 0,
        };
    }

    /// Serialize `self` as compact RFC 8259 JSON into `out`.
    pub fn dump_into(self: Self, out: &mut String) {
        switch self {
            Null => out.push_str("null"),
            Bool(true) => out.push_str("true"),
            Bool(false) => out.push_str("false"),
            Int(v) => jnum::format_i64_into(v, out),
            Uint(u) => jnum::format_u64_into(u, out),
            Float(f) => jnum::format_f64_into(f, out),
            Str(s) => s1::write_escaped_str(s.as_str(), out),
            Array(a) => {
                out.push_byte(b'[');
                let mut it = a.iter();
                let mut first = true;
                while let Some(elem) = it.next() {
                    if !first {
                        out.push_byte(b',');
                    }
                    first = false;
                    elem.dump_into(out);
                }
                out.push_byte(b']');
            },
            Object(m) => {
                out.push_byte(b'{');
                let mut it = m.iter();
                let mut first = true;
                while let Some((k, v)) = it.next() {
                    if !first {
                        out.push_byte(b',');
                    }
                    first = false;
                    s1::write_escaped_str(k, out);
                    out.push_byte(b':');
                    v.dump_into(out);
                }
                out.push_byte(b'}');
            },
        }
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
            let base = (unsafe a.alloc(total, alignof(RawArenaValue))) as *mut u8;
            unsafe *(base as *mut ArenaArrayHeader) = ArenaArrayHeader { len: n };
            let elems = (unsafe (base + elems_off)) as *mut RawArenaValue;
            let mut it = arr.iter();
            let mut i: usize = 0;
            while let Some(elem) = it.next() {
                unsafe *(elems + i) = alloc_raw_from_tape(elem, a, interner);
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
            let lay = switch arena_object_layout(n) {
                Some(l) => l,
                None => {
                    panic("ArenaObject: capacity overflow");
                },
            };
            let base = (unsafe a.alloc(lay.total, alignof(RawArenaEntry))) as *mut u8;
            let entries = (unsafe (base + lay.entries_off)) as *mut RawArenaEntry;
            let mut actual_len: usize = 0;
            if lay.use_hash {
                let buckets = (unsafe (base + lay.buckets_off)) as *mut u32;
                unsafe memset(buckets, 0, lay.hash_cap * sizeof(u32));
                let mut it = obj.iter();
                while let Some((k, v)) = it.next() {
                    let (kptr, khash) = interner.intern(k, a);
                    let val = alloc_raw_from_tape(v, a, interner);
                    if actual_len < lay.hash_cap && actual_len < 0xFFFF_FFFFusize {
                        unsafe arena_object_hash_insert(
                            buckets,
                            entries,
                            lay.hash_cap,
                            lay.hmask,
                            kptr,
                            khash,
                            val,
                            &mut actual_len,
                        );
                    }
                }
            } else {
                let mut it = obj.iter();
                while let Some((k, v)) = it.next() {
                    let (kptr, _) = interner.intern(k, a);
                    let val = alloc_raw_from_tape(v, a, interner);
                    let mut replaced = false;
                    for j in 0..actual_len {
                        if (unsafe *(entries + j)).key == kptr {
                            unsafe *(entries + j) = RawArenaEntry { key: kptr, val: val };
                            replaced = true;
                            break;
                        }
                    }
                    if !replaced {
                        unsafe *(entries + actual_len) = RawArenaEntry { key: kptr, val: val };
                        actual_len += 1;
                    }
                }
            }
            unsafe *(base as *mut ArenaObjectHeader) = ArenaObjectHeader {
                len: actual_len as u32,
                hash_mask: lay.hmask as u32,
                buckets_off: lay.buckets_off,
            };
            Object(base)
        },
    };
}

struct ValueArenaState {
    arena: arena::Arena<'static, Global>,
    interner: KeyInterner,
}

/// Contiguous bump arena with key interning for zero-per-node-allocation [`ArenaValue`] trees.
///
/// Repeated object keys across one or many documents are deduplicated into a single arena copy via
/// an internal hash table, and array/object backing storage is bump-allocated out of arena chunks
/// (released with one `free` per chunk on drop).
pub struct ValueArena {
    // Single-threaded interior mutability (Send, never Sync) lets callers parse multiple documents
    // into one arena concurrently without violating borrow exclusivity; `reset` requires `&mut Self`.
    state: UnsafeCell<ValueArenaState>,
}

// Safety: `ValueArena` uniquely owns its chunks and key table; it is never `Sync`.
unsafe extend ValueArena as Send {}

extend ValueArena {
    /// Create an empty [`ValueArena`] without allocating until the first string, key, or container.
    pub fn new() ValueArena {
        let st = ValueArenaState { arena: arena::Arena::<Global>::new(), interner: KeyInterner::new() };
        return ValueArena { state: UnsafeCell::<ValueArenaState>::new(st) };
    }

    /// Intern `key` inside this arena, returning its canonical [`ArenaStr`] handle.
    pub fn intern_key<'a>(self: &'a Self, key: str) ArenaStr<'a> {
        let st = unsafe &mut *self.state.get();
        let mut a = st.arena.allocator();
        let (p, _) = st.interner.intern(key, &mut a);
        return ArenaStr::<'a> { raw: p };
    }

    /// Copy UTF-8 `s` into this arena (empty string allocates 0 bytes).
    pub fn alloc_str<'a>(self: &'a Self, s: str) ArenaStr<'a> {
        let st = unsafe &mut *self.state.get();
        let mut a = st.arena.allocator();
        return ArenaStr::<'a> { raw: alloc_arena_str_raw(&mut a, s) };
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

    /// Parse UTF-8 JSON `src` into this arena.
    pub fn parse<'a>(self: &'a Self, src: str) Result<ArenaValue<'a>, tape::JsonError> {
        let mut p = tape::TapeParser::new();
        return self.parse_with(&mut p, src);
    }

    /// Parse raw JSON bytes `data` (with fused SIMD UTF-8 validation) into this arena.
    pub fn parse_bytes<'a>(self: &'a Self, data: []u8) Result<ArenaValue<'a>, tape::JsonError> {
        let mut p = tape::TapeParser::new();
        return self.parse_bytes_with(&mut p, data);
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

/// Self-contained owned JSON document backed by a contiguous [`ValueArena`] with interned object
/// keys and zero per-node heap allocations.
pub struct ArenaDoc {
    arena: ValueArena,
    root: RawArenaValue,
}

extend ArenaDoc {
    /// Parse UTF-8 JSON `src` into an owned key-interned [`ArenaDoc`].
    pub fn parse(src: str) Result<ArenaDoc, tape::JsonError> {
        let mut arena = ValueArena::new();
        let mut p = tape::TapeParser::new();
        let raw = arena.parse_raw_with(&mut p, src)?;
        arena.release_interner_table();
        return Ok(ArenaDoc { arena: arena, root: raw });
    }

    /// Parse raw JSON bytes `data` (with fused SIMD UTF-8 validation) into an owned [`ArenaDoc`].
    pub fn parse_bytes(data: []u8) Result<ArenaDoc, tape::JsonError> {
        let mut arena = ValueArena::new();
        let mut p = tape::TapeParser::new();
        let raw = arena.parse_bytes_raw_with(&mut p, data)?;
        arena.release_interner_table();
        return Ok(ArenaDoc { arena: arena, root: raw });
    }

    /// Borrow the root [`ArenaValue`] of this document.
    @always_inline
    pub const fn root<'a>(self: &'a Self) ArenaValue<'a> {
        return raw_to_arena_value::<'a>(self.root);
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

/// Parse UTF-8 JSON `src` into an owned key-interned [`ArenaDoc`] backed by a contiguous [`ValueArena`].
pub fn parse_value_arena(src: str) Result<ArenaDoc, tape::JsonError> {
    return ArenaDoc::parse(src);
}

/// Parse raw bytes `data` (with fused SIMD UTF-8 validation) into an owned [`ArenaDoc`].
pub fn parse_value_arena_bytes(data: []u8) Result<ArenaDoc, tape::JsonError> {
    return ArenaDoc::parse_bytes(data);
}
