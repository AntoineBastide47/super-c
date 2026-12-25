// Packed enum sequences storing each variant in its active byte width rather than `sizeof(E)`.
// `PackedEnums<E, A = Global>` packs values back-to-back in a single geometrically grown byte
// buffer from allocator `A`. Values are read sequentially (`for_each`, `iter`, `drain`) rather
// than by index or reference, because stored values are unaligned; `Send`/`Sync` match `E` and `A`.
import std::spec::seq as *;

extern "C" {
    fn memcpy(dst: *mut void, src: *const void, n: usize) *mut void;
}

const MIN_BYTES: usize = 64;

const fn release<T>(_: T) {}

/// Sequential container storing enum values in each active variant's packed byte size.
///
/// Complexity: `push` is amortized O(1); `for_each`, `iter`, `drain`, and `clear` are O(len).
///
/// ```superc
/// # import std::collections::packed as *;
/// # enum Msg { Ping, Data(u64, u64) }
/// # fn main() i32 {
/// let mut p = PackedEnums::<Msg>::new();
/// p.push(Msg::Ping);
/// p.push(Msg::Data(1, 2));
/// assert(p.len() == 2);
/// # return 0;
/// # }
/// ```
pub struct PackedEnums<E, A: Allocator = Global>
    invariant self.used <= self.cap && block(self.ptr).len() == self.cap as int && self.cap as int <= isize::MAX as int
    invariant self.ptr == null && self.cap == 0 || A::owns(self.ptr, self.cap, alignof(E))
{
    @owned
    ptr: *mut u8,
    used: usize,
    cap: usize,
    count: usize,
    alloc: A,
}

// Safety: `PackedEnums` owns its stored enum values and allocator exclusively.
unsafe extend<E: Send, A: Allocator + Send> PackedEnums<E, A> as Send {}

// Safety: shared references only read immutable packed bytes via aligned copies.
unsafe extend<E: Sync, A: Allocator + Sync> PackedEnums<E, A> as Sync {}

/// Return the serialized byte length (tag plus active variant payload) of enum value `e`.
pub const fn packed_size<E>(e: &E) usize {
    inline for v in variants(e) {
        if v.is_active {
            return v.size;
        }
    }
    return sizeof(E);
}

extend<E, A: Allocator> PackedEnums<E, A> {
    /// Create an empty packed sequence backed by allocator `alloc`.
    pub const fn new_in(alloc: A) PackedEnums<E, A>
        ensures |r| r.len() == 0 && r.byte_len() == 0
        panics if false
    {
        static_assert(type_info::<E>().kind == TypeTag::Enum, "a PackedEnums holds the values of an enum");
        return PackedEnums::<E, A> { ptr: null, used: 0, cap: 0, count: 0, alloc: alloc };
    }

    /// Return the number of stored enum values.
    pub const fn len(self: &PackedEnums<E, A>) usize
        ensures |r| r == self.count
        panics if false
    {
        return self.count;
    }

    /// Return `true` when no values are stored.
    pub const fn is_empty(self: &PackedEnums<E, A>) bool
        ensures |r| r == (self.count == 0)
        panics if false
    {
        return self.count == 0;
    }

    /// Return the total packed bytes currently occupied by stored values.
    pub const fn byte_len(self: &PackedEnums<E, A>) usize
        ensures |r| r == self.used
        panics if false
    {
        return self.used;
    }

    /// Append `v` using only `packed_size(&v)` bytes, growing the buffer geometrically as needed.
    ///
    /// Panics: element count overflows `usize::MAX` or byte length exceeds `isize::MAX`.
    /// Complexity: amortized O(1).
    pub fn push(self: &mut PackedEnums<E, A>, v: E)
        panics if self.count == usize::MAX || self.used as int + packed_size(&v) as int > isize::MAX as int
        ensures self.count as int == old(self.count) as int + 1 && self.used as int == old(self.used) as int + old(packed_size(
            &v,
        )) as int
    {
        if self.count == usize::MAX {
            panic("PackedEnums: count overflow");
        }
        let n = packed_size(&v);
        if n > self.cap - self.used {
            self.grow(n);
        }
        unsafe memcpy(self.ptr + self.used, (&v) as *const E, n);
        self.used += n;
        self.count += 1;
        forget(v);
    }

    /// Invokes `f` on an aligned local copy of each stored value in insertion order.
    ///
    /// Complexity: O(len).
    pub fn for_each<F: fn(&E)>(self: &PackedEnums<E, A>, f: F)
        panics if true
    {
        let mut off: usize = 0;
        for _ in 0..self.count
            invariant off <= self.used
        {
            let (v, n) = unsafe self.read_at_in(off, self.used);
            f(&v);
            forget(v);
            off += n.min(self.used - off);
        }
    }

    /// Move every stored value out in insertion order into `f`, leaving the sequence empty.
    ///
    /// Complexity: O(len).
    pub fn drain<F: fn(E)>(self: &mut PackedEnums<E, A>, f: F)
        ensures self.len() == 0 && self.byte_len() == 0
        panics if true
    {
        let mut off: usize = 0;
        let used0 = self.used;
        let n0 = self.count;
        self.used = 0;
        self.count = 0;
        for _ in 0..n0
            invariant off <= used0 && used0 <= self.cap && self.used == 0 && self.count == 0
        {
            let (v, n) = unsafe self.read_at_in(off, used0);
            off += n.min(used0 - off);
            f(v);
        }
    }

    /// Drop every stored value and reset the sequence to empty, retaining allocated capacity.
    ///
    /// Complexity: O(len).
    pub fn clear(self: &mut PackedEnums<E, A>)
        ensures self.len() == 0 && self.byte_len() == 0
        panics if true
    {
        let mut off: usize = 0;
        let used0 = self.used;
        let n0 = self.count;
        self.used = 0;
        self.count = 0;
        for _ in 0..n0
            invariant off <= used0 && used0 <= self.cap && self.used == 0 && self.count == 0
        {
            let (v, n) = unsafe self.read_at_in(off, used0);
            off += n.min(used0 - off);
            release(v);
        }
    }

    unsafe fn read_at_in(self: &PackedEnums<E, A>, off: usize, end: usize) (E, usize)
        requires off <= end && end <= self.cap
        panics if false
    {
        let mut v = zeroed::<E>();
        let n = (end - off).min(sizeof(E));
        if n > 0 {
            memcpy((&mut v) as *mut E, self.ptr + off, n);
        }
        let k = packed_size(&v);
        return (v, k);
    }

    @noinline
    fn grow(self: &mut PackedEnums<E, A>, n: usize)
        panics if self.used as int + n as int > isize::MAX as int
        ensures self.used == old(self.used) && self.count == old(self.count) && self.used as int + n as int <= self.cap as int
    {
        if n > isize::MAX as usize - self.used {
            panic("PackedEnums: capacity overflow");
        }
        let mut cap = self.cap.max(MIN_BYTES / 2);
        if cap > isize::MAX as usize / 2 {
            cap = isize::MAX as usize;
        } else {
            cap = cap * 2;
        }
        if cap < self.used + n {
            cap = self.used + n;
        }
        self.ptr = (unsafe self.alloc.realloc(self.ptr, self.cap, cap, alignof(E))) as *mut u8;
        self.cap = cap;
    }
}

extend<E, A: Allocator + Default> PackedEnums<E, A> {
    /// Create an empty packed sequence using the default allocator.
    pub const fn new() PackedEnums<E, A>
        ensures |r| r.len() == 0 && r.byte_len() == 0
        panics if false
    {
        return PackedEnums::<E, A>::new_in(A::default());
    }
}

extend<E: Copy, A: Allocator> PackedEnums<E, A> {
    /// Return a by-value iterator copying each `Copy` enum value in insertion order.
    pub const fn iter(self: &PackedEnums<E, A>) PackedIter<E, A>
        ensures |r| r.rem == self.count && r.off == 0
        panics if false
    {
        return PackedIter::<E, A> { s: self, off: 0, rem: self.count };
    }
}

/// By-value iterator over a [`PackedEnums`] sequence of `Copy` enum values.
pub struct PackedIter<'a, E, A: Allocator>
    invariant self.off <= self.s.used
{
    s: &'a PackedEnums<E, A>,
    off: usize,
    rem: usize,
}

extend<'a, E: Copy, A: Allocator> PackedIter<'a, E, A> as Iterator<E> {
    pub fn next(self: &mut PackedIter<'a, E, A>) Option<E>
        ensures |r| r.is_some() == old(self.rem) > 0
        ensures self.rem == if old(self.rem) > 0 {
            old(self.rem) - 1
        } else {
            0
        }
        panics if false
    {
        if self.rem == 0 {
            return None;
        }
        let (v, n) = unsafe self.s.read_at_in(self.off, self.s.used);
        self.off += n.min(self.s.used - self.off);
        self.rem -= 1;
        return Some(v);
    }

    pub const fn size_hint(self: &PackedIter<'a, E, A>) (usize, Option<usize>)
        ensures |r| r.0 == self.rem && r.1 == Some(self.rem)
        panics if false
    {
        return (self.rem, Option::<usize>::Some(self.rem));
    }
}

extend<E, A: Allocator> PackedEnums<E, A> as Free {
    pub fn free(self: &mut PackedEnums<E, A>) {
        self.clear();
        if self.cap > 0 {
            unsafe self.alloc.dealloc(self.ptr, self.cap, alignof(E));
        }
        self.ptr = null;
        self.cap = 0;
    }
}
