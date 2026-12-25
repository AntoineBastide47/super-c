// Pointer-stable unordered container (`Hive<T, A = Global>`) modeled after C++26 `std::hive`.
// Elements live in fixed blocks from allocator `A` and never move in memory, so `HiveHandle<T>`
// stays valid until removal. Removed slots join a per-block free list and a jump-counting skipfield
// (1-byte entries for `Slot<T>` <= 10B, else 2-byte) giving O(1) insert, remove, and iteration step.
extern "C" {
    fn memset(dst: *mut void, value: i32, n: usize) *mut void;
}

const NONE: usize = 0xFFFF;
const MIN_CAP: usize = 8;
const MIN_SLOT_BYTES: usize = 256;
const MAX_CAP_NARROW: usize = 255;
const MAX_CAP_WIDE: usize = 8192;

// Single element storage slot inside a `Block`: holds a live `T` when occupied, or
// `[prev_free, next_free]` block-local u16 indices (`NONE = 0xFFFF` sentinel) when erased.
union Slot<T> {
    val: T,
    link: [u16; 2], // intrusive doubly-linked per-block free list pointers (`[prev, next]`)
}

// Header of a contiguous hive block allocation followed inline by `Slot<T>[cap]` and a
// jump-counting skipfield (`cap` entries of u8 or u16 depending on `sizeof(Slot<T>)`).
// Linked both in the doubly-linked all-blocks chain (`next`/`prev`) and the erased-blocks list.
struct Block<T, A: Allocator>
    invariant self.next == null || A::owns(
        self.next,
        Block::<T, A>::bytes(self.next_cap as usize),
        Block::<T, A>::align(),
    )
{
    next: *mut Block<T, A>,
    prev: *mut Block<T, A>,
    erased_next: *mut Block<T, A>, // next block with at least one erased slot available for reuse
    erased_prev: *mut Block<T, A>,
    cap: u16, // total slot count in this block
    len: u16, // live element count in this block
    free_head: u16, // head slot index of the per-block erased free list, or `NONE` (0xFFFF)
    next_cap: u16, // capacity of `next` block, recorded here so `Drop` knows its byte size
}

/// Pointer-stable block-allocated container whose elements never relocate after insertion.
///
/// Complexity: `insert`, `get`, `get_mut`, `remove`, and iterator steps are O(1); `clear`,
/// `retain`, and full iteration are O(len).
///
/// ```superc
/// # import std::collections::hive as *;
/// # fn main() i32 {
/// let mut h = Hive::<i32>::new();
/// let a = h.insert(10);
/// let b = h.insert(20);
/// assert(unsafe *h.get(a) == 10);
/// assert(unsafe h.remove(b) == 20);
/// assert(h.len() == 1);
/// # return 0;
/// # }
/// ```
pub struct Hive<T, A: Allocator = Global>
    invariant self.head == null || A::owns(
        self.head,
        Block::<T, A>::bytes(self.head_cap as usize),
        Block::<T, A>::align(),
    )
    invariant self.reserved == null || A::owns(
        self.reserved,
        Block::<T, A>::bytes(self.reserved_cap as usize),
        Block::<T, A>::align(),
    )
    invariant self.len <= self.active_cap
    invariant self.active_cap as int + self.reserved_slots as int <= usize::MAX as int
    invariant self.head == null == (self.active_cap == 0)
    invariant self.head == null == (self.tail == null)
    invariant self.reserved == null == (self.reserved_slots == 0)
    invariant self.len == 0 ==> self.active_cap == 0
{
    head: *mut Block<T, A>,
    tail: *mut Block<T, A>,
    tail_used: usize,
    erased: *mut Block<T, A>,
    reserved: *mut Block<T, A>,
    len: usize,
    active_cap: usize,
    reserved_slots: usize,
    head_cap: u16,
    reserved_cap: u16,
    alloc: A,
}

// Safety: `Hive` owns its blocks, live elements, and allocator exclusively.
unsafe extend<T: Send, A: Allocator + Send> Hive<T, A> as Send {}

// Safety: shared references never mutate block links, skipfields, or stored elements.
unsafe extend<T: Sync, A: Allocator + Sync> Hive<T, A> as Sync {}

/// Opaque copyable handle identifying a live element slot in a [`Hive`].
///
/// Note: stays valid across all other insertions and removals until its own element is removed
/// or the hive is cleared or dropped.
@derive(Copy)
pub struct HiveHandle<T> {
    slot: *mut Slot<T>,
    block: *mut void,
}

// Block-walking iteration cursor shared by `HiveIter` and `HiveIterMut`.
// Advances over contiguous erased runs in O(1) by adding `skip[i]` to slot index `i`.
struct Cursor<T, A: Allocator>
    invariant self.i <= self.cap && self.cap <= 65535
{
    block: *mut Block<T, A>, // current block, or null when exhausted
    slots: *mut Slot<T>, // cached base pointer to `block`'s inline slot array
    skip: *const u8, // cached base pointer to `block`'s inline skipfield
    cap: usize, // slot capacity of `block`
    i: usize, // next candidate slot index in `block` (`<= cap`)
    rem: usize, // exact remaining live elements across all blocks
}

/// Borrowing iterator yielding `&T` over live elements of a [`Hive`], skipping erased runs in O(1).
pub struct HiveIter<'a, T, A: Allocator = Global> {
    c: Cursor<T, A>,
}

/// Borrowing iterator yielding `&mut T` over live elements of a [`Hive`], skipping erased runs in O(1).
pub struct HiveIterMut<'a, T, A: Allocator = Global> {
    c: Cursor<T, A>,
}

const fn narrow<T>() bool {
    return sizeof(Slot<T>) <= 10 && alignof(Slot<T>) <= 10;
}

@always_inline
const fn skip_get<T>(sk: *const u8, i: usize) usize
    ensures |r| r <= 65535
    panics if false
{
    if narrow::<T>() {
        return (unsafe sk[i]) as usize;
    }
    return (unsafe (sk as *const u16)[i]) as usize;
}

@always_inline
const fn skip_set<T>(sk: *mut u8, i: usize, v: usize) {
    if narrow::<T>() {
        unsafe sk[i] = v as u8;
    } else {
        unsafe (sk as *mut u16)[i] = v as u16;
    }
}

@always_inline
const fn link<T>(slots: *mut Slot<T>, i: usize) *mut u16 {
    return (unsafe (slots + i)) as *mut u16;
}

fn free_blocks<T, A: Allocator>(alloc: &mut A, first: *mut Block<T, A>, first_cap: u16)
    requires first == null || A::owns(first, Block::<T, A>::bytes(first_cap as usize), Block::<T, A>::align())
    panics if true
{
    let mut b = first;
    let mut bc = first_cap;
    while b != null
        invariant b == null || A::owns(b, Block::<T, A>::bytes(bc as usize), Block::<T, A>::align())
    {
        let n = unsafe (*b).next;
        let nc = unsafe (*b).next_cap;
        unsafe alloc.dealloc(b, Block::<T, A>::bytes(bc as usize), Block::<T, A>::align());
        b = n;
        bc = nc;
    }
}

fn new_block<T, A: Allocator>(alloc: &mut A, cap: u16, next: *mut Block<T, A>, next_cap: u16) *mut Block<T, A>
    requires next == null || A::owns(next, Block::<T, A>::bytes(next_cap as usize), Block::<T, A>::align())
    ensures |r| r != null && A::owns(r, Block::<T, A>::bytes(cap as usize), Block::<T, A>::align())
    panics if true
{
    let b = (unsafe alloc.alloc(alloc_size(Block::<T, A>::bytes(cap as usize)), Block::<T, A>::align())) as *mut Block<
        T,
        A
    >;
    unsafe *b = Block::<T, A> {
        next: next,
        prev: null,
        erased_next: null,
        erased_prev: null,
        cap: cap,
        len: 0,
        free_head: NONE as u16,
        next_cap: next_cap,
    };
    return b;
}

extend<T, A: Allocator> Hive<T, A> {
    /// Create an empty hive backed by allocator `alloc` without allocating any block.
    pub const fn new_in(alloc: A) Hive<T, A>
        ensures |r| r.len() == 0 && r.capacity() == 0
        panics if false
    {
        return Hive::<T, A> {
            head: null,
            tail: null,
            tail_used: 0,
            erased: null,
            reserved: null,
            len: 0,
            active_cap: 0,
            reserved_slots: 0,
            head_cap: 0,
            reserved_cap: 0,
            alloc: alloc,
        };
    }

    /// Return the number of live elements currently stored.
    pub const fn len(self: &Hive<T, A>) usize
        ensures |r| r == self.len
        panics if false
    {
        return self.len;
    }

    /// Return `true` when the hive holds no live elements.
    pub const fn is_empty(self: &Hive<T, A>) bool
        ensures |r| r == (self.len == 0)
        panics if false
    {
        return self.len == 0;
    }

    /// Return total slot capacity across active and reserved blocks.
    pub const fn capacity(self: &Hive<T, A>) usize
        ensures |r| r as int == self.active_cap as int + self.reserved_slots as int && r >= self.len
        panics if false
    {
        return self.active_cap + self.reserved_slots;
    }

    /// Insert `value` into a reused free slot or fresh block and return its stable [`HiveHandle`].
    ///
    /// Panics: total slot capacity overflows `usize::MAX` or block allocation fails.
    /// Complexity: amortized O(1).
    pub fn insert(self: &mut Hive<T, A>, value: T) HiveHandle<T>
        ensures self.len() as int == old(self.len()) as int + 1
        ensures self.capacity() >= old(self.capacity())
        panics if true
    {
        let b: *mut Block<T, A>;
        let i: usize;
        if self.len == self.active_cap {
            self.push_block();
            b = self.tail;
            i = 0;
        } else if self.erased != null {
            b = self.erased;
            i = self.take_free_slot(b);
            self.len += 1;
            unsafe (*b).len += 1;
        } else {
            b = self.tail;
            i = self.tail_used;
            self.tail_used += 1;
            self.len += 1;
            unsafe (*b).len += 1;
        }
        let p = unsafe (b.slots() + i);
        unsafe *(p as *mut T) = value;
        return HiveHandle::<T> { slot: p, block: b };
    }

    /// Return an immutable reference to the element addressed by `h`.
    ///
    /// Safety: `h` must originate from `self` and refer to an element that has not been removed.
    /// Complexity: O(1).
    pub unsafe const fn get(self: &Hive<T, A>, h: HiveHandle<T>) &T {
        return &*(h.slot as *const T);
    }

    /// Return a mutable reference to the element addressed by `h`.
    ///
    /// Safety: `h` must originate from `self` and refer to an element that has not been removed.
    /// Complexity: O(1).
    pub unsafe const fn get_mut(self: &mut Hive<T, A>, h: HiveHandle<T>) &mut T {
        return &mut *(h.slot as *mut T);
    }

    /// Remove and return the element addressed by `h`, invalidating `h` only.
    ///
    /// Safety: `h` must originate from `self` and refer to a live element not yet removed.
    /// Panics: `self` is empty or `h` has a null block pointer.
    /// Complexity: O(1).
    pub unsafe const fn remove(self: &mut Hive<T, A>, h: HiveHandle<T>) T
        ensures self.len() as int == old(self.len()) as int - 1
        ensures self.capacity() == old(self.capacity())
        panics if true
    {
        if self.len == 0 {
            panic("Hive: remove from empty hive");
        }
        let b = h.block as *mut Block<T, A>;
        if b == null {
            panic("Hive: null block");
        }
        let i = (h.slot as usize - b.slots() as usize) / sizeof(Slot<T>);
        return self.remove_at(b, i);
    }

    /// Retain only elements for which `pred` returns `true`, removing all others in place.
    ///
    /// Complexity: O(len).
    pub fn retain<F: fn(&T) bool>(self: &mut Hive<T, A>, pred: F)
        ensures self.len() <= old(self.len())
        ensures self.capacity() == old(self.capacity())
        panics if true
    {
        let mut c = Cursor::<T, A>::new(self.head, self.len);
        while c.rem > 0
            invariant self.len <= old(self.len)
            invariant self.active_cap + self.reserved_slots == old(self.active_cap) + old(self.reserved_slots)
            invariant c.rem <= self.len
        {
            let b = c.block;
            let i = c.i;
            let p = unsafe (c.slots + i);
            c.advance();
            if !pred(unsafe &*(p as *const T)) {
                let _ = self.remove_at(b, i);
            }
        }
    }

    /// Drop every live element and move all blocks to the reserved pool for reuse.
    ///
    /// Complexity: O(len).
    pub fn clear(self: &mut Hive<T, A>)
        ensures self.len() == 0 && self.capacity() == old(self.capacity())
        panics if true
    {
        let mut c = Cursor::<T, A>::new(self.head, self.len);
        while c.rem > 0
            invariant self.active_cap + self.reserved_slots == old(self.active_cap) + old(self.reserved_slots)
        {
            let p = c.next();
            unsafe (*(p as *mut T)).free();
        }
        self.reserve_active();
    }

    const fn reserve_active(self: &mut Hive<T, A>)
        ensures self.len == 0 && self.active_cap == 0 && self.reserved_slots == old(self.active_cap) + old(self.reserved_slots)
        panics if false
    {
        let mut b = self.head;
        let mut bc = self.head_cap;
        let mut r = self.reserved;
        let mut rc = self.reserved_cap;
        let total = self.active_cap + self.reserved_slots;
        self.head = null;
        self.head_cap = 0;
        self.reserved = null;
        self.reserved_cap = 0;
        self.tail = null;
        self.tail_used = 0;
        self.erased = null;
        self.len = 0;
        self.active_cap = 0;
        self.reserved_slots = 0;
        while b != null
            invariant b == null || A::owns(b, Block::<T, A>::bytes(bc as usize), Block::<T, A>::align())
            invariant r == null || A::owns(r, Block::<T, A>::bytes(rc as usize), Block::<T, A>::align())
            invariant (b == null && r == null) == (total == 0)
        {
            let n = unsafe (*b).next;
            let nc = unsafe (*b).next_cap;
            unsafe {
                (*b).next = r;
                (*b).next_cap = rc;
            }
            r = b;
            rc = bc;
            b = n;
            bc = nc;
        }
        self.reserved = r;
        self.reserved_cap = rc;
        self.reserved_slots = total;
    }

    /// Preallocate reserved blocks so at least `additional` more elements can be inserted without allocating.
    ///
    /// Panics: requested capacity overflows `isize::MAX / sizeof(Slot<T>)` or `usize::MAX`.
    pub fn reserve(self: &mut Hive<T, A>, additional: usize)
        ensures self.len() == old(self.len())
        ensures self.capacity() >= old(self.capacity())
        ensures self.capacity() as int - self.len() as int >= additional as int
        panics if true
    {
        let free = self.capacity() - self.len;
        if likely(additional <= free) {
            return;
        }
        if additional > (~(0 as usize) >> 1) / sizeof(Slot<T>) - self.len {
            panic("Hive: capacity overflow");
        }
        let mut need = additional - free;
        while need > 0
            invariant self.len == old(self.len) && self.active_cap == old(self.active_cap)
            invariant self.reserved_slots >= old(self.reserved_slots)
            invariant self.active_cap as int + self.reserved_slots as int + need as int >= old(self.len) as int + additional as int
        {
            let c = need.max(Block::<T, A>::min_cap()).min(Block::<T, A>::max_cap());
            self.add_reserved(c as u16);
            need -= need.min(c);
        }
    }

    /// Deallocate all unused reserved blocks, leaving active blocks and live elements untouched.
    pub fn trim_capacity(self: &mut Hive<T, A>)
        ensures self.len() == old(self.len())
        ensures self.capacity() <= old(self.capacity())
        ensures self.capacity() >= self.len()
        ensures self.len() == 0 ==> self.capacity() == 0
        panics if true
    {
        let b = self.reserved;
        let bc = self.reserved_cap;
        self.reserved = null;
        self.reserved_cap = 0;
        self.reserved_slots = 0;
        free_blocks::<T, A>(&mut self.alloc, b, bc);
    }

    /// Return an iterator over `&T` for all live elements.
    pub const fn iter(self: &Hive<T, A>) HiveIter<T, A>
        ensures |r| r.c.rem == self.len
        panics if false
    {
        return HiveIter::<T, A> { c: Cursor::<T, A>::new(self.head, self.len) };
    }

    /// Return a mutable iterator over `&mut T` for all live elements.
    pub const fn iter_mut(self: &mut Hive<T, A>) HiveIterMut<T, A>
        ensures |r| r.c.rem == self.len
        panics if false
    {
        return HiveIterMut::<T, A> { c: Cursor::<T, A>::new(self.head, self.len) };
    }

    fn add_reserved(self: &mut Hive<T, A>, cap: u16)
        requires cap > 0
        ensures self.len == old(self.len) && self.active_cap == old(self.active_cap)
        ensures self.reserved_slots as int == old(self.reserved_slots) as int + cap as int
        panics if true
    {
        if cap as usize > usize::MAX - (self.active_cap + self.reserved_slots) {
            panic("Hive: capacity overflow");
        }
        let r = self.reserved;
        let rc = self.reserved_cap;
        let new_rs = self.reserved_slots + cap as usize;
        self.reserved = null;
        self.reserved_cap = 0;
        self.reserved_slots = 0;
        let nb = new_block::<T, A>(&mut self.alloc, cap, r, rc);
        self.reserved = nb;
        self.reserved_cap = cap;
        self.reserved_slots = new_rs;
    }

    @noinline
    fn push_block(self: &mut Hive<T, A>)
        requires self.len == self.active_cap
        ensures self.len as int == old(self.len) as int + 1
        ensures self.active_cap + self.reserved_slots >= old(self.active_cap) + old(self.reserved_slots)
        panics if true
    {
        let b: *mut Block<T, A>;
        let bc: u16;
        let new_ac: usize;
        let new_len: usize;
        if self.reserved == null {
            bc = self.len.max(Block::<T, A>::min_cap()).min(Block::<T, A>::max_cap()) as u16;
            if bc as usize > usize::MAX - self.active_cap {
                panic("Hive: capacity overflow");
            }
            new_ac = self.active_cap + bc as usize;
            new_len = self.len + 1;
            b = new_block::<T, A>(&mut self.alloc, bc, null, 0);
        } else {
            b = self.reserved;
            bc = self.reserved_cap;
            let n = unsafe (*b).next;
            let nc = unsafe (*b).next_cap;
            if bc == 0 || bc as usize > self.reserved_slots || n == null != (bc as usize == self.reserved_slots) {
                panic("Hive: corrupt reserved block");
            }
            let new_rs = self.reserved_slots - bc as usize;
            new_ac = self.active_cap + bc as usize;
            new_len = self.len + 1;
            self.reserved = n;
            self.reserved_cap = nc;
            self.reserved_slots = new_rs;
        }
        let t = self.tail;
        if t == null {
            self.head = b;
            self.head_cap = bc;
        }
        self.len = new_len;
        self.active_cap = new_ac;
        self.tail = b;
        self.tail_used = 1;
        unsafe {
            (*b).len = 1;
            (*b).free_head = NONE as u16;
            (*b).next = null;
            (*b).next_cap = 0;
            (*b).prev = t;
            (*b).erased_next = null;
            (*b).erased_prev = null;
        }
        if t != null {
            unsafe {
                (*t).next = b;
                (*t).next_cap = bc;
            }
        }
        unsafe memset(b.skips(), 0, (bc as usize + 1) * Block::<T, A>::skip_bytes());
    }

    const fn take_free_slot(self: &mut Hive<T, A>, b: *mut Block<T, A>) usize
        ensures self.len == old(self.len) && self.active_cap == old(self.active_cap)
        ensures self.reserved_slots == old(self.reserved_slots)
        panics if true
    {
        let slots = b.slots();
        let sk = b.skips();
        let i = (unsafe (*b).free_head) as usize;
        let n = skip_get::<T>(sk, i);
        let next = (unsafe link(slots, i)[1]) as usize;
        skip_set::<T>(sk, i, 0);
        if n == 1 {
            unsafe (*b).free_head = next as u16;
            if next == NONE {
                self.unlink_erased(b);
            } else {
                unsafe link(slots, next)[0] = NONE as u16;
            }
        } else {
            skip_set::<T>(sk, i + 1, n - 1);
            skip_set::<T>(sk, i + n - 1, n - 1);
            let l = link(slots, i + 1);
            unsafe {
                l[0] = NONE as u16;
                l[1] = next as u16;
                (*b).free_head = (i + 1) as u16;
            }
            if next != NONE {
                unsafe link(slots, next)[0] = (i + 1) as u16;
            }
        }
        return i;
    }

    const fn remove_at(self: &mut Hive<T, A>, b: *mut Block<T, A>, i: usize) T
        requires self.len > 0
        ensures self.len as int == old(self.len) as int - 1
        ensures self.active_cap + self.reserved_slots == old(self.active_cap) + old(self.reserved_slots)
        panics if true
    {
        let slots = b.slots();
        let sk = b.skips();
        let v = unsafe *((slots + i) as *mut T);
        let left = if i > 0 {
            skip_get::<T>(sk, i - 1)
        } else {
            0
        };
        let right = skip_get::<T>(sk, i + 1);
        if left == 0 && right == 0 {
            let head = (unsafe (*b).free_head) as usize;
            skip_set::<T>(sk, i, 1);
            let l = link(slots, i);
            unsafe {
                l[0] = NONE as u16;
                l[1] = head as u16;
                (*b).free_head = i as u16;
            }
            if head == NONE {
                self.link_erased(b);
            } else {
                unsafe link(slots, head)[0] = i as u16;
            }
        } else if right == 0 {
            skip_set::<T>(sk, i - left, left + 1);
            skip_set::<T>(sk, i, left + 1);
        } else {
            skip_set::<T>(sk, i - left, left + right + 1);
            skip_set::<T>(sk, i + right, left + right + 1);
            let old = link(slots, i + 1);
            let prev = (unsafe old[0]) as usize;
            let next = (unsafe old[1]) as usize;
            if left == 0 {
                let l = link(slots, i);
                unsafe {
                    l[0] = prev as u16;
                    l[1] = next as u16;
                }
                b.relink(slots, prev, next, i, i);
            } else {
                b.relink(slots, prev, next, next, prev);
            }
        }
        let blen = unsafe (*b).len;
        if blen == 0 {
            panic("Hive: corrupt block length");
        }
        if blen == 1 {
            unsafe (*b).len = 0;
            self.retire(b);
        } else {
            if self.len == 1 {
                panic("Hive: corrupt block length");
            }
            unsafe (*b).len = blen - 1;
            self.len -= 1;
        }
        return v;
    }

    const fn retire(self: &mut Hive<T, A>, b: *mut Block<T, A>)
        requires self.len > 0
        ensures self.len as int == old(self.len) as int - 1
        ensures self.active_cap + self.reserved_slots == old(self.active_cap) + old(self.reserved_slots)
        panics if true
    {
        if b == null {
            panic("Hive: null block");
        }
        let p = unsafe (*b).prev;
        if p == null {
            self.retire_head(b);
        } else {
            self.retire_after(b, p);
        }
        self.unlink_erased(b);
    }

    const fn retire_head(self: &mut Hive<T, A>, b: *mut Block<T, A>)
        requires self.len > 0 && b != null
        ensures self.len as int == old(self.len) as int - 1
        ensures self.active_cap + self.reserved_slots == old(self.active_cap) + old(self.reserved_slots)
        panics if true
    {
        if self.head != b {
            panic("Hive: a block is not linked from the one before it");
        }
        let n = unsafe (*b).next;
        let nc = unsafe (*b).next_cap;
        let bc = self.head_cap;
        let new_len = self.len - 1;
        if n == null {
            if bc == 0 || bc as usize != self.active_cap || new_len != 0 {
                panic("Hive: corrupt block capacity");
            }
        } else if bc == 0 || bc as usize >= self.active_cap || bc as usize > self.active_cap - new_len || new_len == 0 {
            panic("Hive: corrupt block capacity");
        }
        let new_ac = self.active_cap - bc as usize;
        let new_rs = self.reserved_slots + bc as usize;
        let r = self.reserved;
        let rc = self.reserved_cap;
        self.reserved = null;
        self.reserved_cap = 0;
        self.reserved_slots = 0;
        unsafe {
            (*b).next = r;
            (*b).next_cap = rc;
        }
        self.head = n;
        self.head_cap = nc;
        if n == null {
            self.tail = null;
            self.tail_used = 0;
        } else {
            unsafe (*n).prev = null;
        }
        self.len = new_len;
        self.active_cap = new_ac;
        self.reserved = b;
        self.reserved_cap = bc;
        self.reserved_slots = new_rs;
    }

    const fn retire_after(self: &mut Hive<T, A>, b: *mut Block<T, A>, p: *mut Block<T, A>)
        requires self.len > 0 && b != null && p != null
        ensures self.len as int == old(self.len) as int - 1
        ensures self.active_cap + self.reserved_slots == old(self.active_cap) + old(self.reserved_slots)
        panics if true
    {
        if self.head == b || p == b || unsafe (*p).next != b {
            panic("Hive: a block is not linked from the one before it");
        }
        let bc0 = unsafe (*p).next_cap;
        let new_len = self.len - 1;
        if bc0 == 0 || bc0 as usize >= self.active_cap || bc0 as usize > self.active_cap - new_len || new_len == 0 {
            panic("Hive: corrupt block capacity");
        }
        let n = unsafe (*b).next;
        let nc = unsafe (*b).next_cap;
        let r = self.reserved;
        let rc = self.reserved_cap;
        let new_ac = self.active_cap - bc0 as usize;
        let new_rs = self.reserved_slots + bc0 as usize;
        self.reserved = null;
        self.reserved_cap = 0;
        self.reserved_slots = 0;
        unsafe {
            (*b).next = r;
            (*b).next_cap = rc;
        }
        if unsafe (*p).next != b {
            panic("Hive: a block is not linked from the one before it");
        }
        let bc = unsafe (*p).next_cap;
        if bc != bc0 {
            panic("Hive: corrupt block capacity");
        }
        unsafe {
            (*p).next = n;
            (*p).next_cap = nc;
        }
        if n == null {
            self.tail = p;
            self.tail_used = p.cap();
        } else {
            unsafe (*n).prev = p;
        }
        self.len = new_len;
        self.active_cap = new_ac;
        self.reserved = b;
        self.reserved_cap = bc;
        self.reserved_slots = new_rs;
    }

    const fn link_erased(self: &mut Hive<T, A>, b: *mut Block<T, A>)
        ensures self.len == old(self.len) && self.active_cap == old(self.active_cap)
        ensures self.reserved_slots == old(self.reserved_slots)
        panics if false
    {
        let e = self.erased;
        self.erased = b;
        unsafe {
            (*b).erased_prev = null;
            (*b).erased_next = e;
        }
        if e != null {
            unsafe (*e).erased_prev = b;
        }
    }

    const fn unlink_erased(self: &mut Hive<T, A>, b: *mut Block<T, A>)
        ensures self.len == old(self.len) && self.active_cap == old(self.active_cap)
        ensures self.reserved_slots == old(self.reserved_slots)
        panics if false
    {
        let p = unsafe (*b).erased_prev;
        let n = unsafe (*b).erased_next;
        if p == null {
            self.erased = n;
        } else {
            unsafe (*p).erased_next = n;
        }
        if n != null {
            unsafe (*n).erased_prev = p;
        }
    }
}

extend<T, A: Allocator + Default> Hive<T, A> {
    /// Create an empty hive using the default allocator.
    pub const fn new() Hive<T, A>
        ensures |r| r.len() == 0 && r.capacity() == 0
        panics if false
    {
        return Hive::<T, A>::new_in(A::default());
    }
}

extend<T, A: Allocator> Block<T, A> {
    const fn skip_bytes() usize
        ensures |r| r == 1 || r == 2
        panics if false
    {
        if narrow::<T>() {
            return 1;
        }
        return 2;
    }

    const fn max_cap() usize
        ensures |r| r >= MIN_CAP && r <= MAX_CAP_WIDE
        panics if false
    {
        if narrow::<T>() {
            return MAX_CAP_NARROW;
        }
        return MAX_CAP_WIDE;
    }

    const fn min_cap() usize
        ensures |r| r >= MIN_CAP && r <= MAX_CAP_WIDE
        panics if false
    {
        return (MIN_SLOT_BYTES / sizeof(Slot<T>).max(1)).max(MIN_CAP).min(Block::<T, A>::max_cap());
    }

    const fn bytes(cap: usize) usize {
        return Block::<T, A>::slot_offset() + cap * sizeof(Slot<T>) + (cap + 1) * Block::<T, A>::skip_bytes();
    }

    const fn slot_offset() usize
        panics if false
    {
        let a = alignof(Slot<T>);
        return sizeof(Block<T, A>).wrapping_add(a.wrapping_sub(1)) & ~a.wrapping_sub(1);
    }

    const fn align() usize
        ensures |r| r != 0 && (r & r - 1) == 0
    {
        return alignof(Block<T, A>).max(alignof(Slot<T>));
    }

    @always_inline
    const fn cap(self: *mut Block<T, A>) usize
        ensures |r| r <= 65535
        panics if false
    {
        return (unsafe (*self).cap) as usize;
    }

    @always_inline
    const fn slots(self: *mut Block<T, A>) *mut Slot<T>
        panics if false
    {
        return (unsafe (self as *mut u8 + Block::<T, A>::slot_offset())) as *mut Slot<T>;
    }

    @always_inline
    const fn skips(self: *mut Block<T, A>) *mut u8
        panics if false
    {
        return (unsafe (self.slots() + self.cap())) as *mut u8;
    }

    const fn relink(
        self: *mut Block<T, A>,
        slots: *mut Slot<T>,
        prev: usize,
        next: usize,
        to_next: usize,
        to_prev: usize,
    ) {
        if prev == NONE {
            unsafe (*self).free_head = to_next as u16;
        } else {
            unsafe link(slots, prev)[1] = to_next as u16;
        }
        if next != NONE {
            unsafe link(slots, next)[0] = to_prev as u16;
        }
    }
}

extend<T, A: Allocator> Cursor<T, A> {
    const fn new(head: *mut Block<T, A>, len: usize) Cursor<T, A>
        ensures |r| r.rem == len
        panics if false
    {
        let mut c = Cursor::<T, A> { block: head, slots: null, skip: null, cap: 0, i: 0, rem: len };
        if len > 0 {
            c.enter(head);
        }
        return c;
    }

    @always_inline
    const fn enter(self: &mut Cursor<T, A>, b: *mut Block<T, A>)
        ensures self.rem == old(self.rem)
        panics if false
    {
        self.block = b;
        self.slots = b.slots();
        self.skip = b.skips();
        let cap = b.cap();
        self.cap = cap;
        self.i = skip_get::<T>(self.skip, 0).min(cap);
    }

    @always_inline
    const fn advance(self: &mut Cursor<T, A>)
        requires self.rem > 0
        ensures self.rem as int == old(self.rem) as int - 1
        panics if false
    {
        self.rem -= 1;
        let j = self.i + 1;
        let step = skip_get::<T>(self.skip, j);
        self.i = (j + step).min(self.cap);
        if self.i == self.cap && self.rem > 0 {
            self.enter(unsafe (*self.block).next);
        }
    }

    @always_inline
    const fn next(self: &mut Cursor<T, A>) *mut Slot<T>
        requires self.rem > 0
        ensures self.rem as int == old(self.rem) as int - 1
        panics if false
    {
        let p = unsafe (self.slots + self.i);
        self.advance();
        return p;
    }
}

extend<'a, T, A: Allocator> HiveIter<'a, T, A> as Iterator<&'a T> {
    pub fn next(self: &mut HiveIter<'a, T, A>) Option<&'a T>
        ensures |r| r.is_some() == old(self.c.rem) > 0
        ensures self.c.rem == if old(self.c.rem) > 0 {
            old(self.c.rem) - 1
        } else {
            0
        }
        panics if false
    {
        if self.c.rem == 0 {
            return None;
        }
        let p = self.c.next();
        return Some(unsafe &*(p as *const T));
    }

    pub const fn size_hint(self: &HiveIter<'a, T, A>) (usize, Option<usize>)
        ensures |r| r.0 == self.c.rem && r.1 == Some(self.c.rem)
        panics if false
    {
        return (self.c.rem, Option::<usize>::Some(self.c.rem));
    }
}

extend<'a, T, A: Allocator> HiveIterMut<'a, T, A> as Iterator<&'a mut T> {
    pub fn next(self: &mut HiveIterMut<'a, T, A>) Option<&'a mut T>
        ensures |r| r.is_some() == old(self.c.rem) > 0
        ensures self.c.rem == if old(self.c.rem) > 0 {
            old(self.c.rem) - 1
        } else {
            0
        }
        panics if false
    {
        if self.c.rem == 0 {
            return None;
        }
        let p = self.c.next();
        return Some(unsafe &mut *(p as *mut T));
    }

    pub const fn size_hint(self: &HiveIterMut<'a, T, A>) (usize, Option<usize>)
        ensures |r| r.0 == self.c.rem && r.1 == Some(self.c.rem)
        panics if false
    {
        return (self.c.rem, Option::<usize>::Some(self.c.rem));
    }
}

extend<T, A: Allocator> Hive<T, A> as Free {
    pub fn free(self: &mut Hive<T, A>) {
        self.clear();
        self.trim_capacity();
    }
}

extend<T, A: Allocator + Default> Hive<T, A> as Default {
    pub const fn default() Hive<T, A>
        ensures |r| r.len() == 0 && r.capacity() == 0
        panics if false
    {
        return Hive::<T, A>::new();
    }
}
