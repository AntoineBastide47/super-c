// Single-threaded reference-counted smart pointers `Rc<T, A>` and `Weak<T, A>`.
// One allocation from `A` holds strong/weak counts and `T`; all strong handles together hold one
// collective weak unit so the allocation outlives the dropped value until the last `Weak` drops.
// Neither `Rc` nor `Weak` is `Send` or `Sync` (use `std::parallel::arc::Arc` across threads); count
// overflow past `usize::MAX` panics.
import std::spec::seq as *;

// Heap control block shared by `Rc<T, A>` and `Weak<T, A>` on a single thread.
// All strong handles collectively hold +1 in `weak`; `value` drops when `strong` hits 0 and the
// block is freed when `weak` hits 0.
@no_const
struct RcInner<T, A: Allocator> {
    @counter("rc_value_guard")
    pub strong: usize, // live `Rc` count; guards `value`
    @counter("rc_block_guard")
    pub weak: usize, // live `Weak` count plus 1 while `strong > 0`; guards allocation
    pub value: T,
}

spec fn rc_value_guard<T, A: Allocator>(p: *mut RcInner<T, A>) bool {
    return rc_share(p, 1, 1);
}

spec fn rc_block_guard<T, A: Allocator>(p: *mut RcInner<T, A>) bool {
    return A::owns(p, sizeof(RcInner<T, A>), alignof(RcInner<T, A>));
}

/// Single-threaded reference-counted pointer owning a shared `T` allocated from `A`.
///
/// Strong cycles leak memory; break cycles with [`Weak`].
@no_const
pub struct Rc<T, A: Allocator = Global>
    invariant self.ptr != null && rc_share(self.ptr, 0, 1)
{
    ptr: *mut RcInner<T, A>,
    alloc: A,
}

/// Non-owning weak handle to an [`Rc`] allocation; call [`Weak::upgrade`] to obtain a strong handle
/// while the value is still alive.
@no_const
pub struct Weak<T, A: Allocator = Global>
    invariant self.ptr == null || rc_share(self.ptr, 1, 1)
{
    ptr: *mut RcInner<T, A>,
    alloc: A,
}

extend<T, A: Allocator> Rc<T, A> {
    /// Allocate a new reference-counted `value` using `alloc` with strong count 1.
    pub fn new_in(alloc: A, value: T) Rc<T, A>
        ensures |r| r.ptr != null
    {
        let mut a = alloc;
        let p = (unsafe a.alloc(sizeof(RcInner<T, A>), alignof(RcInner<T, A>))) as *mut RcInner<T, A>;
        unsafe *p = RcInner::<T, A> { strong: 1, weak: 1, value: value };
        return Rc::<T, A> { ptr: p, alloc: a };
    }

    /// Return a shared reference to the managed value.
    pub fn get(self: &Rc<T, A>) &T
        ensures |r| *r == unsafe (*self.ptr).value
    {
        return unsafe &(*self.ptr).value;
    }

    /// Return the number of active strong [`Rc`] handles to this allocation.
    pub fn strong_count(self: &Rc<T, A>) usize
        ensures |r| r == unsafe (*self.ptr).strong
    {
        return unsafe (*self.ptr).strong;
    }

    /// Return the number of active [`Weak`] handles to this allocation.
    pub fn weak_count(self: &Rc<T, A>) usize
        ensures |r| r as int == if unsafe (*self.ptr).weak == 0 {
            0
        } else {
            (unsafe (*self.ptr).weak) as int - 1
        }
    {
        let w = unsafe (*self.ptr).weak;
        if w == 0 {
            return 0;
        }
        return w - 1;
    }

    /// Create a new [`Weak`] pointer to this allocation.
    ///
    /// Panics: weak count overflows `usize::MAX`.
    pub fn downgrade(self: &Rc<T, A>) Weak<T, A>
        panics if unsafe (*self.ptr).weak == usize::MAX
        ensures |r| r.ptr == self.ptr && r.ptr != null
    {
        let p = self.ptr;
        if unsafe (*p).weak == ~(0 as usize) {
            panic("Rc: reference count overflow");
        }
        unsafe (*p).weak = unsafe (*p).weak + 1;
        return Weak::<T, A>::from_block(p, self.alloc);
    }

    /// Return a mutable reference to the inner value if no other strong or weak handles exist.
    pub fn get_mut(self: &mut Rc<T, A>) Option<&mut T>
        ensures |r| r.is_some() == (unsafe (*self.ptr).strong == 1 && unsafe (*self.ptr).weak == 1)
    {
        if unsafe (*self.ptr).strong != 1 || unsafe (*self.ptr).weak != 1 {
            return None;
        }
        return Some(&mut unsafe (*self.ptr).value);
    }

    /// Extract the inner value if this is the sole strong handle, otherwise return `Err(self)`.
    ///
    /// Note: existing [`Weak`] handles do not block extraction and will fail to upgrade afterward.
    pub fn try_unwrap(self: Rc<T, A>) Result<T, Rc<T, A>>
        panics if true
        ensures |r| r.is_ok() == (old(unsafe (*self.ptr).strong) == 1)
    {
        let p = self.ptr;
        if unsafe (*p).strong != 1 {
            return Err(self);
        }
        unsafe (*p).strong = 0;
        let alloc = self.alloc;
        forget(self);
        let value = unsafe (*p).value;
        // Release the collective weak unit held by all strong handles.
        let _collective = Weak::<T, A>::from_block(p, alloc);
        return Ok(value);
    }

    /// Extract the inner value if this is the sole strong handle, else drop `self` and return `None`.
    pub fn into_inner(self: Rc<T, A>) Option<T>
        panics if true
        ensures |r| r.is_some() == (old(unsafe (*self.ptr).strong) == 1)
    {
        return switch self.try_unwrap() {
            Ok(v) => Some(v),
            Err(_rc) => None,
        };
    }

    /// Return `true` if `self` and `other` point to the same allocation.
    pub fn ptr_eq(self: &Rc<T, A>, other: &Rc<T, A>) bool
        ensures |r| r == (self.ptr == other.ptr)
    {
        return self.ptr == other.ptr;
    }

    fn from_block(p: *mut RcInner<T, A>, alloc: A) Rc<T, A>
        requires p != null && rc_share(p, 0, 1)
        ensures |r| r.ptr == p && r.ptr != null
    {
        return Rc::<T, A> { ptr: p, alloc: alloc };
    }
}

extend<T, A: Allocator + Default> Rc<T, A> {
    /// Allocate a new reference-counted `value` using `A::default()`.
    pub fn new(value: T) Rc<T, A>
        ensures |r| r.ptr != null
    {
        return Rc::<T, A>::new_in(A::default(), value);
    }
}

extend<T: Clone, A: Allocator> Rc<T, A> {
    /// Return a mutable reference to the inner value, cloning on write when other strong handles exist.
    ///
    /// Note: if only [`Weak`] handles share the block, the value moves to a fresh allocation without
    /// cloning and those weak handles are dissociated.
    pub fn make_mut(self: &mut Rc<T, A>) &mut T
        panics if true
        ensures self.ptr != null
    {
        if unsafe (*self.ptr).strong != 1 {
            let v = (unsafe &(*self.ptr).value).clone();
            let fresh = Rc::<T, A>::new_in(self.alloc, v);
            *self = fresh;
        } else if unsafe (*self.ptr).weak != 1 {
            let old = self.ptr;
            let p = (unsafe self.alloc.alloc(sizeof(RcInner<T, A>), alignof(RcInner<T, A>))) as *mut RcInner<T, A>;
            // Re-check strong count in case custom allocator code upgraded a weak handle.
            if unsafe (*old).strong != 1 {
                unsafe self.alloc.dealloc(p, sizeof(RcInner<T, A>), alignof(RcInner<T, A>));
                return self.make_mut();
            }
            unsafe (*old).strong = 0;
            unsafe *p = RcInner::<T, A> { strong: 1, weak: 1, value: unsafe (*old).value };
            self.ptr = p;
            let _collective = Weak::<T, A>::from_block(old, self.alloc);
        }
        return &mut unsafe (*self.ptr).value;
    }
}

extend<T, A: Allocator> Weak<T, A> {
    /// Create a dangling weak handle backed by `alloc` without allocating; [`Weak::upgrade`] always returns `None`.
    pub fn new_in(alloc: A) Weak<T, A>
        ensures |r| r.ptr == null
    {
        return Weak::<T, A> { ptr: null, alloc: alloc };
    }

    /// Upgrade to a strong [`Rc`] handle if the value is still alive, or return `None`.
    ///
    /// Panics: strong count overflows `usize::MAX`.
    pub fn upgrade(self: &Weak<T, A>) Option<Rc<T, A>>
        panics if self.ptr != null && unsafe (*self.ptr).strong == usize::MAX
        ensures |r| r.is_some() == (self.ptr != null && old(unsafe (*self.ptr).strong) != 0)
    {
        let p = self.ptr;
        if p == null || unsafe (*p).strong == 0 {
            return None;
        }
        if unsafe (*p).strong == ~(0 as usize) {
            panic("Rc: reference count overflow");
        }
        unsafe (*p).strong = unsafe (*p).strong + 1;
        return Some(Rc::<T, A>::from_block(p, self.alloc));
    }

    /// Return the strong count of the pointed-to allocation, or `0` if empty or deallocated.
    pub fn strong_count(self: &Weak<T, A>) usize
        ensures |r| r == if self.ptr == null {
            0usize
        } else {
            unsafe (*self.ptr).strong
        }
    {
        if self.ptr == null {
            return 0;
        }
        return unsafe (*self.ptr).strong;
    }

    /// Return the weak count of the pointed-to allocation, or `0` if empty or the value was dropped.
    pub fn weak_count(self: &Weak<T, A>) usize
        ensures |r| r as int == if self.ptr == null || unsafe (*self.ptr).strong == 0 || unsafe (*self.ptr).weak == 0 {
            0
        } else {
            (unsafe (*self.ptr).weak) as int - 1
        }
    {
        if self.ptr == null || unsafe (*self.ptr).strong == 0 {
            return 0;
        }
        let w = unsafe (*self.ptr).weak;
        if w == 0 {
            return 0;
        }
        return w - 1;
    }

    fn from_block(p: *mut RcInner<T, A>, alloc: A) Weak<T, A>
        requires p == null || rc_share(p, 1, 1)
        ensures |r| r.ptr == p
    {
        return Weak::<T, A> { ptr: p, alloc: alloc };
    }
}

extend<T, A: Allocator + Default> Weak<T, A> {
    /// Create a dangling weak handle without allocating; [`Weak::upgrade`] always returns `None`.
    pub fn new() Weak<T, A>
        ensures |r| r.ptr == null
    {
        return Weak::<T, A>::new_in(A::default());
    }
}

extend<T, A: Allocator> Rc<T, A> as Deref<T> {
    pub fn deref(self: &Rc<T, A>) &T
        ensures |r| *r == unsafe (*self.ptr).value
    {
        return unsafe &(*self.ptr).value;
    }
}

extend<T, A: Allocator> Rc<T, A> as Clone {
    pub fn clone(self: &Rc<T, A>) Rc<T, A> {
        let p = self.ptr;
        if unsafe (*p).strong == ~(0 as usize) {
            panic("Rc: reference count overflow");
        }
        unsafe (*p).strong = unsafe (*p).strong + 1;
        return Rc::<T, A>::from_block(p, self.alloc);
    }
}

extend<T, A: Allocator> Weak<T, A> as Clone {
    pub fn clone(self: &Weak<T, A>) Weak<T, A> {
        let p = self.ptr;
        if p != null {
            if unsafe (*p).weak == ~(0 as usize) {
                panic("Rc: reference count overflow");
            }
            unsafe (*p).weak = unsafe (*p).weak + 1;
        }
        return Weak::<T, A>::from_block(p, self.alloc);
    }
}

extend<T, A: Allocator> Rc<T, A> as Free {
    pub fn free(self: &mut Rc<T, A>) {
        let p = self.ptr;
        if p == null {
            return;
        }
        self.ptr = null;
        unsafe {
            (*p).strong = (*p).strong - 1;
        }
        if unsafe (*p).strong != 0 {
            return;
        }
        let vp = (&mut unsafe (*p).value) as *mut T;
        vp.free();
        let _collective = Weak::<T, A>::from_block(p, self.alloc);
    }
}

extend<T, A: Allocator> Weak<T, A> as Free {
    pub fn free(self: &mut Weak<T, A>) {
        let p = self.ptr;
        if p == null {
            return;
        }
        self.ptr = null;
        unsafe {
            (*p).weak = (*p).weak - 1;
        }
        if unsafe (*p).weak == 0 {
            unsafe self.alloc.dealloc(p, sizeof(RcInner<T, A>), alignof(RcInner<T, A>));
        }
    }
}

extend<T: Eq, A: Allocator> Rc<T, A> as Eq {
    spec fn equiv(self: &Rc<T, A>, other: &Rc<T, A>) bool {
        return T::equiv(&unsafe (*self.ptr).value, &unsafe (*other.ptr).value);
    }

    lemma equiv_refl(a: &Rc<T, A>) {
        T::equiv_refl(&unsafe (*a.ptr).value);
    }

    lemma equiv_sym(a: &Rc<T, A>, b: &Rc<T, A>) {
        T::equiv_sym(&unsafe (*a.ptr).value, &unsafe (*b.ptr).value);
    }

    lemma equiv_trans(a: &Rc<T, A>, b: &Rc<T, A>, c: &Rc<T, A>) {
        T::equiv_trans(&unsafe (*a.ptr).value, &unsafe (*b.ptr).value, &unsafe (*c.ptr).value);
    }

    pub fn eq(self: &Rc<T, A>, other: &Rc<T, A>) bool {
        return unsafe (*self.ptr).value == unsafe (*other.ptr).value;
    }
}

extend<T: Ord, A: Allocator> Rc<T, A> as Ord {
    spec fn less(self: &Rc<T, A>, other: &Rc<T, A>) bool {
        return T::less(&unsafe (*self.ptr).value, &unsafe (*other.ptr).value);
    }

    pub fn cmp(self: &Rc<T, A>, other: &Rc<T, A>) i32 {
        return (unsafe (*self.ptr).value).cmp(&unsafe (*other.ptr).value);
    }

    lemma less_irrefl(a: &Rc<T, A>) {
        T::less_irrefl(&unsafe (*a.ptr).value);
    }

    lemma less_trans(a: &Rc<T, A>, b: &Rc<T, A>, c: &Rc<T, A>) {
        T::less_trans(&unsafe (*a.ptr).value, &unsafe (*b.ptr).value, &unsafe (*c.ptr).value);
    }

    lemma less_total(a: &Rc<T, A>, b: &Rc<T, A>) {
        T::less_total(&unsafe (*a.ptr).value, &unsafe (*b.ptr).value);
    }

    lemma less_equiv(a: &Rc<T, A>, b: &Rc<T, A>, c: &Rc<T, A>) {
        T::less_equiv(&unsafe (*a.ptr).value, &unsafe (*b.ptr).value, &unsafe (*c.ptr).value);
    }
}

extend<T: Hash, A: Allocator> Rc<T, A> as Hash {
    spec fn hash_chunks(self: &Rc<T, A>) Seq<Seq<u8>> {
        return (unsafe (*self.ptr).value).hash_chunks();
    }

    lemma hash_equiv(a: &Rc<T, A>, b: &Rc<T, A>) {
        T::hash_equiv(&unsafe (*a.ptr).value, &unsafe (*b.ptr).value);
    }

    pub fn hash_into<H: Hasher>(self: &Rc<T, A>, h: &mut H) {
        (unsafe (*self.ptr).value).hash_into(h);
    }
}

extend<T: Format, A: Allocator> Rc<T, A> as Format {
    pub fn fmt(self: &Rc<T, A>) String {
        return self.get().fmt();
    }
}

extend<T: Default, A: Allocator + Default> Rc<T, A> as Default {
    pub fn default() Rc<T, A>
        ensures |r| r.ptr != null
    {
        return Rc::<T, A>::new(T::default());
    }
}
