// Thread-safe atomically reference-counted smart pointers `Arc<T>` and `Weak<T>`.
// One heap allocation from `Global` holds atomic strong/weak counts and `T`; all strong handles
// share one collective weak unit so the allocation outlives a dropped value until the last `Weak`
// drops. `Arc<T>` and `Weak<T>` are `Send` and `Sync` when `T: Send + Sync`; count overflow past
// `isize::MAX` panics.
import atomic;
import std::parallel::atomics as atomics;

const MAX_REFCOUNT: usize = isize::MAX as usize;

// Sentinel weak count held during `is_unique` to block concurrent `downgrade`.
const WEAK_LOCKED: usize = ~(0 as usize);

// Heap-allocated atomic reference-count control block shared across threads by `Arc<T>` and `Weak<T>`.
// All strong handles collectively hold +1 in `weak`; `value` drops when `strong` hits 0 (release/acquire),
// and the allocation is freed when `weak` hits 0.
@no_const
struct ArcInner<T> {
    @counter("arc_value_guard")
    pub strong: usize, // atomic strong reference count guarding `value`
    @counter("arc_block_guard")
    @counter_lock
    pub weak: usize, // atomic weak count + 1 while `strong > 0` (also acts as brief lock during upgrade/free)
    pub value: T,
}

spec fn arc_value_guard<T>(p: *mut ArcInner<T>) bool {
    return rc_share(p, 1, 1);
}

spec fn arc_block_guard<T>(p: *mut ArcInner<T>) bool {
    return Global::owns(p, sizeof(ArcInner<T>), alignof(ArcInner<T>));
}

/// Thread-safe atomically reference-counted pointer owning a shared `T` on the heap.
///
/// Cloning increments the strong count in O(1); the last strong handle drops `T`. For shared
/// mutation across threads, wrap an atomic or lock inside `Arc`.
///
/// ```superc
/// # import std::parallel::arc;
/// # fn main() i32 {
/// let a = arc::Arc::<i32>::new(42);
/// let b = a.clone();
/// assert(*a.get() == 42);
/// assert(*b.get() == 42);
/// assert(a.strong_count() == 2);
/// # return 0;
/// # }
/// ```
@no_const
pub struct Arc<T>
    invariant self.ptr == null || rc_share(self.ptr, 0, 1)
{
    ptr: *mut ArcInner<T>,
}

/// Non-owning thread-safe weak handle to an [`Arc`] allocation; call [`Weak::upgrade`] to obtain a
/// strong handle while the value is still alive.
@no_const
pub struct Weak<T>
    invariant self.ptr == null || rc_share(self.ptr, 1, 1)
{
    ptr: *mut ArcInner<T>,
}

extend<T> Arc<T> {
    /// Allocate `value` on the heap with strong count 1.
    pub fn new(value: T) Arc<T> {
        let mut g = Global {};
        let p = (unsafe g.alloc(sizeof(ArcInner<T>), alignof(ArcInner<T>))) as *mut ArcInner<T>;
        unsafe *p = ArcInner::<T> { strong: 1, weak: 1, value: value };
        return Arc::<T> { ptr: p };
    }
    /// Clone this strong handle by atomically incrementing the strong count.
    ///
    /// Panics: strong count exceeds `isize::MAX`.
    pub fn clone(self: &Arc<T>) Arc<T> {
        let old = unsafe atomic::add_usize(&mut (*self.ptr).strong, 1, atomics::MemoryOrder::Relaxed as i32);
        if old > MAX_REFCOUNT {
            panic("Arc: reference count overflow");
        }
        return Arc::<T> { ptr: self.ptr };
    }
    /// Return a shared reference to the managed value.
    pub fn get(self: &Arc<T>) &T {
        return unsafe &(*self.ptr).value;
    }
    /// Return a relaxed snapshot of the strong handle count.
    pub fn strong_count(self: &Arc<T>) usize {
        return unsafe atomic::load_usize(&(*self.ptr).strong, atomics::MemoryOrder::Relaxed as i32);
    }
    /// Return a relaxed snapshot of the [`Weak`] handle count.
    pub fn weak_count(self: &Arc<T>) usize {
        let n = unsafe atomic::load_usize(&(*self.ptr).weak, atomics::MemoryOrder::Relaxed as i32);
        if n == WEAK_LOCKED {
            return 0;
        }
        return n - 1;
    }
    /// Create a new [`Weak`] handle to this allocation.
    ///
    /// Panics: weak count exceeds `isize::MAX`.
    pub fn downgrade(self: &Arc<T>) Weak<T> {
        let w = (unsafe &mut (*self.ptr).weak) as *mut usize;
        let mut n = unsafe atomic::load_usize(w, atomics::MemoryOrder::Relaxed as i32);
        loop {
            if n != WEAK_LOCKED {
                if n > MAX_REFCOUNT {
                    panic("Arc: reference count overflow");
                }
                // Acquire pairs with `is_unique`'s Release unlock.
                if unsafe atomic::cas_usize(
                    w,
                    n,
                    n + 1,
                    true,
                    atomics::MemoryOrder::Acquire as i32,
                    atomics::MemoryOrder::Relaxed as i32,
                ) {
                    return Weak::<T>::from_block(self.ptr);
                }
            }
            n = unsafe atomic::load_usize(w, atomics::MemoryOrder::Relaxed as i32);
        }
    }
    /// Return a mutable reference to the value if no other strong or weak handles exist.
    pub fn get_mut(self: &mut Arc<T>) Option<&mut T> {
        if !self.is_unique() {
            return None;
        }
        return Some(&mut unsafe (*self.ptr).value);
    }
    /// Extract the inner value if this is the sole strong handle, otherwise return `Err(self)`.
    ///
    /// Note: existing [`Weak`] handles do not block unwrapping and fail to upgrade afterward.
    pub fn try_unwrap(self: Arc<T>) Result<T, Arc<T>> {
        // Acquire orders prior strong handle accesses before moving the value out.
        if !unsafe atomic::cas_usize(
            &mut (*self.ptr).strong,
            1,
            0,
            false,
            atomics::MemoryOrder::Acquire as i32,
            atomics::MemoryOrder::Relaxed as i32,
        ) {
            return Err(self);
        }
        let p = self.ptr;
        forget(self);
        let value = unsafe (*p).value;
        let _collective = Weak::<T>::from_block(p);
        return Ok(value);
    }
    /// Return `true` if `self` and `other` point to the same heap allocation.
    pub fn ptr_eq(self: &Arc<T>, other: &Arc<T>) bool {
        return self.ptr == other.ptr;
    }

    // Lock `weak` at 1 while reading `strong` so no concurrent `downgrade` can race uniqueness.
    fn is_unique(self: &mut Arc<T>) bool {
        let w = (unsafe &mut (*self.ptr).weak) as *mut usize;
        if !unsafe atomic::cas_usize(
            w,
            1,
            WEAK_LOCKED,
            false,
            atomics::MemoryOrder::Acquire as i32,
            atomics::MemoryOrder::Relaxed as i32,
        ) {
            return false;
        }
        let unique = unsafe atomic::load_usize(&(*self.ptr).strong, atomics::MemoryOrder::Acquire as i32) == 1;
        unsafe atomic::store_usize(w, 1, atomics::MemoryOrder::Release as i32);
        return unique;
    }

    fn from_block(p: *mut ArcInner<T>) Arc<T>
        requires p == null || rc_share(p, 0, 1)
    {
        return Arc::<T> { ptr: p };
    }
}

extend<T> Weak<T> {
    /// Create a dangling weak handle without allocating; [`Weak::upgrade`] always returns `None`.
    pub fn new() Weak<T> {
        return Weak::<T> { ptr: null };
    }
    /// Upgrade to a strong [`Arc`] if the value is still alive, or return `None`.
    ///
    /// Panics: strong count exceeds `isize::MAX`.
    pub fn upgrade(self: &Weak<T>) Option<Arc<T>> {
        if self.ptr == null {
            return None;
        }
        let s = (unsafe &mut (*self.ptr).strong) as *mut usize;
        let mut n = unsafe atomic::load_usize(s, atomics::MemoryOrder::Relaxed as i32);
        loop {
            if n == 0 {
                return None;
            }
            if n > MAX_REFCOUNT {
                panic("Arc: reference count overflow");
            }
            if unsafe atomic::cas_usize(
                s,
                n,
                n + 1,
                true,
                atomics::MemoryOrder::Acquire as i32,
                atomics::MemoryOrder::Relaxed as i32,
            ) {
                return Some(Arc::<T>::from_block(self.ptr));
            }
            n = unsafe atomic::load_usize(s, atomics::MemoryOrder::Relaxed as i32);
        }
    }
    /// Return a relaxed snapshot of the strong handle count, or `0` if empty or dropped.
    pub fn strong_count(self: &Weak<T>) usize {
        if self.ptr == null {
            return 0;
        }
        return unsafe atomic::load_usize(&(*self.ptr).strong, atomics::MemoryOrder::Relaxed as i32);
    }
    /// Clone this weak handle by atomically incrementing the weak count.
    ///
    /// Panics: weak count exceeds `isize::MAX`.
    pub fn clone(self: &Weak<T>) Weak<T> {
        if self.ptr != null {
            let w = (unsafe &mut (*self.ptr).weak) as *mut usize;
            let old = unsafe atomic::add_usize(w, 1, atomics::MemoryOrder::Relaxed as i32);
            if old > MAX_REFCOUNT {
                panic("Arc: reference count overflow");
            }
        }
        return Weak::<T> { ptr: self.ptr };
    }

    fn from_block(p: *mut ArcInner<T>) Weak<T>
        requires p == null || rc_share(p, 1, 1)
    {
        return Weak::<T> { ptr: p };
    }
}

// Safety: atomic counts synchronize ownership transfer and teardown; `T: Send + Sync` permits shared reads.
unsafe extend<T: Send + Sync> Arc<T> as Send {}

unsafe extend<T: Send + Sync> Arc<T> as Sync {}

unsafe extend<T: Send + Sync> Weak<T> as Send {}

unsafe extend<T: Send + Sync> Weak<T> as Sync {}

extend<T> Arc<T> as Free {
    pub fn free(self: &mut Arc<T>) {
        let p = self.ptr;
        if p == null {
            return;
        }
        self.ptr = null;
        // AcqRel (rather than Release + standalone Acquire fence) keeps teardown visible to TSan.
        let prev = unsafe atomic::sub_usize(&mut (*p).strong, 1, atomics::MemoryOrder::AcqRel as i32);
        if prev == 1 {
            let vp = (&mut unsafe (*p).value) as *mut T;
            vp.free();
            let _collective = Weak::<T>::from_block(p);
        }
    }
}

extend<T> Weak<T> as Free {
    pub fn free(self: &mut Weak<T>) {
        let p = self.ptr;
        if p == null {
            return;
        }
        self.ptr = null;
        let prev = unsafe atomic::sub_usize(&mut (*p).weak, 1, atomics::MemoryOrder::AcqRel as i32);
        if prev == 1 {
            let mut g = Global {};
            unsafe g.dealloc(p, sizeof(ArcInner<T>), alignof(ArcInner<T>));
        }
    }
}
