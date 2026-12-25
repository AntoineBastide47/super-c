// Single-value heap allocation `Box<T, A = Global>` backed by allocator `A`.
// Owns one aligned `T` (zero allocation for zero-sized `T`) and deep-frees the value and
// allocation at scope exit via `Free`. Dereferences transparently to `T` via `Deref`/`DerefMut`,
// and propagates `Send`, `Sync`, `Clone`, `Eq`, `Hash`, and `Default` from its payload.
import std::spec::seq as *;

/// Owned heap allocation holding a single `T` backed by allocator `A`.
///
/// Zero-sized `T` values use an aligned dangling sentinel and perform no allocation.
/// `Box<T>` with the zero-sized [`Global`] allocator has the size of one pointer.
///
/// ```superc
/// let mut b = Box::new(41);
/// assert_eq(*b.get(), 41);
/// b.set(42);
/// assert_eq(*b.get(), 42);
/// ```
pub struct Box<T, A: Allocator = Global>
    invariant sizeof(T) == 0 || block(self.ptr).len() == 1 && A::owns(self.ptr, sizeof(T), alignof(T))
{
    @owned
    ptr: *mut T,
    alloc: A,
}

// Safety: `Box` has sole ownership of its `T` and `A`, so thread transfer/sharing is sound when both are.
unsafe extend<T: Send, A: Allocator + Send> Box<T, A> as Send {}

unsafe extend<T: Sync, A: Allocator + Sync> Box<T, A> as Sync {}

extend<T, A: Allocator> Box<T, A> {
    /// Allocate `value` on the heap using explicit allocator `alloc`.
    ///
    /// Panics: allocation fails.
    pub const fn new_in(alloc: A, value: T) Box<T, A>
        ensures |r| unsafe r.ptr[0] == value
    {
        let mut a = alloc;
        // Zero-sized `T` needs no allocation; store an aligned sentinel.
        let p = if sizeof(T) == 0 {
            dangling::<T>()
        } else {
            (unsafe a.alloc(sizeof(T), alignof(T))) as *mut T
        };
        unsafe p[0] = value;
        return Box::<T, A> { ptr: p, alloc: a };
    }

    /// Borrow the boxed value.
    pub const fn get(self: &Box<T, A>) &T {
        return unsafe &self.ptr[0];
    }

    /// Free the current value and store `value` in its place.
    ///
    /// Ownership: takes ownership of `value` and drops the previous value.
    pub const fn set(self: &mut Box<T, A>, value: T) {
        // Raw pointer assignment does not run drop; free the existing value explicitly.
        unsafe self.ptr[0].free();
        unsafe self.ptr[0] = value;
    }

    /// Store `value` and return the previously boxed value without dropping it.
    pub const fn replace(self: &mut Box<T, A>, value: T) T {
        let old = unsafe self.ptr[0];
        unsafe self.ptr[0] = value;
        return old;
    }

    /// Return a raw read-only pointer to the boxed value.
    ///
    /// Ownership: pointer remains valid until the box is freed.
    pub const fn as_ptr(self: &Box<T, A>) *const T {
        return self.ptr;
    }

    /// Allocate a new [`Box`] in the same allocator containing `f(self.get())`.
    ///
    /// Panics: allocation fails.
    pub const fn map<U, F: fn(&T) U>(self: &Box<T, A>, f: F) Box<U, A> {
        return Box::<U, A>::new_in(self.alloc, f(self.get()));
    }
}

extend<T, A: Allocator + Default> Box<T, A> {
    /// Allocate `value` on the heap using the default allocator `A`.
    ///
    /// Panics: allocation fails.
    pub const fn new(value: T) Box<T, A> {
        return Box::<T, A>::new_in(A::default(), value);
    }
}

extend<T, A: Allocator> Box<T, A> as Deref<T> {
    pub const fn deref(self: &Box<T, A>) &T {
        return unsafe &self.ptr[0];
    }
}

extend<T, A: Allocator> Box<T, A> as DerefMut<T> {
    pub const fn deref_mut(self: &mut Box<T, A>) &mut T {
        return &mut unsafe self.ptr[0];
    }
}

extend<T, A: Allocator> Box<T, A> as Free {
    pub fn free(self: &mut Box<T, A>) {
        self.ptr.free();
        // Zero-sized `T` uses a dangling sentinel that was never allocated.
        if sizeof(T) != 0 {
            unsafe self.alloc.dealloc(self.ptr, sizeof(T), alignof(T));
        }
    }
}

extend<T: Clone, A: Allocator> Box<T, A> as Clone {
    pub const fn clone(self: &Box<T, A>) Box<T, A> {
        return Box::<T, A>::new_in(self.alloc, (unsafe self.ptr[0]).clone());
    }
}

extend<T: Eq, A: Allocator> Box<T, A> as Eq {
    spec fn equiv(self: &Box<T, A>, other: &Box<T, A>) bool {
        return T::equiv(self.get(), other.get());
    }

    lemma equiv_refl(a: &Box<T, A>) {
        T::equiv_refl(a.get());
    }

    lemma equiv_sym(a: &Box<T, A>, b: &Box<T, A>) {
        T::equiv_sym(a.get(), b.get());
    }

    lemma equiv_trans(a: &Box<T, A>, b: &Box<T, A>, c: &Box<T, A>) {
        T::equiv_trans(a.get(), b.get(), c.get());
    }

    pub const fn eq(self: &Box<T, A>, other: &Box<T, A>) bool {
        return *self.get() == *other.get();
    }
}

extend<T: Hash, A: Allocator> Box<T, A> as Hash {
    spec fn hash_chunks(self: &Box<T, A>) Seq<Seq<u8>> {
        return self.get().hash_chunks();
    }

    lemma hash_equiv(a: &Box<T, A>, b: &Box<T, A>) {
        T::hash_equiv(a.get(), b.get());
    }

    pub fn hash_into<H: Hasher>(self: &Box<T, A>, h: &mut H) {
        self.get().hash_into(h);
    }
}

extend<T: Default, A: Allocator + Default> Box<T, A> as Default {
    pub const fn default() Box<T, A> {
        return Box::<T, A>::new(T::default());
    }
}
