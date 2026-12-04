// Box<T, A = Global>: a single heap-allocated, owned value, released through allocator `A`. Monomorphized
// per (element type, allocator); the allocation is sized with `sizeof(T)` and aligned with `alignof(T)`.
// Auto-`Free` (releases the allocation through `A` and deep-frees the value at scope exit). The allocator is
// stored in the box (zero bytes when it is the zero-sized `Global`, so a `Box<T>` is exactly one pointer).
// `new()` uses a default-constructed allocator; pass a stateful one (an arena/pool handle) with `new_in`, or
// pick a non-default zero-sized allocator with a turbofish: `Box::<T, MyAlloc>::new(v)`.

import std::spec::seq as *;

/// An owned heap allocation of one T through allocator A; freeing the box frees the value.
pub struct Box<T, A: Allocator = Global>
    invariant sizeof(T) == 0 || block(self.ptr).len() == 1 && A::owns(self.ptr, sizeof(T), alignof(T))
{
    @owned
    ptr: *mut T, // owns one T (private)
    alloc: A, // the allocator the block was obtained through (private; zero-sized for Global)
}

// A Box owns its value, so it is Send / Sync when the value and allocator are (the owned pointer would
// otherwise make it structurally neither).
unsafe extend<T: Send, A: Allocator + Send> Box<T, A> as Send {}

unsafe extend<T: Sync, A: Allocator + Sync> Box<T, A> as Sync {}

extend<T, A: Allocator> Box<T, A> {
    /// Allocate through an explicit allocator value (a stateful arena/pool handle, or a zero-sized tag).
    pub const fn new_in(alloc: A, value: T) Box<T, A>
        ensures |r| unsafe r.ptr[0] == value
    {
        let mut a = alloc;
        // A zero-sized value occupies no bytes: the aligned sentinel, no allocator call.
        let p = if sizeof(T) == 0 {
            dangling::<T>()
        } else {
            (unsafe a.alloc(sizeof(T), alignof(T))) as *mut T
        };
        unsafe p[0] = value;
        return Box::<T, A> { ptr: p, alloc: a };
    }

    /// The boxed value.
    pub const fn get(self: &Box<T, A>) &T {
        return unsafe &self.ptr[0];
    }

    /// Frees the current value, then stores `value` (the box takes ownership of it).
    pub const fn set(self: &mut Box<T, A>, value: T) {
        // A store through the raw pointer frees nothing, so the current value is freed here.
        unsafe self.ptr[0].free();
        unsafe self.ptr[0] = value;
    }

    /// Overwrite the contents, returning the previous value.
    pub const fn replace(self: &mut Box<T, A>, value: T) T {
        let old = unsafe self.ptr[0];
        unsafe self.ptr[0] = value;
        return old;
    }

    /// Raw read-only pointer to the value; valid until the box is freed.
    pub const fn as_ptr(self: &Box<T, A>) *const T {
        return self.ptr;
    }

    /// Allocate a new box (through a copy of the same allocator) holding `f` applied to this box's value.
    /// `f` BORROWS the value (`&T`): the box keeps owning it, so `f` must not consume it (a Free value
    /// passed by value would be freed by `f` and again by the box).
    pub const fn map<U, F: fn(&T) U>(self: &Box<T, A>, f: F) Box<U, A> {
        return Box::<U, A>::new_in(self.alloc, f(self.get()));
    }
}

// Convenience constructor for a default-constructible allocator (`Global`, or any zero-sized tag).
extend<T, A: Allocator + Default> Box<T, A> {
    /// Box `value` through the default allocator. Panics: allocation failure.
    pub const fn new(value: T) Box<T, A> {
        return Box::<T, A>::new_in(A::default(), value);
    }
}

// Auto-deref: `b.len()` on a `Box<String>` dispatches to `String::len` through `deref`; a `&mut self`
// method goes through `deref_mut` and needs a `mut` binding. Box's own methods (get/set/free/..) win.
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

// Free the allocation AND deep-free the boxed value. Auto-`Free`: a `Box` is released at scope exit. Sound
// because `get` returns a borrow (`&T`) rather than a sharing copy, so the box is the only owner of the
// value. The inner `.free()` is a no-op when `T` isn't a Free type. A Box is never null (`zeroed`
// cannot build one, and the checker rejects a `free` that would leave one to be freed again), so
// freeing it leaves nothing behind.
extend<T, A: Allocator> Box<T, A> as Free {
    pub fn free(self: &mut Box<T, A>) {
        // Free the boxed value (no-op if T isn't Free).
        self.ptr.free();
        if sizeof(T) != 0 {
            // A zero-sized value's sentinel was never allocated.
            unsafe self.alloc.dealloc(self.ptr, sizeof(T), alignof(T));
        }
    }
}

// Conditional conformances: a Box is Clone/Eq/Hash exactly when its contents are.
extend<T: Clone, A: Allocator> Box<T, A> as Clone {
    /// A fresh allocation (same allocator) holding an independent clone of the value.
    pub const fn clone(self: &Box<T, A>) Box<T, A> {
        return Box::<T, A>::new_in(self.alloc, (unsafe self.ptr[0]).clone());
    }
}

extend<T: Eq, A: Allocator> Box<T, A> as Eq {
    /// Equivalent values.
    spec fn equiv(self: &Box<T, A>, other: &Box<T, A>) bool {
        return T::equiv(&unsafe self.ptr[0], &unsafe other.ptr[0]);
    }

    lemma equiv_refl(a: &Box<T, A>) {
        T::equiv_refl(&unsafe a.ptr[0]);
    }

    lemma equiv_sym(a: &Box<T, A>, b: &Box<T, A>) {
        T::equiv_sym(&unsafe a.ptr[0], &unsafe b.ptr[0]);
    }

    lemma equiv_trans(a: &Box<T, A>, b: &Box<T, A>, c: &Box<T, A>) {
        T::equiv_trans(&unsafe a.ptr[0], &unsafe b.ptr[0], &unsafe c.ptr[0]);
    }

    pub const fn eq(self: &Box<T, A>, other: &Box<T, A>) bool {
        return unsafe self.ptr[0] == unsafe other.ptr[0];
    }
}

extend<T: Hash, A: Allocator> Box<T, A> as Hash {
    /// The payload's.
    spec fn hash_chunks(self: &Box<T, A>) Seq<Seq<u8>> {
        return (unsafe self.ptr[0]).hash_chunks();
    }

    lemma hash_equiv(a: &Box<T, A>, b: &Box<T, A>) {
        T::hash_equiv(&unsafe a.ptr[0], &unsafe b.ptr[0]);
    }

    pub fn hash_into<H: Hasher>(self: &Box<T, A>, h: &mut H) {
        (unsafe self.ptr[0]).hash_into(h);
    }
}

extend<T: Default, A: Allocator + Default> Box<T, A> as Default {
    pub const fn default() Box<T, A> {
        return Box::<T, A>::new(T::default());
    }
}
