// Target cache-line sizing constants and `CachePadded<T>` for avoiding false sharing across cores.
// `CACHE_LINE_SIZE` is 128 bytes on Apple Silicon (macOS/iOS aarch64) and 64 bytes on all other targets.

/// Target L1 data cache line size in bytes (128 on macOS/iOS aarch64, 64 elsewhere).
@platform(macos | ios)
@arch(aarch64)
pub const CACHE_LINE_SIZE: usize = 128;

/// Target L1 data cache line size in bytes (128 on macOS/iOS aarch64, 64 elsewhere).
@platform(macos | ios)
@arch(!aarch64)
pub const CACHE_LINE_SIZE: usize = 64;

/// Target L1 data cache line size in bytes (128 on macOS/iOS aarch64, 64 elsewhere).
@platform(linux | android | windows | wasm)
pub const CACHE_LINE_SIZE: usize = 64;

/// Minimum byte stride between concurrently written objects to prevent false sharing.
pub const DESTRUCTIVE_INTERFERENCE_SIZE: usize = CACHE_LINE_SIZE;

/// Maximum contiguous byte span recommended to promote true sharing within one cache line.
pub const CONSTRUCTIVE_INTERFERENCE_SIZE: usize = CACHE_LINE_SIZE;

/// Wrapper aligning and padding `T` to [`DESTRUCTIVE_INTERFERENCE_SIZE`] bytes to prevent false sharing.
@align(DESTRUCTIVE_INTERFERENCE_SIZE as u32)
pub struct CachePadded<T> {
    value: T,
}

extend<T> CachePadded<T> {
    /// Wrap `value` in a cache-line-aligned container.
    @always_inline
    pub const fn new(value: T) CachePadded<T>
        panics if false
    {
        return CachePadded::<T> { value: value };
    }

    /// Consume the wrapper and return the inner value.
    @always_inline
    pub const fn into_inner(self: Self) T
        panics if false
    {
        let p: *const T = &self.value;
        let v = unsafe *p;
        forget(self);
        return v;
    }

    /// Return a shared reference to the inner value.
    @always_inline
    pub const fn get(self: &Self) &T
        panics if false
    {
        return &self.value;
    }

    /// Return a mutable reference to the inner value.
    @always_inline
    pub const fn get_mut(self: &mut Self) &mut T
        panics if false
    {
        return &mut self.value;
    }

    /// Return a raw const pointer to the inner value.
    @always_inline
    pub const fn as_ptr(self: &Self) *const T
        panics if false
    {
        return &self.value;
    }

    /// Return a raw mutable pointer to the inner value.
    @always_inline
    pub const fn as_mut_ptr(self: &mut Self) *mut T
        panics if false
    {
        return &mut self.value;
    }
}

extend<T> CachePadded<T> as Deref<T> {
    pub fn deref(self: &CachePadded<T>) &T
        panics if false
    {
        return &self.value;
    }
}

extend<T> CachePadded<T> as DerefMut<T> {
    pub fn deref_mut(self: &mut CachePadded<T>) &mut T
        panics if false
    {
        return &mut self.value;
    }
}

extend<T: Copy> CachePadded<T> as Copy {}

extend<T: Clone> CachePadded<T> as Clone {
    pub fn clone(self: &CachePadded<T>) CachePadded<T> {
        return CachePadded::<T> { value: self.value.clone() };
    }
}

extend<T: Default> CachePadded<T> as Default {
    pub fn default() CachePadded<T> {
        return CachePadded::<T> { value: T::default() };
    }
}

extend<T: Eq> CachePadded<T> as Eq {
    spec fn equiv(self: &CachePadded<T>, other: &CachePadded<T>) bool {
        return T::equiv(&self.value, &other.value);
    }

    pub fn eq(self: &CachePadded<T>, other: &CachePadded<T>) bool {
        return self.value == other.value;
    }

    lemma equiv_refl(a: &CachePadded<T>) {
        T::equiv_refl(&a.value);
    }

    lemma equiv_sym(a: &CachePadded<T>, b: &CachePadded<T>) {
        T::equiv_sym(&a.value, &b.value);
    }

    lemma equiv_trans(a: &CachePadded<T>, b: &CachePadded<T>, c: &CachePadded<T>) {
        T::equiv_trans(&a.value, &b.value, &c.value);
    }
}

extend<T: Format> CachePadded<T> as Format {
    pub fn fmt(self: &CachePadded<T>) String {
        return self.value.fmt();
    }
}
