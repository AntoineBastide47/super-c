// Target cache-line sizing constants and `CachePadded<T>` for avoiding false sharing across CPU cores.
// Import with `import std::mem::cache;`.

/// L1 data cache line size in bytes for the compilation target (128 on Apple Silicon macOS/iOS, 64 elsewhere).
@platform(macos | ios)
@arch(aarch64)
pub const CACHE_LINE_SIZE: usize = 128;

/// L1 data cache line size in bytes for the compilation target (128 on Apple Silicon macOS/iOS, 64 elsewhere).
@platform(macos | ios)
@arch(!aarch64)
pub const CACHE_LINE_SIZE: usize = 64;

/// L1 data cache line size in bytes for the compilation target (128 on Apple Silicon macOS/iOS, 64 elsewhere).
@platform(linux | android | windows | wasm)
pub const CACHE_LINE_SIZE: usize = 64;

/// Minimum offset in bytes between two concurrently written objects to avoid false sharing.
pub const DESTRUCTIVE_INTERFERENCE_SIZE: usize = CACHE_LINE_SIZE;

/// Maximum size in bytes of contiguous memory to promote true sharing in one cache line.
pub const CONSTRUCTIVE_INTERFERENCE_SIZE: usize = CACHE_LINE_SIZE;

/// Aligns and pads `T` to `DESTRUCTIVE_INTERFERENCE_SIZE` bytes so adjacent values in a struct or
/// array occupy distinct cache lines and do not false-share across cores.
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

    /// Shared reference to the inner value.
    @always_inline
    pub const fn get(self: &Self) &T
        panics if false
    {
        return &self.value;
    }

    /// Mutable reference to the inner value.
    @always_inline
    pub const fn get_mut(self: &mut Self) &mut T
        panics if false
    {
        return &mut self.value;
    }

    /// Raw const pointer to the inner value.
    @always_inline
    pub const fn as_ptr(self: &Self) *const T
        panics if false
    {
        return &self.value;
    }

    /// Raw mutable pointer to the inner value.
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
