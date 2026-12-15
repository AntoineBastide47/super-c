// Sparse record patches (`Patch<T>`) and metadata-driven projections (`Projected<T>`) built over
// Super-C's generative structs and compile-time reflection (`Reflect::fields_of`, `Reflect::fields`).
// Import with `import std::patch;` or `import std::patch as *;`.

struct FieldPtrs<T> {
    inline for f in Reflect::fields_of::<T>() {
        pub f.name: *mut u8,
    }
}

struct FieldConstPtrs<T> {
    inline for f in Reflect::fields_of::<T>() {
        pub f.name: *const u8,
    }
}

@always_inline
const fn addr_mut<A>(x: &mut A) *mut u8 {
    return (x as *mut A) as *mut u8;
}

@always_inline
const fn addr_const<A>(x: &A) *const u8 {
    return (x as *const A) as *const u8;
}

@always_inline
pub(package) const fn opt_is_some<V>(o: &Option<V>) bool {
    return o.is_some();
}

@always_inline
pub(package) unsafe const fn apply_slot<V>(slot_ptr: *mut u8, dst: &mut V) {
    let slot = unsafe &mut *(slot_ptr as *mut Option<V>);
    if let Some(v) = slot.take() {
        *dst = v;
    }
}

@always_inline
unsafe const fn apply_slot_ref<V: Copy>(slot_ptr: *const u8, dst: &mut V) {
    let slot = unsafe &*(slot_ptr as *const Option<V>);
    switch *slot {
        Some(v) => {
            *dst = v;
        },
        None => {},
    }
}

@always_inline
unsafe const fn set_slot_copy<V: Copy>(slot_ptr: *mut u8, src: &V) {
    let slot = unsafe &mut *(slot_ptr as *mut Option<V>);
    *slot = Some(*src);
}

@always_inline
pub(package) unsafe const fn merge_slot<V>(dst: &mut Option<V>, src_ptr: *mut u8) {
    let src = unsafe &mut *(src_ptr as *mut Option<V>);
    if let Some(v) = src.take() {
        *dst = Some(v);
    }
}

/// A sparse patch over struct `T` where every field `f` of `T` becomes `Option<f.type>`.
/// Omitted (`None`) fields leave the target field unchanged when applied; `Some(v)` replaces it.
pub struct Patch<T> {
    inline for f in Reflect::fields_of::<T>() {
        pub f.name: Option<f.type>,
    }
}

extend<T> Patch<T> {
    /// An empty patch with every field set to `None`.
    pub fn empty() Self {
        return Self {
            inline for f in Reflect::fields_of::<T>() {
                f.name: None,
            }
        };
    }

    /// True when every field of the patch is `None`.
    pub fn is_empty(self: &Self) bool {
        let mut empty = true;
        inline for f in Reflect::fields(self) {
            if opt_is_some(&f.value) {
                empty = false;
            }
        }
        return empty;
    }

    /// Apply every `Some` field of `self` into `dst` (works for `Copy` and owning fields alike).
    pub fn apply(self: Self, dst: &mut T) {
        let mut me = self;
        let mut ptrs = Uninit::<FieldPtrs<T>> { none: 0 };
        let bp = ((&mut ptrs.value) as *mut FieldPtrs<T>) as *mut *mut u8;
        inline for pf in Reflect::fields(&mut me) {
            unsafe bp[pf.index] = addr_mut(&mut pf.value);
        }
        inline for df in Reflect::fields(dst) {
            unsafe apply_slot(unsafe bp[df.index], &mut df.value);
        }
    }

    /// Overlay `other` onto `self`: every `Some` field in `other` replaces the field in `self`.
    pub fn merge(self: &mut Self, other: Self) {
        let mut src = other;
        let mut ptrs = Uninit::<FieldPtrs<T>> { none: 0 };
        let bp = ((&mut ptrs.value) as *mut FieldPtrs<T>) as *mut *mut u8;
        inline for of in Reflect::fields(&mut src) {
            unsafe bp[of.index] = addr_mut(&mut of.value);
        }
        inline for sf in Reflect::fields(self) {
            unsafe merge_slot(&mut sf.value, unsafe bp[sf.index]);
        }
    }
}

/// Build a full patch carrying every field of a `Copy` struct `v` wrapped in `Some`.
pub fn patch_from<T: Copy>(v: &T) Patch<T> {
    let mut out = Patch::<T>::empty();
    let mut ptrs = Uninit::<FieldPtrs<T>> { none: 0 };
    let bp = ((&mut ptrs.value) as *mut FieldPtrs<T>) as *mut *mut u8;
    inline for pf in Reflect::fields(&mut out) {
        unsafe bp[pf.index] = addr_mut(&mut pf.value);
    }
    inline for vf in Reflect::fields(v) {
        unsafe set_slot_copy(unsafe bp[vf.index], &vf.value);
    }
    return out;
}

/// Apply a `Copy`-field patch into `dst` by shared reference, leaving `patch` usable.
pub fn apply_ref<T: Copy>(patch: &Patch<T>, dst: &mut T) {
    let mut ptrs = Uninit::<FieldConstPtrs<T>> { none: 0 };
    let bp = ((&mut ptrs.value) as *mut FieldConstPtrs<T>) as *mut *const u8;
    inline for pf in Reflect::fields(patch) {
        unsafe bp[pf.index] = addr_const(&pf.value);
    }
    inline for df in Reflect::fields(dst) {
        unsafe apply_slot_ref(unsafe bp[df.index], &mut df.value);
    }
}

/// A struct projection over `T` containing only fields tagged `@reflect(project)`.
pub struct Projected<T> {
    inline for f in Reflect::fields_of::<T>() {
        if f.has_meta("project") {
            pub f.name: f.type,
        }
    }
}

extend<T> Projected<T> {
    /// Extract all `@reflect(project)` fields from `v` (for `Copy` projected fields).
    pub fn from_ref(v: &T) Self {
        return Self {
            inline for f in Reflect::fields(v) {
                if f.has_meta("project") {
                    f.name: f.value,
                }
            }
        };
    }
}
