// Sparse struct patches (`Patch<T>`) and metadata-driven projections (`Projected<T>`).
// Generated via compile-time reflection (`Reflect::fields_of`, `Reflect::fields`) with zero
// runtime schema overhead; works for both `Copy` and owning struct fields.

// Mirror struct holding mutable byte pointers to each `Option<Field>` slot inside a `Patch<T>`.
struct FieldPtrs<T> {
    inline for f in Reflect::fields_of::<T>() {
        pub f.name: *mut u8,
    }
}

// Mirror struct holding const byte pointers to each `Option<Field>` slot inside a `&Patch<T>`.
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
pub(package) unsafe const fn apply_slot<V>(slot_ptr: *mut u8, dst: &mut V) {
    let slot = &mut *(slot_ptr as *mut Option<V>);
    if let Some(v) = slot.take() {
        *dst = v;
    }
}

@always_inline
unsafe const fn apply_slot_ref<V: Copy>(slot_ptr: *const u8, dst: &mut V) {
    let slot = &*(slot_ptr as *const Option<V>);
    switch *slot {
        Some(v) => {
            *dst = v;
        },
        None => {},
    }
}

@always_inline
unsafe const fn set_slot_copy<V: Copy>(slot_ptr: *mut u8, src: &V) {
    let slot = &mut *(slot_ptr as *mut Option<V>);
    *slot = Some(*src);
}

@always_inline
pub(package) unsafe const fn merge_slot<V>(dst: &mut Option<V>, src_ptr: *mut u8) {
    let src = &mut *(src_ptr as *mut Option<V>);
    if let Some(v) = src.take() {
        *dst = Some(v);
    }
}

/// Sparse update record over struct `T` with every field `f` wrapped in `Option<f.type>`.
///
/// Note: `Some(v)` replaces the corresponding field on apply; `None` leaves it unchanged.
pub struct Patch<T> {
    inline for f in Reflect::fields_of::<T>() {
        pub f.name: Option<f.type>,
    }
}

extend<T> Patch<T> {
    /// Return a patch with every field initialized to `None`.
    pub fn empty() Self {
        return Self {
            inline for f in Reflect::fields_of::<T>() {
                f.name: None,
            }
        };
    }

    /// Return `true` if every field in this patch is `None`.
    pub fn is_empty(self: &Self) bool {
        let mut empty = true;
        inline for f in Reflect::fields(self) {
            if f.value.is_some() {
                empty = false;
            }
        }
        return empty;
    }

    /// Move every `Some` field from `self` into `dst`, leaving `None` fields untouched.
    ///
    /// Ownership: consumes `self` so both `Copy` and non-`Copy` owning fields transfer cleanly.
    pub fn apply(self: Self, dst: &mut T) {
        let mut me = self;
        let mut ptrs = Uninit::<FieldPtrs<T>> { none: 0 };
        let bp = ((&mut ptrs.value) as *mut FieldPtrs<T>) as *mut *mut u8;
        inline for pf in Reflect::fields(&mut me) {
            // Safety: `pf.index` is the exact field index in `FieldPtrs<T>`, matching `dst`.
            unsafe bp[pf.index] = addr_mut(&mut pf.value);
        }
        inline for df in Reflect::fields(dst) {
            unsafe apply_slot(unsafe bp[df.index], &mut df.value);
        }
    }

    /// Overlay every `Some` field of `other` onto `self`, replacing prior values.
    ///
    /// Ownership: consumes `other`.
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

/// Construct a full [`Patch`] populated with `Some` copies of every field in `v`.
pub fn patch_from<T: Copy>(v: &T) Patch<T> {
    let mut out = Patch::<T>::empty();
    let mut ptrs = Uninit::<FieldPtrs<T>> { none: 0 };
    let bp = ((&mut ptrs.value) as *mut FieldPtrs<T>) as *mut *mut u8;
    inline for pf in Reflect::fields(&mut out) {
        unsafe bp[pf.index] = addr_mut(&mut pf.value);
    }
    inline for vf in Reflect::fields(v) {
        unsafe set_slot_copy(bp[vf.index], &vf.value);
    }
    return out;
}

/// Apply a `Copy`-field [`Patch`] into `dst` by shared reference, keeping `patch` reusable.
pub fn apply_ref<T: Copy>(patch: &Patch<T>, dst: &mut T) {
    let mut ptrs = Uninit::<FieldConstPtrs<T>> { none: 0 };
    let bp = ((&mut ptrs.value) as *mut FieldConstPtrs<T>) as *mut *const u8;
    inline for pf in Reflect::fields(patch) {
        unsafe bp[pf.index] = addr_const(&pf.value);
    }
    inline for df in Reflect::fields(dst) {
        unsafe apply_slot_ref(bp[df.index], &mut df.value);
    }
}

/// Struct projection over `T` containing only fields annotated with `@reflect(project)`.
pub struct Projected<T> {
    inline for f in Reflect::fields_of::<T>() {
        if f.has_meta("project") {
            pub f.name: f.type,
        }
    }
}

extend<T> Projected<T> {
    /// Copy all `@reflect(project)` fields out of `v` into a [`Projected`] value.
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
