// Single-threaded interior mutability containers built on `UnsafeCell`: `Cell<T>` moves whole
// values in and out, `RefCell<T>` enforces dynamic shared/exclusive borrow checking via RAII guards,
// and `OnceCell<T>` initializes at most once through a shared reference.
// None of these types is `Sync`; each is `Send` when `T` is `Send`. Every operation is O(1) and
// allocates nothing.

/// Single-threaded mutable memory location whose value is moved or copied whole through `&self`.
pub struct Cell<T> {
    value: UnsafeCell<T>,
}

/// Single-threaded mutable container with runtime-checked shared ([`Ref`]) and exclusive ([`RefMut`]) borrows.
pub struct RefCell<T> {
    // 0: unborrowed; n > 0: n shared `Ref` guards; -1: one exclusive `RefMut` guard.
    state: Cell<isize>,
    value: UnsafeCell<T>,
}

/// RAII guard for a shared borrow of a [`RefCell`]. Releases the borrow on drop.
pub struct Ref<'a, T> {
    cell: &'a RefCell<T>,
}

/// RAII guard for an exclusive mutable borrow of a [`RefCell`]. Releases the borrow on drop.
pub struct RefMut<'a, T> {
    cell: &'a RefCell<T>,
}

/// Single-threaded cell that can be written at most once through `&self` and read thereafter.
pub struct OnceCell<T> {
    value: UnsafeCell<Option<T>>,
}

@always_inline
const fn borrow_step(s: isize) (bool, isize)
    ensures |r| r.0 == (s >= 0 && s < isize::MAX)
    ensures |r| r.0 ==> r.1 as int == s as int + 1 && r.1 > 0
    ensures |r| !r.0 ==> r.1 == s
{
    // Wrapping add turns `isize::MAX + 1` negative so overflow rejects the borrow cleanly.
    let n = s.wrapping_add(1);
    if n <= 0 {
        return (false, s);
    }
    return (true, n);
}

@always_inline
const fn borrow_mut_step(s: isize) (bool, isize)
    ensures |r| r.0 == (s == 0)
    ensures |r| r.0 ==> r.1 == -1
    ensures |r| !r.0 ==> r.1 == s
{
    if s != 0 {
        return (false, s);
    }
    return (true, -1);
}

@always_inline
const fn release_shared_step(s: isize) isize
    ensures |r| s > 0 ==> r as int == s as int - 1 && r >= 0
    ensures |r| s <= 0 ==> r == s
{
    if s > 0 {
        return s - 1;
    }
    return s;
}

@always_inline
const fn release_exclusive_step() isize
    ensures |r| r == 0
{
    return 0;
}

lemma refcell_counter_laws(s: isize)
    requires s >= -1
    ensures borrow_mut_step(s).0 ==> !borrow_step(borrow_mut_step(s).1).0 && !borrow_mut_step(borrow_mut_step(s).1).0
    ensures borrow_step(s).0 ==> !borrow_mut_step(borrow_step(s).1).0 && release_shared_step(borrow_step(s).1) == s
    ensures !borrow_step(-1).0 && !borrow_step(isize::MAX).0
    ensures release_exclusive_step() == 0
{}

extend<T> Cell<T> {
    /// Specification value currently stored in the cell.
    pub spec fn val(self: &Cell<T>) T {
        return unsafe *self.value.get();
    }

    /// Create a cell holding `value`.
    pub const fn new(value: T) Cell<T>
        panics if false
    {
        return Cell::<T> { value: UnsafeCell::<T>::new(value) };
    }

    /// Replace the stored value with `value` and drop the previous value after the store completes.
    pub const fn set(self: &Cell<T>, value: T)
        panics if false
    {
        let _old = self.replace(value);
    }

    /// Replace the stored value with `value` and return the previous value.
    pub const fn replace(self: &Cell<T>, value: T) T
        panics if false
    {
        let p = self.value.get();
        let old = unsafe *p;
        unsafe *p = value;
        return old;
    }

    /// Swap the stored values of `self` and `other` (no-op if both point to the same cell).
    pub const fn swap(self: &Cell<T>, other: &Cell<T>)
        panics if false
    {
        let a = self.value.get();
        let b = other.value.get();
        if a == b {
            return;
        }
        unsafe {
            let t = *a;
            *a = *b;
            *b = t;
        }
    }

    /// Consume the cell and return its inner value.
    pub const fn into_inner(self: Cell<T>) T
        ensures |r| r == old(self.val())
    {
        let v = unsafe *self.value.get();
        forget(self);
        return v;
    }

    /// Return a mutable reference to the inner value without runtime checks.
    pub const fn get_mut(self: &mut Cell<T>) &mut T
        panics if false
    {
        return &mut unsafe *self.value.get();
    }

    /// View a mutable reference `&mut T` as `&Cell<T>` for the same lifetime.
    pub const fn from_mut<'a>(r: &'a mut T) &'a Cell<T>
        panics if false
    {
        static_assert(sizeof(Cell<T>) == sizeof(T) && alignof(Cell<T>) == alignof(T), "Cell<T> has the layout of T");
        return unsafe &*((r as *mut T) as *const Cell<T>);
    }
}

extend<T: Copy> Cell<T> {
    /// Return a copy of the stored value.
    pub const fn get(self: &Cell<T>) T
        ensures |r| r == self.val()
    {
        return unsafe *self.value.get();
    }
}

extend<T: Default> Cell<T> {
    /// Return the stored value, replacing it with `T::default()`.
    pub fn take(self: &Cell<T>) T
        panics if false
    {
        return self.replace(T::default());
    }
}

extend<T> RefCell<T> {
    /// Specification borrow state: `0` when free, positive for active shared borrows, `-1` for exclusive.
    pub spec fn borrow_state(self: &RefCell<T>) isize {
        return self.state.val();
    }

    /// Create an unborrowed `RefCell` holding `value`.
    pub const fn new(value: T) RefCell<T>
        panics if false
    {
        return RefCell::<T> { state: Cell::<isize>::new(0), value: UnsafeCell::<T>::new(value) };
    }

    /// Immutably borrow the inner value until the returned [`Ref`] guard drops.
    ///
    /// Panics: the value is currently mutably borrowed or shared borrows reach `isize::MAX`.
    pub const fn borrow(self: &RefCell<T>) Ref<T>
        panics if self.borrow_state() < 0 || self.borrow_state() == isize::MAX
    {
        return switch self.try_borrow() {
            Some(r) => r,
            None => panic("RefCell: already mutably borrowed"),
        };
    }

    /// Immutably borrow the inner value, returning `None` if a mutable borrow is active or the count overflows.
    pub const fn try_borrow(self: &RefCell<T>) Option<Ref<T>>
        ensures |r| r.is_some() == (old(self.borrow_state()) >= 0 && old(self.borrow_state()) < isize::MAX)
    {
        let (ok, next) = borrow_step(self.state.get());
        if !ok {
            return None;
        }
        self.state.set(next);
        return Some(Ref::<T>::hold(self));
    }

    /// Mutably borrow the inner value until the returned [`RefMut`] guard drops.
    ///
    /// Panics: any shared or mutable borrow is currently active.
    pub const fn borrow_mut(self: &RefCell<T>) RefMut<T>
        panics if self.borrow_state() != 0
    {
        return switch self.try_borrow_mut() {
            Some(r) => r,
            None => panic("RefCell: already borrowed"),
        };
    }

    /// Mutably borrow the inner value, returning `None` if any borrow is currently active.
    pub const fn try_borrow_mut(self: &RefCell<T>) Option<RefMut<T>>
        ensures |r| r.is_some() == (old(self.borrow_state()) == 0)
    {
        let (ok, next) = borrow_mut_step(self.state.get());
        if !ok {
            return None;
        }
        self.state.set(next);
        return Some(RefMut::<T>::hold(self));
    }

    /// Replace the inner value with `value` and return the old value.
    ///
    /// Panics: the cell is currently borrowed.
    pub const fn replace(self: &RefCell<T>, value: T) T
        panics if self.borrow_state() != 0
    {
        let mut g = self.borrow_mut();
        return replace(g.deref_mut(), value);
    }

    /// Replace the inner value with the result of `f(&mut value)` and return the old value.
    ///
    /// Panics: the cell is already borrowed or `f` attempts to borrow it reentrantly.
    pub fn replace_with<F: fn move(&mut T) T>(self: &RefCell<T>, f: F) T
        panics if true
    {
        let mut g = self.borrow_mut();
        let next = f(g.deref_mut());
        return replace(g.deref_mut(), next);
    }

    /// Swap the inner values of `self` and `other`.
    ///
    /// Panics: either cell is currently borrowed, or `self` and `other` are the same cell.
    pub const fn swap(self: &RefCell<T>, other: &RefCell<T>)
        panics if true
    {
        // Acquiring both exclusive guards guarantees disjointness and absence of active borrows.
        let _a = self.borrow_mut();
        let _b = other.borrow_mut();
        let a = self.value.get();
        let b = other.value.get();
        unsafe {
            let t = *a;
            *a = *b;
            *b = t;
        }
    }

    /// Consume the cell and return its inner value.
    pub const fn into_inner(self: RefCell<T>) T
        panics if false
    {
        let v = unsafe *self.value.get();
        forget(self);
        return v;
    }

    /// Return a mutable reference to the inner value without runtime checks.
    pub const fn get_mut(self: &mut RefCell<T>) &mut T
        panics if false
    {
        return &mut unsafe *self.value.get();
    }

    const fn value_ptr(self: &RefCell<T>) *mut T
        panics if false
    {
        return self.value.get();
    }

    const fn release_shared(self: &RefCell<T>)
        panics if false
    {
        self.state.set(release_shared_step(self.state.get()));
    }

    const fn release_exclusive(self: &RefCell<T>)
        panics if false
    {
        self.state.set(release_exclusive_step());
    }
}

extend<T: Default> RefCell<T> {
    /// Return the stored value, leaving `T::default()` in its place.
    ///
    /// Panics: the cell is currently borrowed.
    pub fn take(self: &RefCell<T>) T
        panics if true
    {
        return self.replace(T::default());
    }
}

extend<T> OnceCell<T> {
    /// Specification optional value currently stored in the cell.
    pub spec fn val(self: &OnceCell<T>) Option<T> {
        return unsafe *self.value.get();
    }

    /// Create an empty `OnceCell`.
    pub const fn new() OnceCell<T>
        panics if false
    {
        return OnceCell::<T> { value: UnsafeCell::<Option<T>>::new(Option::<T>::None) };
    }

    /// Return a shared reference to the initialized value, or `None` if empty.
    pub const fn get(self: &OnceCell<T>) Option<&T>
        ensures |r| r.is_some() == self.val().is_some()
    {
        return switch unsafe &*self.value.get() {
            Some(v) => Some(v),
            None => Option::<&T>::None,
        };
    }

    /// Return a mutable reference to the initialized value, or `None` if empty.
    pub const fn get_mut(self: &mut OnceCell<T>) Option<&mut T>
        panics if false
    {
        return switch &mut unsafe *self.value.get() {
            Some(v) => Some(v),
            None => Option::<&mut T>::None,
        };
    }

    /// Initialize the cell with `value` if empty, or return `Err(value)` if already set.
    pub const fn set(self: &OnceCell<T>, value: T) Result<Unit, T>
        ensures |r| r.is_ok() == !old(self.val().is_some())
    {
        if (unsafe &*self.value.get()).is_some() {
            return Err(value);
        }
        unsafe *self.value.get() = Some(value);
        return Ok(Unit {});
    }

    /// Return a reference to the value, initializing it with `f()` first if empty.
    ///
    /// Panics: `f` reentrantly initializes the same cell.
    pub fn get_or_init<F: fn move() T>(self: &OnceCell<T>, f: F) &T
        panics if true
    {
        if self.get().is_none() {
            let v = f();
            if self.get().is_some() {
                panic("OnceCell: reentrant initialization");
            }
            unsafe *self.value.get() = Some(v);
        }
        return self.get().unwrap();
    }

    /// Take the value out of the cell, leaving it empty.
    pub const fn take(self: &mut OnceCell<T>) Option<T>
        panics if false
    {
        return (unsafe *self.value.get()).take();
    }

    /// Consume the cell and return its inner `Option<T>`.
    pub const fn into_inner(self: OnceCell<T>) Option<T>
        ensures |r| r == old(self.val())
    {
        let v = unsafe *self.value.get();
        forget(self);
        return v;
    }
}

extend<T> Ref<T> {
    const fn hold(cell: &RefCell<T>) Ref<T>
        panics if false
    {
        return Ref::<T> { cell: cell };
    }
}

extend<T> RefMut<T> {
    const fn hold(cell: &RefCell<T>) RefMut<T>
        panics if false
    {
        return RefMut::<T> { cell: cell };
    }
}

extend<T> Ref<T> as Deref<T> {
    pub fn deref(self: &Ref<T>) &T
        panics if false
    {
        return unsafe &*self.cell.value_ptr();
    }
}

extend<T> Ref<T> as Free {
    pub fn free(self: &mut Ref<T>)
        panics if false
    {
        self.cell.release_shared();
    }
}

extend<T> RefMut<T> as Deref<T> {
    pub fn deref(self: &RefMut<T>) &T
        panics if false
    {
        return unsafe &*self.cell.value_ptr();
    }
}

extend<T> RefMut<T> as DerefMut<T> {
    pub fn deref_mut(self: &mut RefMut<T>) &mut T
        panics if false
    {
        return &mut unsafe *self.cell.value_ptr();
    }
}

extend<T> RefMut<T> as Free {
    pub fn free(self: &mut RefMut<T>)
        panics if false
    {
        self.cell.release_exclusive();
    }
}

extend<T: Copy> Cell<T> as Clone {
    pub fn clone(self: &Cell<T>) Cell<T> {
        return Cell::<T>::new(self.get());
    }
}

extend<T: Default> Cell<T> as Default {
    pub fn default() Cell<T> {
        return Cell::<T>::new(T::default());
    }
}

extend<T: Copy + Eq> Cell<T> as Eq {
    spec fn equiv(self: &Cell<T>, other: &Cell<T>) bool {
        return T::equiv(&unsafe *self.value.get(), &unsafe *other.value.get());
    }

    pub fn eq(self: &Cell<T>, other: &Cell<T>) bool {
        return self.get() == other.get();
    }

    lemma equiv_refl(a: &Cell<T>) {
        T::equiv_refl(&unsafe *a.value.get());
    }

    lemma equiv_sym(a: &Cell<T>, b: &Cell<T>) {
        T::equiv_sym(&unsafe *a.value.get(), &unsafe *b.value.get());
    }

    lemma equiv_trans(a: &Cell<T>, b: &Cell<T>, c: &Cell<T>) {
        T::equiv_trans(&unsafe *a.value.get(), &unsafe *b.value.get(), &unsafe *c.value.get());
    }
}

extend<T: Copy + Format> Cell<T> as Format {
    pub fn fmt(self: &Cell<T>) String {
        return self.get().fmt();
    }
}

extend<T: Clone> RefCell<T> as Clone {
    pub fn clone(self: &RefCell<T>) RefCell<T> {
        let r = self.borrow();
        return RefCell::<T>::new(r.deref().clone());
    }
}

extend<T: Default> RefCell<T> as Default {
    pub fn default() RefCell<T> {
        return RefCell::<T>::new(T::default());
    }
}

extend<T: Eq> RefCell<T> as Eq {
    spec fn equiv(self: &RefCell<T>, other: &RefCell<T>) bool {
        return T::equiv(&unsafe *self.value.get(), &unsafe *other.value.get());
    }

    pub fn eq(self: &RefCell<T>, other: &RefCell<T>) bool {
        let _a = self.borrow();
        let _b = other.borrow();
        return unsafe *self.value.get() == unsafe *other.value.get();
    }

    lemma equiv_refl(a: &RefCell<T>) {
        T::equiv_refl(&unsafe *a.value.get());
    }

    lemma equiv_sym(a: &RefCell<T>, b: &RefCell<T>) {
        T::equiv_sym(&unsafe *a.value.get(), &unsafe *b.value.get());
    }

    lemma equiv_trans(a: &RefCell<T>, b: &RefCell<T>, c: &RefCell<T>) {
        T::equiv_trans(&unsafe *a.value.get(), &unsafe *b.value.get(), &unsafe *c.value.get());
    }
}

extend<T: Format> RefCell<T> as Format {
    pub fn fmt(self: &RefCell<T>) String {
        let r = self.borrow();
        return r.deref().fmt();
    }
}

extend<T: Clone> OnceCell<T> as Clone {
    pub fn clone(self: &OnceCell<T>) OnceCell<T> {
        let c = OnceCell::<T>::new();
        if let Some(v) = self.get() {
            let _ = c.set(v.clone());
        }
        return c;
    }
}

extend<T> OnceCell<T> as Default {
    pub fn default() OnceCell<T> {
        return OnceCell::<T>::new();
    }
}

extend<T: Eq> OnceCell<T> as Eq {
    spec fn equiv(self: &OnceCell<T>, other: &OnceCell<T>) bool {
        return Option::<T>::equiv(&unsafe *self.value.get(), &unsafe *other.value.get());
    }

    pub fn eq(self: &OnceCell<T>, other: &OnceCell<T>) bool {
        return unsafe *self.value.get() == unsafe *other.value.get();
    }

    lemma equiv_refl(a: &OnceCell<T>) {
        Option::<T>::equiv_refl(&unsafe *a.value.get());
    }

    lemma equiv_sym(a: &OnceCell<T>, b: &OnceCell<T>) {
        Option::<T>::equiv_sym(&unsafe *a.value.get(), &unsafe *b.value.get());
    }

    lemma equiv_trans(a: &OnceCell<T>, b: &OnceCell<T>, c: &OnceCell<T>) {
        Option::<T>::equiv_trans(&unsafe *a.value.get(), &unsafe *b.value.get(), &unsafe *c.value.get());
    }
}

extend<T: Format> OnceCell<T> as Format {
    pub fn fmt(self: &OnceCell<T>) String {
        let mut s = String::from_str("OnceCell(");
        if let Some(v) = self.get() {
            let vs = v.fmt();
            s.push_string(&vs);
        } else {
            s.push_str("<empty>");
        }
        s.push_str(")");
        return s;
    }
}
