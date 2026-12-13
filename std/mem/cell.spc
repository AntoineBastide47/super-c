// Interior mutability for one thread (Rust's `core::cell`): `Cell<T>` replaces a whole value, `RefCell<T>`
// lends checked borrows, `OnceCell<T>` is written once. Each changes its value through a shared `&`, on
// `UnsafeCell` (std/core.spc).
//
// Soundness under the borrow rules:
// - `Cell` never hands out a reference into its value through `&self`: `get` copies it out, `set`,
//   `replace`, `swap` and `take` move whole values in and out. No borrow of the interior can be live
//   while it changes. `get_mut` and `from_mut` need a `&mut`, which already excludes every other access.
// - `RefCell` counts its borrows at run time: `borrow` returns a `Ref` guard and `borrow_mut` a `RefMut`
//   guard, and every reference into the value is tied to a guard by its signature, so it cannot outlive
//   the guard. Dropping a guard releases its borrow, on every exit path. A `borrow_mut` while any guard
//   lives, or a `borrow` while a `RefMut` lives, panics; `try_borrow` and `try_borrow_mut` return `None`
//   instead. A forgotten guard keeps the cell borrowed: later conflicting borrows panic, nothing is unsound.
//   A guard that no `let` binds (`r.borrow().len()`) is a temporary and lives to the end of its block, as
//   every temporary does; put the use in an inner block to end the borrow earlier.
// - `OnceCell` hands out `&T` only once it holds a value, and through `&self` it never changes a value it
//   holds: `set` fails and `get_or_init` returns the stored value. `take` needs `&mut self`.
//
// Thread safety: none of the three is `Sync`, because an `UnsafeCell` field makes a type structurally
// non-`Sync`; each is `Send` when `T` is. A `Ref` or `RefMut` holds a `&RefCell`, so it is neither `Send`
// nor `Sync`. Use `std::parallel::sync` to share across threads.
//
// Cost: every operation is O(1) apart from what `T`'s own `free`, `clone` or the given closure costs, and
// none allocates. A `Cell<T>` and a `OnceCell<T>` have no other storage than the value (`OnceCell` adds
// the `Option` tag); a `RefCell<T>` adds one `isize` borrow count, and a guard is one pointer.
// Import with `import std::mem::cell;`.

/// A mutable value behind a shared reference, moved in and out whole. `get` needs `T: Copy`.
pub struct Cell<T> {
    value: UnsafeCell<T>,
}

/// A mutable value with borrows checked at run time: any number of `Ref` guards, or one `RefMut` guard.
pub struct RefCell<T> {
    // 0: free; n > 0: n `Ref` guards live; -1: one `RefMut` guard lives.
    state: Cell<isize>,
    value: UnsafeCell<T>,
}

/// A shared borrow of a `RefCell`'s value. Reads through `Deref`; dropping it releases the borrow.
pub struct Ref<'a, T> {
    cell: &'a RefCell<T>,
}

/// The exclusive borrow of a `RefCell`'s value. Reads and writes through `Deref` and `DerefMut`; dropping
/// it releases the borrow.
pub struct RefMut<'a, T> {
    cell: &'a RefCell<T>,
}

/// A cell written at most once through a shared reference; then it hands out shared borrows of its value.
pub struct OnceCell<T> {
    value: UnsafeCell<Option<T>>,
}

// Pure borrow-counter transitions for `RefCell`: 0 is unborrowed, n > 0 is n shared readers, -1 is
// an exclusive writer. Every step preserves `s >= -1`, enforces reader/writer exclusivity, and
// prevents counter wrap at `isize::MAX` or underflow below 0.
@always_inline
const fn borrow_step(s: isize) (bool, isize)
    ensures |r| r.0 == (s >= 0 && s < isize::MAX)
    ensures |r| r.0 ==> r.1 as int == s as int + 1 && r.1 > 0
    ensures |r| !r.0 ==> r.1 == s
{
    // `wrapping_add`: at `isize::MAX` shared borrows the count wraps negative and the borrow fails,
    // instead of overflowing into the exclusive state.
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

// Exclusivity and non-wrap laws of the borrow counter: a writer excludes readers and other writers,
// active readers exclude writers, shared counts never wrap past `isize::MAX`, and releases restore
// valid states.
lemma refcell_counter_laws(s: isize)
    requires s >= -1
    ensures borrow_mut_step(s).0 ==> !borrow_step(borrow_mut_step(s).1).0 && !borrow_mut_step(borrow_mut_step(s).1).0
    ensures borrow_step(s).0 ==> !borrow_mut_step(borrow_step(s).1).0 && release_shared_step(borrow_step(s).1) == s
    ensures !borrow_step(-1).0 && !borrow_step(isize::MAX).0
    ensures release_exclusive_step() == 0
{}

extend<T> Cell<T> {
    /// The value currently stored in the cell, for specifications.
    pub spec fn val(self: &Cell<T>) T {
        return unsafe *self.value.get();
    }

    /// A cell holding `value`.
    pub const fn new(value: T) Cell<T>
        panics if false
    {
        return Cell::<T> { value: UnsafeCell::<T>::new(value) };
    }

    /// Store `value` and free the previous value. The previous value is freed after the store, so its
    /// `free` sees the cell holding `value`.
    pub const fn set(self: &Cell<T>, value: T)
        panics if false
    {
        let _old = self.replace(value);
    }

    /// Store `value` and return the previous value.
    pub const fn replace(self: &Cell<T>, value: T) T
        panics if false
    {
        let p = self.value.get();
        let old = unsafe *p;
        unsafe *p = value;
        return old;
    }

    /// Exchange the values of two cells. No effect when both are the same cell.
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

    /// The value, consuming the cell.
    pub const fn into_inner(self: Cell<T>) T
        ensures |r| r == old(self.val())
    {
        // A bitwise move out; the emptied cell is abandoned so its drop never runs.
        let v = unsafe *self.value.get();
        forget(self);
        return v;
    }

    /// A mutable borrow of the value. The `&mut self` excludes every other access, so nothing is checked.
    pub const fn get_mut(self: &mut Cell<T>) &mut T
        panics if false
    {
        return &mut unsafe *self.value.get();
    }

    /// The `T` behind `r` seen as a `Cell<T>`, for as long as `r`'s borrow. Sound: a `Cell<T>` has the
    /// layout of `T`, and the `&mut` borrow excludes every other access while the `&Cell<T>` lives.
    pub const fn from_mut<'a>(r: &'a mut T) &'a Cell<T>
        panics if false
    {
        static_assert(sizeof(Cell<T>) == sizeof(T) && alignof(Cell<T>) == alignof(T), "Cell<T> has the layout of T");
        return unsafe &*((r as *mut T) as *const Cell<T>);
    }
}

extend<T: Copy> Cell<T> {
    /// A copy of the value.
    pub const fn get(self: &Cell<T>) T
        ensures |r| r == self.val()
    {
        return unsafe *self.value.get();
    }
}

extend<T: Default> Cell<T> {
    /// The value, leaving `T::default()` in its place.
    pub fn take(self: &Cell<T>) T
        panics if false
    {
        return self.replace(T::default());
    }
}

extend<T> RefCell<T> {
    /// The borrow-counter state: 0 when free, n > 0 for n shared borrows, -1 for an exclusive borrow.
    pub spec fn borrow_state(self: &RefCell<T>) isize {
        return self.state.val();
    }

    /// A cell holding `value`, not borrowed.
    pub const fn new(value: T) RefCell<T>
        panics if false
    {
        return RefCell::<T> { state: Cell::<isize>::new(0), value: UnsafeCell::<T>::new(value) };
    }

    /// A shared borrow of the value. Panics: the value is mutably borrowed.
    pub const fn borrow(self: &RefCell<T>) Ref<T>
        panics if self.borrow_state() < 0 || self.borrow_state() == isize::MAX
    {
        return switch self.try_borrow() {
            Some(r) => r,
            None => panic("RefCell: already mutably borrowed"),
        };
    }

    /// A shared borrow of the value, or `None` when it is mutably borrowed.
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

    /// The exclusive borrow of the value. Panics: the value is borrowed.
    pub const fn borrow_mut(self: &RefCell<T>) RefMut<T>
        panics if self.borrow_state() != 0
    {
        return switch self.try_borrow_mut() {
            Some(r) => r,
            None => panic("RefCell: already borrowed"),
        };
    }

    /// The exclusive borrow of the value, or `None` when it is borrowed.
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

    /// Store `value` and return the previous value. Panics: the value is borrowed.
    pub const fn replace(self: &RefCell<T>, value: T) T
        panics if self.borrow_state() != 0
    {
        let mut g = self.borrow_mut();
        return replace(g.deref_mut(), value);
    }

    /// Store `f(&mut value)` and return the previous value. The cell stays mutably borrowed while `f`
    /// runs, so `f` cannot borrow it. Panics: the value is borrowed.
    pub fn replace_with<F: fn move(&mut T) T>(self: &RefCell<T>, f: F) T
        panics if true
    {
        let mut g = self.borrow_mut();
        let next = f(g.deref_mut());
        return replace(g.deref_mut(), next);
    }

    /// Exchange the values of two cells. Panics: either value is borrowed, or both are the same cell.
    pub const fn swap(self: &RefCell<T>, other: &RefCell<T>)
        panics if true
    {
        // The two guards prove that nothing else reaches either value, and that the cells differ.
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

    /// The value, consuming the cell.
    pub const fn into_inner(self: RefCell<T>) T
        panics if false
    {
        // A bitwise move out; the emptied cell is abandoned so its drop never runs.
        let v = unsafe *self.value.get();
        forget(self);
        return v;
    }

    /// A mutable borrow of the value. The `&mut self` excludes every guard, so nothing is checked.
    pub const fn get_mut(self: &mut RefCell<T>) &mut T
        panics if false
    {
        return &mut unsafe *self.value.get();
    }

    // The guards' access to the cell: the value, and the release of their borrow.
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
    /// The value, leaving `T::default()` in its place. Panics: the value is borrowed.
    pub fn take(self: &RefCell<T>) T
        panics if true
    {
        return self.replace(T::default());
    }
}

extend<T> OnceCell<T> {
    /// The optional value stored in the cell, for specifications.
    pub spec fn val(self: &OnceCell<T>) Option<T> {
        return unsafe *self.value.get();
    }

    /// An empty cell.
    pub const fn new() OnceCell<T>
        panics if false
    {
        return OnceCell::<T> { value: UnsafeCell::<Option<T>>::new(Option::<T>::None) };
    }

    /// A shared borrow of the value, or `None` while the cell is empty.
    pub const fn get(self: &OnceCell<T>) Option<&T>
        ensures |r| r.is_some() == self.val().is_some()
    {
        return switch unsafe &*self.value.get() {
            Some(v) => Some(v),
            None => Option::<&T>::None,
        };
    }

    /// A mutable borrow of the value, or `None` while the cell is empty.
    pub const fn get_mut(self: &mut OnceCell<T>) Option<&mut T>
        panics if false
    {
        return switch &mut unsafe *self.value.get() {
            Some(v) => Some(v),
            None => Option::<&mut T>::None,
        };
    }

    /// Store `value` when the cell is empty; else hand `value` back as `Err`.
    pub const fn set(self: &OnceCell<T>, value: T) Result<Unit, T>
        ensures |r| r.is_ok() == !old(self.val().is_some())
    {
        if (unsafe &*self.value.get()).is_some() {
            return Err(value);
        }
        unsafe *self.value.get() = Some(value);
        return Ok(Unit {});
    }

    /// The value, storing `f()` first when the cell is empty. Panics: `f` itself initializes the cell.
    pub fn get_or_init<F: fn move() T>(self: &OnceCell<T>, f: F) &T
        panics if true
    {
        if self.get().is_none() {
            // No borrow of the interior is live while `f` runs, so a reentrant `get` or `set` sees an
            // empty cell; a reentrant initialization is caught after `f` returns.
            let v = f();
            if self.get().is_some() {
                panic("OnceCell: reentrant initialization");
            }
            unsafe *self.value.get() = Some(v);
        }
        return self.get().unwrap();
    }

    /// The value, leaving the cell empty.
    pub const fn take(self: &mut OnceCell<T>) Option<T>
        panics if false
    {
        return (unsafe *self.value.get()).take();
    }

    /// The value, consuming the cell.
    pub const fn into_inner(self: OnceCell<T>) Option<T>
        ensures |r| r == old(self.val())
    {
        // A bitwise move out; the emptied cell is abandoned so its drop never runs.
        let v = unsafe *self.value.get();
        forget(self);
        return v;
    }
}

// Only `RefCell` constructs a guard, after it has counted the borrow.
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

// `==`: the values the cells hold now.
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

// The conformances below borrow the value: each panics when the cell is mutably borrowed.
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

    // The values compared in place while the guards hold the shared borrows.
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

// `==`: both empty, or both set to equal values.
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
    /// `OnceCell(value)`, or `OnceCell(<empty>)`.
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
