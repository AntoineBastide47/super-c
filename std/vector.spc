// Growable heap-allocated contiguous array `Vector<T, A = Global>` and its iterator `VecIter`.
// Geometric doubling gives amortized O(1) `push`; elements and backing storage deep-free on drop
// via `Free`. Reallocating mutations invalidate borrowed views and raw pointers (`as_ptr`).
// Zero-sized `T` elements use an aligned dangling sentinel and perform no heap allocations.
import std::spec::seq as *;

/// Growable contiguous heap array of `T` backed by allocator `A`.
///
/// ```superc
/// let mut v = Vector::<i32>::new();
/// v.push(3);
/// v.push(1);
/// v.push(2);
/// v.sort();
/// assert_eq(v.len(), 3);
/// assert_eq(v[0], 1);
/// assert_eq(v.pop().unwrap(), 3);
/// ```
pub struct Vector<T, A: Allocator = Global>
    invariant self.len <= self.cap && block(self.ptr).len() == self.cap as int && self.cap as int <= Vector::<T, A>::max_len() && (sizeof(T) != 0 || self.cap == 0 || self.cap == usize::MAX)
    invariant self.cap == 0 && self.ptr == null || self.cap != 0 && (sizeof(T) == 0 || A::owns(
        self.ptr,
        Vector::<T, A>::bytes(self.cap),
        alignof(T),
    ))
{
    @owned
    ptr: *mut T,
    len: usize,
    cap: usize,
    alloc: A,
}

// Safety: all-zero `Vector` is empty (`ptr == null, len == 0, cap == 0`), and `Vector` uniquely owns its elements and allocator.
unsafe extend<T, A: Allocator> Vector<T, A> as Zeroable {}
unsafe extend<T: Send, A: Allocator + Send> Vector<T, A> as Send {}

unsafe extend<T: Sync, A: Allocator + Sync> Vector<T, A> as Sync {}

extend<T, A: Allocator> Vector<T, A> {
    /// Prover constant giving the maximum element count representable in one allocation (`isize::MAX / sizeof(T)`, or `usize::MAX` for ZSTs).
    pub spec fn max_len() int {
        return if sizeof(T) == 0 {
            usize::MAX as int
        } else {
            (isize::MAX as usize / sizeof(T)) as int
        };
    }

    const fn bytes(n: usize) usize
        requires n as int <= Vector::<T, A>::max_len()
        ensures |r| r as int == n as int * sizeof(T) as int && r as int <= isize::MAX as int
    {
        return n * sizeof(T);
    }
}

extend<T, A: Allocator> Vector<T, A> {
    /// Prover model of the vector's live elements as a mathematical sequence.
    pub spec fn view(self: &Vector<T, A>) Seq<T> {
        return block(self.ptr).take(self.len as int);
    }

    /// Create an empty vector using explicit allocator `alloc` without allocating.
    pub const fn new_in(alloc: A) Vector<T, A>
        ensures |r| r.view() == Seq::<T>::empty()
    {
        if sizeof(T) == 0 {
            return Vector::<T, A> { ptr: dangling::<T>(), len: 0, cap: ~(0 as usize), alloc: alloc };
        }
        return Vector::<T, A> { ptr: null, len: 0, cap: 0, alloc: alloc };
    }

    /// Create an empty vector with pre-allocated capacity for `cap` elements using `alloc`.
    ///
    /// Panics: `cap` overflows maximum byte capacity or allocation fails.
    pub const fn with_capacity_in(alloc: A, cap: usize) Vector<T, A>
        panics if cap as int > Vector::<T, A>::max_len()
        ensures |r| r.view() == Seq::<T>::empty()
    {
        let mut v = Vector::<T, A> { ptr: null, len: 0, cap: 0, alloc: alloc };
        if sizeof(T) == 0 {
            // Zero-sized elements need no allocation; use an aligned sentinel and maximum logical capacity.
            v.ptr = dangling::<T>();
            v.cap = ~(0 as usize);
            return v;
        }
        if cap > 0 {
            if cap > isize::MAX as usize / sizeof(T) {
                panic("Vector: capacity overflow");
            }
            v.ptr = (unsafe v.alloc.alloc(Vector::<T, A>::bytes(cap), alignof(T))) as *mut T;
            v.cap = cap;
        }
        return v;
    }

    /// Return the number of elements the vector can hold without reallocating.
    pub const fn capacity(self: &Vector<T, A>) usize
        ensures |r| r as int >= self.view().len()
    {
        return self.cap;
    }

    /// Return true if the vector contains no elements.
    pub const fn is_empty(self: &Vector<T, A>) bool
        ensures |r| r == (self.view().len() == 0)
    {
        return self.len == 0;
    }

    /// Reserve capacity for at least `additional` more elements, growing geometrically.
    ///
    /// Panics: new capacity exceeds `isize::MAX` bytes or allocation fails.
    pub const fn reserve(self: &mut Vector<T, A>, additional: usize)
        panics if self.view().len() + additional as int > Vector::<T, A>::max_len()
        ensures self.view() == old(self.view())
        ensures self.len == old(self.len) && self.cap as int >= self.len as int + additional as int
    {
        if sizeof(T) == 0 {
            assert(additional <= ~(0 as usize) - self.len, "Vector<ZST> length overflow");
            if self.cap == 0 {
                self.ptr = dangling::<T>();
                self.cap = ~(0 as usize);
            }
            return;
        }
        if unlikely(additional > self.cap - self.len) {
            self.grow_for(additional);
        }
    }

    const fn grow_for(self: &mut Vector<T, A>, additional: usize)
        requires sizeof(T) != 0 && additional as int > self.cap as int - self.len as int
        panics if self.len as int + additional as int > Vector::<T, A>::max_len()
        ensures self.view() == old(self.view())
        ensures self.len == old(self.len) && self.cap as int >= self.len as int + additional as int
    {
        let max_cap = isize::MAX as usize / sizeof(T);
        if additional > max_cap - self.len {
            panic("Vector: capacity overflow");
        }
        let needed = self.len + additional;
        let mut new_cap = max_cap;
        if self.cap <= max_cap / 2 {
            new_cap = self.cap * 2;
        }
        if new_cap == 0 {
            new_cap = if max_cap < 8 {
                max_cap
            } else {
                8
            };
        }
        if new_cap < needed {
            new_cap = needed;
        }
        self.grow_to(new_cap);
    }

    /// Reserve capacity for exactly `additional` more elements without doubling slack.
    ///
    /// Panics: new capacity exceeds `isize::MAX` bytes or allocation fails.
    pub const fn reserve_exact(self: &mut Vector<T, A>, additional: usize)
        panics if self.view().len() + additional as int > Vector::<T, A>::max_len()
        ensures self.view() == old(self.view())
    {
        if sizeof(T) == 0 || additional <= self.cap - self.len {
            self.reserve(additional);
            return;
        }
        if additional > isize::MAX as usize / sizeof(T) - self.len {
            panic("Vector: capacity overflow");
        }
        self.grow_to(self.len + additional);
    }

    const fn grow_to(self: &mut Vector<T, A>, new_cap: usize)
        requires sizeof(T) != 0 && new_cap > self.cap && new_cap as int <= Vector::<T, A>::max_len()
        ensures self.view() == old(self.view())
        ensures self.len == old(self.len) && self.cap == new_cap
    {
        let p = (unsafe self.alloc.realloc(
            self.ptr,
            Vector::<T, A>::bytes(self.cap),
            Vector::<T, A>::bytes(new_cap),
            alignof(T),
        )) as *mut T;
        self.ptr = p;
        self.cap = new_cap;
    }

    /// Shrink allocated capacity to match the current length (deallocating completely if empty).
    pub const fn shrink_to_fit(self: &mut Vector<T, A>)
        ensures self.view() == old(self.view())
    {
        if sizeof(T) == 0 || self.cap <= self.len {
            return;
        }
        if self.len == 0 {
            let p = self.ptr;
            let cap = self.cap;
            self.ptr = null;
            self.cap = 0;
            unsafe self.alloc.dealloc(p, Vector::<T, A>::bytes(cap), alignof(T));
            return;
        }
        let p = (unsafe self.alloc.realloc(
            self.ptr,
            Vector::<T, A>::bytes(self.cap),
            Vector::<T, A>::bytes(self.len),
            alignof(T),
        )) as *mut T;
        self.ptr = p;
        self.cap = self.len;
    }

    /// Append `value` to the end of the vector, growing capacity if necessary.
    ///
    /// Panics: capacity overflows or allocation fails.
    /// Complexity: amortized O(1).
    pub const fn push(self: &mut Vector<T, A>, value: T)
        panics if self.view().len() + 1 > Vector::<T, A>::max_len()
        ensures self.view() == old(self.view()).push(value)
    {
        let n = self.len;
        if unlikely(n == self.cap) {
            self.reserve(1);
        }
        ghost let v0 = old(self.view());
        ghost let b1 = block(self.ptr);
        unsafe self.ptr[n] = value;
        self.len = n + 1;
        push_view(v0, b1, n as int, self.len as int, value);
    }

    /// Remove and return the last element, or [`None`] if empty.
    @inline
    pub const fn pop(self: &mut Vector<T, A>) Option<T>
        ensures |r| old(self.view()).len() == 0 ==> r == Option::<T>::None
        ensures |r| old(self.view()).len() > 0 ==> r == Some(old(self.view())[old(self.view()).len() - 1])
        ensures old(self.view()).len() == 0 ==> self.view() == old(self.view())
        ensures old(self.view()).len() > 0 ==> self.view() == old(self.view()).take(old(self.view()).len() - 1)
    {
        if self.len == 0 {
            return None;
        }
        take_take(block(self.ptr), self.len as int, self.len as int - 1);
        self.len = self.len - 1;
        return Some(unsafe self.ptr[self.len]);
    }

    /// Borrow the element at `index`.
    ///
    /// Panics: `index >= len`.
    pub const fn at(self: &Vector<T, A>, index: usize) &T
        panics if index as int >= self.view().len()
    {
        if index >= self.len {
            panic("Vector::at: index out of bounds");
        }
        return &unsafe self.ptr[index];
    }

    /// Borrow the element at `index` without bounds checking.
    ///
    /// Safety: caller must ensure `index < len`.
    pub unsafe const fn get_unsafe(self: &Vector<T, A>, index: usize) &T {
        return &self.ptr[index];
    }

    /// Borrow the element at `index`, or return [`None`] if out of bounds.
    pub const fn get(self: &Vector<T, A>, index: usize) Option<&T>
        ensures |r| r.is_some() == index as int < self.view().len()
    {
        if index >= self.len {
            return None;
        }
        return Some(&unsafe self.ptr[index]);
    }

    /// Replace the element at `index` with `value`, freeing the replaced element.
    ///
    /// Panics: `index >= len`.
    pub const fn set(self: &mut Vector<T, A>, index: usize, value: T)
        panics if index as int >= self.view().len()
        ensures self.view() == old(self.view()).update(index as int, value)
    {
        if index >= self.len {
            panic("Vector::set: index out of bounds");
        }
        // Store `value` before `_replaced` drops so a panicking drop cannot leave an uninitialized slot.
        let _replaced = unsafe self.ptr[index];
        unsafe self.ptr[index] = value;
    }

    /// Borrow the first element, or return [`None`] if empty.
    pub const fn first(self: &Vector<T, A>) Option<&T>
        ensures |r| r.is_some() == self.view().len() > 0
    {
        return self.get(0);
    }

    /// Borrow the last element, or return [`None`] if empty.
    pub const fn last(self: &Vector<T, A>) Option<&T>
        ensures |r| r.is_some() == self.view().len() > 0
    {
        if self.len == 0 {
            return None;
        }
        return Some(&unsafe self.ptr[self.len - 1]);
    }

    /// Free all elements while keeping allocated capacity unchanged.
    pub const fn clear(self: &mut Vector<T, A>)
        ensures self.view() == Seq::<T>::empty()
    {
        // Zero `len` before dropping elements so a panicking drop cannot cause double-free.
        let n = self.len;
        self.len = 0;
        for i in 0..n
            invariant self.invariant() && self.len == 0
        {
            unsafe self.ptr[i].free();
        }
    }

    /// Shorten the vector to `new_len` elements, freeing dropped tail elements (no-op if `new_len >= len`).
    pub const fn truncate(self: &mut Vector<T, A>, new_len: usize)
        ensures new_len as int >= old(self.view()).len() ==> self.view() == old(self.view())
        ensures new_len as int < old(self.view()).len() ==> self.view() == old(self.view()).take(new_len as int)
    {
        let n = self.len;
        ghost let b0 = block(self.ptr);
        self.len = new_len.min(n);
        if new_len < n {
            take_take(b0, n as int, new_len as int);
            let mut i = new_len;
            while i < n
                invariant self.invariant() && self.len == new_len && new_len <= i && i <= n
                invariant block(self.ptr).take(new_len as int) == b0.take(new_len as int)
            {
                ghost let bi = block(self.ptr);
                unsafe self.ptr[i].free();
                upd_take_out(bi, new_len as int, i as int, block(self.ptr)[i as int]);
                i = i + 1;
            }
        }
    }

    /// Return a raw read-only pointer to the backing buffer (may be null when empty).
    ///
    /// Ownership: invalidated by any reallocating mutation or freeing `self`.
    pub const fn as_ptr(self: &Vector<T, A>) *const T {
        return self.ptr;
    }

    /// Return a raw mutable pointer to the backing buffer (may be null when empty).
    ///
    /// Ownership: invalidated by any reallocating mutation or freeing `self`.
    pub const fn as_mut_ptr(self: &mut Vector<T, A>) *mut T {
        return self.ptr;
    }

    /// Insert `value` at `index`, shifting elements at `index..len` right by one.
    ///
    /// Panics: `index > len`, capacity overflows, or allocation fails.
    /// Complexity: O(len - index).
    pub const fn insert(self: &mut Vector<T, A>, index: usize, value: T)
        panics if index as int > self.view().len() || self.view().len() + 1 > Vector::<T, A>::max_len()
        ensures self.view() == old(self.view()).take(index as int).push(value).concat(
            old(self.view()).subrange(index as int, old(self.view()).len()),
        )
    {
        if index > self.len {
            panic("Vector::insert: index out of bounds");
        }
        self.reserve(1);
        let n = self.len;
        ghost let b0 = block(self.ptr);
        self.shift_right(index);
        ghost let bf = block(self.ptr);
        unsafe self.ptr[index] = value;
        self.len = n + 1;
        take_split(block(self.ptr), index as int, n as int);
        upd_take_out(bf, index as int, index as int, value);
        take_take(b0, n as int, index as int);
        upd_sub_out(bf, index as int, index as int + 1, n as int + 1, value);
        take_sub(b0, n as int, index as int, n as int);
    }

    const fn shift_right(self: &mut Vector<T, A>, index: usize)
        requires index <= self.len && self.len < self.cap
        ensures self.len == old(self.len) && self.cap == old(self.cap) && block(self.ptr).len() == old(block(self.ptr)).len()
        ensures block(self.ptr).take(index as int) == old(block(self.ptr)).take(index as int)
        ensures block(self.ptr).subrange(index as int + 1, self.len as int + 1) == old(block(self.ptr)).subrange(
            index as int,
            self.len as int,
        )
    {
        let n = self.len;
        ghost let b0 = block(self.ptr);
        assert n as int + 1 <= b0.len() by {};
        let mut i = n;
        while i > index
            invariant self.invariant() && self.len == n && index <= i && i <= n && n < self.cap && block(self.ptr).len() == b0.len()
            invariant block(self.ptr).take(i as int) == b0.take(i as int)
            invariant block(self.ptr).subrange(i as int + 1, n as int + 1) == b0.subrange(i as int, n as int)
        {
            ghost let bi = block(self.ptr);
            unsafe self.ptr[i] = unsafe self.ptr[i - 1];
            upd_take_out(bi, i as int - 1, i as int, bi[i as int - 1]);
            take_take(bi, i as int, i as int - 1);
            take_take(b0, i as int, i as int - 1);
            take_at(bi, i as int, i as int - 1);
            take_at(b0, i as int, i as int - 1);
            sub_head(block(self.ptr), i as int, n as int + 1);
            upd_sub_out(bi, i as int, i as int + 1, n as int + 1, bi[i as int - 1]);
            sub_head(b0, i as int - 1, n as int);
            i = i - 1;
        }
    }

    /// Remove and return the element at `index`, shifting later elements left, or [`None`] if out of bounds.
    ///
    /// Complexity: O(len - index).
    pub const fn remove(self: &mut Vector<T, A>, index: usize) Option<T>
        ensures |r| index as int >= old(self.view()).len() ==> r == Option::<T>::None
        ensures |r| index as int < old(self.view()).len() ==> r == Some(old(self.view())[index as int])
        ensures index as int >= old(self.view()).len() ==> self.view() == old(self.view())
        ensures index as int < old(self.view()).len() ==> self.view() == old(self.view()).take(index as int).concat(
            old(self.view()).subrange(index as int + 1, old(self.view()).len()),
        )
    {
        if index >= self.len {
            return None;
        }
        let n = self.len;
        ghost let b0 = block(self.ptr);
        let removed = unsafe self.ptr[index];
        take_at(b0, n as int, index as int);
        self.shift_left(index);
        take_cat(block(self.ptr), index as int, n as int - 1);
        take_take(b0, n as int, index as int);
        take_sub(b0, n as int, index as int + 1, n as int);
        self.len = n - 1;
        return Some(removed);
    }

    const fn shift_left(self: &mut Vector<T, A>, index: usize)
        requires index < self.len
        ensures self.len == old(self.len) && self.cap == old(self.cap) && block(self.ptr).len() == old(block(self.ptr)).len()
        ensures block(self.ptr).take(index as int) == old(block(self.ptr)).take(index as int)
        ensures block(self.ptr).subrange(index as int, self.len as int - 1) == old(block(self.ptr)).subrange(
            index as int + 1,
            self.len as int,
        )
    {
        let n = self.len;
        ghost let b0 = block(self.ptr);
        let mut i = index;
        while i + 1 < n
            invariant self.invariant() && self.len == n && index <= i && i < n && block(self.ptr).len() == b0.len()
            invariant block(self.ptr).take(index as int) == b0.take(index as int)
            invariant block(self.ptr).subrange(index as int, i as int) == b0.subrange(index as int + 1, i as int + 1)
            invariant block(self.ptr).subrange(i as int + 1, n as int) == b0.subrange(i as int + 1, n as int)
        {
            ghost let bi = block(self.ptr);
            unsafe self.ptr[i] = unsafe self.ptr[i + 1];
            sub_eq_head(bi, b0, i as int + 1, n as int);
            upd_take_out(bi, index as int, i as int, bi[i as int + 1]);
            upd_sub_out(bi, i as int, index as int, i as int, bi[i as int + 1]);
            upd_sub_out(bi, i as int, i as int + 2, n as int, bi[i as int + 1]);
            sub_tail(block(self.ptr), index as int, i as int);
            sub_tail(b0, index as int + 1, i as int + 1);
            i = i + 1;
        }
    }

    /// Swap the elements at indices `i` and `j`.
    ///
    /// Panics: `i >= len` or `j >= len`.
    pub const fn swap(self: &mut Vector<T, A>, i: usize, j: usize)
        panics if i as int >= self.view().len() || j as int >= self.view().len()
        ensures self.view() == old(self.view()).update(i as int, old(self.view())[j as int]).update(
            j as int,
            old(self.view())[i as int],
        )
    {
        if i >= self.len || j >= self.len {
            panic("Vector::swap: index out of bounds");
        }
        ghost let b0 = block(self.ptr);
        let tmp = unsafe self.ptr[i];
        unsafe self.ptr[i] = unsafe self.ptr[j];
        ghost let b1 = block(self.ptr);
        unsafe self.ptr[j] = tmp;
        take_at(b0, self.len as int, i as int);
        take_at(b0, self.len as int, j as int);
        upd_take(b0, self.len as int, i as int, b0[j as int]);
        upd_take(b1, self.len as int, j as int, b0[i as int]);
    }

    /// Remove and return the element at `index` by swapping in the last element, or [`None`] if out of bounds.
    ///
    /// Complexity: O(1); does not preserve element order.
    pub const fn swap_remove(self: &mut Vector<T, A>, index: usize) Option<T>
        ensures |r| index as int >= old(self.view()).len() ==> r == Option::<T>::None
        ensures |r| index as int < old(self.view()).len() ==> r == Some(old(self.view())[index as int])
        ensures index as int >= old(self.view()).len() ==> self.view() == old(self.view())
        ensures index as int < old(self.view()).len() ==> self.view() == old(self.view()).update(
            index as int,
            old(self.view())[old(self.view()).len() - 1],
        ).take(old(self.view()).len() - 1)
    {
        if index >= self.len {
            return None;
        }
        let n = self.len;
        ghost let b0 = block(self.ptr);
        let removed = unsafe self.ptr[index];
        self.len = n - 1;
        unsafe self.ptr[index] = unsafe self.ptr[self.len];
        take_at(b0, n as int, n as int - 1);
        upd_take(b0, n as int, index as int, b0[n as int - 1]);
        take_take(block(self.ptr), n as int, n as int - 1);
        return Some(removed);
    }

    /// Reverse the elements in place.
    pub const fn reverse(self: &mut Vector<T, A>)
        ensures self.view().len() == old(self.view()).len()
    {
        self.as_mut_slice().reverse();
    }

    /// Allocate a new [`Vector`] in the same allocator by applying `f` to a borrow of each element.
    ///
    /// Panics: capacity overflows or allocation fails.
    pub const fn map<U, F: fn(&T) U>(self: &Vector<T, A>, f: F) Vector<U, A>
        panics if self.view().len() > Vector::<U, A>::max_len()
        ensures |r| r.view().len() == self.view().len()
    {
        let mut out = Vector::<U, A>::with_capacity_in(self.alloc, self.len);
        for i in 0..self.len
            invariant out.invariant() && out.view().len() == i as int
        {
            out.push(f(self.at(i)));
        }
        return out;
    }

    /// Borrow the first element satisfying `pred`, or return [`None`].
    pub const fn find<F: fn(&T) bool>(self: &Vector<T, A>, pred: F) Option<&T> {
        for i in 0..self.len {
            let e = self.at(i);
            if pred(e) {
                return Some(e);
            }
        }
        return None;
    }

    /// Retain only elements satisfying `pred` in order, freeing rejected elements.
    pub const fn retain<F: fn(&T) bool>(self: &mut Vector<T, A>, pred: F)
        ensures self.view().len() <= old(self.view()).len()
    {
        // Zero `len` before running `pred`/`free` so an abort mid-loop never leaves moved slots live.
        let n = self.len;
        self.len = 0;
        let mut w: usize = 0;
        for i in 0..n
            invariant self.invariant() && self.len == 0 && w <= i && i <= n && n <= self.cap
        {
            if pred(&unsafe self.ptr[i]) {
                if w != i {
                    unsafe self.ptr[w] = unsafe self.ptr[i];
                }
                w = w + 1;
            } else {
                unsafe self.ptr[i].free();
            }
        }
        self.len = w;
    }

    /// Force the vector's length to `new_len` without initializing or dropping elements.
    ///
    /// Safety: all elements in `0..new_len` must be initialized before drop or read.
    /// Panics: `new_len > self.capacity()`.
    pub unsafe const fn set_len(self: &mut Vector<T, A>, new_len: usize)
        panics if new_len > self.cap
    {
        if unlikely(new_len > self.cap) {
            panic("Vector::set_len: new_len exceeds capacity");
        }
        self.len = new_len;
    }

    /// Move all elements from `other` onto the end of `self`, leaving `other` empty.
    ///
    /// Panics: combined length overflows capacity or allocation fails.
    pub const fn append(self: &mut Vector<T, A>, other: &mut Vector<T, A>)
        panics if self.view().len() + other.view().len() > Vector::<T, A>::max_len()
    {
        let n = other.len;
        if n == 0 {
            return;
        }
        self.reserve(n);
        let m = self.len;
        other.len = 0;
        if sizeof(T) > 0 {
            for j in 0..n
                invariant self.invariant() && other.invariant() && self.len == m && m as int + n as int <= self.cap as int
            {
                unsafe self.ptr[m + j] = unsafe other.ptr[j];
            }
        }
        self.len = m + n;
    }
}

extend<T, A: Allocator + Default> Vector<T, A> {
    /// Create an empty vector using the default allocator without allocating.
    pub const fn new() Vector<T, A>
        ensures |r| r.view() == Seq::<T>::empty()
    {
        return Vector::<T, A>::new_in(A::default());
    }
    /// Create an empty vector pre-allocated for `cap` elements using the default allocator.
    ///
    /// Panics: `cap` overflows maximum byte capacity or allocation fails.
    pub const fn with_capacity(cap: usize) Vector<T, A>
        panics if cap as int > Vector::<T, A>::max_len()
        ensures |r| r.view() == Seq::<T>::empty()
    {
        return Vector::<T, A>::with_capacity_in(A::default(), cap);
    }
}

extend<T: Default, A: Allocator> Vector<T, A> {
    /// Resize to length `n`, freeing truncated tail elements or filling new slots with `T::default()`.
    ///
    /// Panics: `n` overflows maximum byte capacity or allocation fails.
    pub fn resize_default(self: &mut Vector<T, A>, n: usize)
        panics if n as int > Vector::<T, A>::max_len()
        ensures self.view().len() == n as int
    {
        if n < self.len {
            self.truncate(n);
            return;
        }
        self.reserve(n - self.len);
        let m = self.len;
        ghost let b0 = block(self.ptr);
        let mut i = m;
        while i < n
            invariant self.invariant() && self.len == m && m <= i && i <= n && n <= self.cap && block(self.ptr).len() == b0.len()
        {
            unsafe self.ptr[i] = T::default();
            i += 1;
        }
        self.len = n;
    }
}

extend<T: Copy, A: Allocator> Vector<T, A> {
    /// Set length to 0 in O(1) without per-element drops (requires `T: Copy`).
    pub const fn clear_copy(self: &mut Vector<T, A>)
        ensures self.view() == Seq::<T>::empty()
    {
        self.len = 0;
    }

    /// Shorten to `new_len` in O(1) without per-element drops (requires `T: Copy`).
    pub const fn truncate_copy(self: &mut Vector<T, A>, new_len: usize)
        ensures new_len as int >= old(self.view()).len() ==> self.view() == old(self.view())
        ensures new_len as int < old(self.view()).len() ==> self.view() == old(self.view()).take(new_len as int)
    {
        let n = self.len;
        ghost let b0 = block(self.ptr);
        self.len = new_len.min(n);
        if new_len < n {
            take_take(b0, n as int, new_len as int);
        }
    }

    /// Overwrite contents with `n` copies of `x`, reusing existing capacity.
    ///
    /// Panics: `n` overflows maximum byte capacity or allocation fails.
    pub fn assign_fill(self: &mut Vector<T, A>, n: usize, x: T)
        panics if n as int > Vector::<T, A>::max_len()
        ensures self.view().len() == n as int
        ensures forall k in 0..self.view().len() { self.view()[k] == x }
    {
        self.len = 0;
        self.reserve(n);
        ghost let b0 = block(self.ptr);
        let mut i: usize = 0;
        while i < n
            invariant self.invariant() && self.len == 0 && i <= n && n <= self.cap && block(self.ptr).len() == b0.len()
            invariant forall k in 0..i as int { block(self.ptr)[k] == x }
        {
            unsafe self.ptr[i] = x;
            i += 1;
        }
        self.len = n;
    }

    /// Append copies of all elements from `src` in a single capacity reservation.
    ///
    /// Panics: combined length overflows capacity or allocation fails.
    pub fn extend_copy(self: &mut Vector<T, A>, src: &Vector<T, A>)
        panics if self.view().len() + src.view().len() > Vector::<T, A>::max_len()
        ensures self.view().len() == old(self.view()).len() + src.view().len()
        ensures forall k in 0..old(self.view()).len() { self.view()[k] == old(self.view())[k] }
        ensures forall k in 0..src.view().len() { self.view()[old(self.view()).len() + k] == src.view()[k] }
    {
        self.extend_from_slice(src.as_slice());
    }

    /// Append copies of all elements from `src` in a single capacity reservation.
    ///
    /// Panics: combined length overflows capacity or allocation fails.
    /// Ownership: `src` must not alias `self`'s backing buffer.
    pub fn extend_from_slice(self: &mut Vector<T, A>, src: []T)
        panics if self.view().len() + src.view().len() > Vector::<T, A>::max_len()
        ensures self.view().len() == old(self.view()).len() + src.view().len()
        ensures forall k in 0..old(self.view()).len() { self.view()[k] == old(self.view())[k] }
        ensures forall k in 0..src.view().len() { self.view()[old(self.view()).len() + k] == src.view()[k] }
    {
        let n = src.len();
        self.reserve(n);
        let m = self.len;
        ghost let v0 = old(self.view());
        ghost let b0 = block(self.ptr);
        for j in 0..n
            invariant self.invariant() && self.len == m && m as int + n as int <= self.cap as int && block(self.ptr).len() == b0.len()
            invariant forall k in 0..m as int { block(self.ptr)[k] == v0[k] }
            invariant forall k in 0..j as int { block(self.ptr)[m as int + k] == src.view()[k] }
        {
            unsafe self.ptr[m + j] = src[j];
        }
        self.len = m + n;
    }
}

extend<T, A: Allocator> Vector<T, A> {
    @cold
    @noinline
    fn free_raw(ptr: *mut T, alloc: &mut A, len: usize, cap: usize)
        requires ptr != null && len <= cap && cap as int <= Vector::<T, A>::max_len()
        requires sizeof(T) == 0 || A::owns(ptr, Vector::<T, A>::bytes(cap), alignof(T))
    {
        for i in 0..len {
            unsafe ptr[i].free();
        }
        if sizeof(T) != 0 {
            unsafe alloc.dealloc(ptr, Vector::<T, A>::bytes(cap), alignof(T));
        }
    }
}

extend<T, A: Allocator> Vector<T, A> as Free {
    pub fn free(self: &mut Vector<T, A>) {
        let p = self.ptr;
        if p == null {
            return;
        }
        let n = self.len;
        let cap = self.cap;
        self.ptr = null;
        self.len = 0;
        self.cap = 0;
        if sizeof(A) == 0 {
            let mut a = self.alloc;
            Vector::<T, A>::free_raw(p, &mut a, n, cap);
        } else {
            Vector::<T, A>::free_raw(p, &mut self.alloc, n, cap);
        }
    }
}

extend<T, A: Allocator + Default> Vector<T, A> as Default {
    pub const fn default() Vector<T, A> {
        return Vector::<T, A>::new();
    }
}

extend<T: Clone, A: Allocator + Default> Vector<T, A> as From<[]T> {
    pub fn from(value: []T) Vector<T, A>
        ensures |r| r.view().len() == value.view().len()
    {
        let mut out = Vector::<T, A>::with_capacity(value.len());
        for i in 0..value.len()
            invariant out.invariant() && out.view().len() == i as int
        {
            out.push(value.at(i).clone());
        }
        return out;
    }
}

extend<T: Eq, A: Allocator> Vector<T, A> {
    /// Return true if any element equals `x`.
    ///
    /// Complexity: O(len) linear scan.
    pub const fn contains(self: &Vector<T, A>, x: &T) bool {
        for i in 0..self.len {
            if unsafe self.ptr[i] == *x {
                return true;
            }
        }
        return false;
    }

    /// Return the index of the first element equal to `x`, or [`None`].
    pub const fn position(self: &Vector<T, A>, x: &T) Option<usize> {
        for i in 0..self.len {
            if unsafe self.ptr[i] == *x {
                return Some(i);
            }
        }
        return None;
    }

    /// Remove consecutive equal elements in place, freeing dropped duplicates.
    ///
    /// Complexity: O(len); sort first for global deduplication.
    pub const fn dedup(self: &mut Vector<T, A>)
        ensures self.view().len() <= old(self.view()).len()
    {
        let k = self.as_mut_slice().partition_dedup();
        self.truncate(k);
    }
}

extend<T: Ord, A: Allocator> Vector<T, A> {
    /// Return true if elements are in non-decreasing order.
    pub const fn is_sorted(self: &Vector<T, A>) bool {
        return self.as_slice().is_sorted();
    }

    /// Binary search a sorted vector for `x`, returning `Ok(index)` or `Err(insert_index)`.
    ///
    /// Complexity: O(log len); result is unspecified if unsorted.
    pub const fn binary_search(self: &Vector<T, A>, x: &T) Result<usize, usize> {
        return self.as_slice().binary_search(x);
    }

    /// Sort elements in place in non-decreasing order (unstable, non-allocating pdqsort).
    ///
    /// Complexity: O(len log len) worst case, O(1) space.
    pub const fn sort(self: &mut Vector<T, A>)
        ensures self.view().len() == old(self.view()).len()
        ensures seq_perm(self.view(), old(self.view()))
        ensures seq_sorted(self.view())
        panics if true
    {
        self.as_mut_slice().sort();
    }

    /// Sort elements stably in place with no allocation.
    ///
    /// Complexity: O(len log len) comparisons, O(len log^2 len) moves, O(1) space.
    pub fn sort_stable_in_place(self: &mut Vector<T, A>)
        ensures self.view().len() == old(self.view()).len()
        ensures seq_perm(self.view(), old(self.view()))
        ensures seq_sorted(self.view())
        ensures seq_stable(self.view(), old(self.view()))
        panics if true
    {
        self.as_mut_slice().sort_stable_in_place();
    }

    /// Sort elements stably using temporary scratch memory from the vector's allocator.
    ///
    /// Panics: scratch allocation fails.
    /// Complexity: O(len log len) time, O(len) scratch space.
    pub fn sort_stable(self: &mut Vector<T, A>)
        ensures self.view().len() == old(self.view()).len()
        ensures seq_perm(self.view(), old(self.view()))
        ensures seq_sorted(self.view())
        ensures seq_stable(self.view(), old(self.view()))
        panics if true
    {
        let a = self.alloc;
        self.as_mut_slice().sort_stable_in(a);
    }
}

extend<T, A: Allocator> Vector<T, A> {
    /// Sort elements in place using comparator `cmp` (negative, zero, positive), unstable.
    ///
    /// Complexity: O(len log len) worst case, O(1) space.
    pub const fn sort_by<F: fn(&T, &T) i32>(self: &mut Vector<T, A>, cmp: F)
        ensures self.view().len() == old(self.view()).len()
        ensures cell_free::<T>() ==> seq_perm(self.view(), old(self.view()))
        panics if true
    {
        self.as_mut_slice().sort_by(cmp);
    }

    /// Sort elements stably in place using comparator `cmp` with no allocation.
    pub fn sort_stable_in_place_by<F: fn(&T, &T) i32>(self: &mut Vector<T, A>, cmp: F)
        ensures self.view().len() == old(self.view()).len()
        ensures cell_free::<T>() ==> seq_perm(self.view(), old(self.view()))
        panics if true
    {
        self.as_mut_slice().sort_stable_in_place_by(cmp);
    }

    /// Sort elements in place by derived [`Ord`] key `key` (unstable; `key` runs twice per comparison).
    pub const fn sort_by_key<K: Ord, F: fn(&T) K>(self: &mut Vector<T, A>, key: F)
        ensures self.view().len() == old(self.view()).len()
        ensures cell_free::<T>() ==> seq_perm(self.view(), old(self.view()))
        panics if true
    {
        self.as_mut_slice().sort_by_key::<K, F>(key);
    }

    /// Sort elements stably using comparator `cmp` and scratch memory from the vector's allocator.
    ///
    /// Panics: scratch allocation fails.
    pub fn sort_stable_by<F: fn(&T, &T) i32>(self: &mut Vector<T, A>, cmp: F)
        ensures self.view().len() == old(self.view()).len()
        ensures cell_free::<T>() ==> seq_perm(self.view(), old(self.view()))
        panics if true
    {
        let a = self.alloc;
        self.as_mut_slice().sort_stable_by_in(a, cmp);
    }

    /// Sort elements stably by derived [`Ord`] key `key` using scratch memory from the vector's allocator.
    ///
    /// Panics: scratch allocation fails.
    pub fn sort_stable_by_key<K: Ord, F: fn(&T) K>(self: &mut Vector<T, A>, key: F)
        ensures self.view().len() == old(self.view()).len()
        ensures cell_free::<T>() ==> seq_perm(self.view(), old(self.view()))
        panics if true
    {
        let a = self.alloc;
        self.as_mut_slice().sort_stable_by_key_in::<A, K, F>(a, key);
    }

    /// Remove consecutive elements for which `same(kept, next)` returns true, freeing dropped elements.
    ///
    /// Complexity: O(len).
    pub fn dedup_by<F: fn(&T, &T) bool>(self: &mut Vector<T, A>, same: F)
        ensures self.view().len() <= old(self.view()).len()
        panics if true
    {
        let k = self.as_mut_slice().partition_dedup_by(same);
        self.truncate(k);
    }

    /// Remove consecutive elements with equal [`Eq`] keys, freeing dropped duplicates.
    ///
    /// Complexity: O(len).
    pub fn dedup_by_key<K: Eq, F: fn(&T) K>(self: &mut Vector<T, A>, key: F)
        ensures self.view().len() <= old(self.view()).len()
        panics if true
    {
        let k = self.as_mut_slice().partition_dedup_by_key::<K, F>(key);
        self.truncate(k);
    }
}

/// Exact-size, double-ended borrowing iterator over contiguous `T` elements (returned by [`Vector::iter`], [`Array::iter`], and `StaticVector::iter`).
pub struct VecIter<'a, T> {
    pub data: *const T, /// base pointer to the backing buffer
    pub idx: usize, /// next front element index
    pub stop: usize, /// exclusive back element index
}

extend<T, A: Allocator> Vector<T, A> {
    /// Return a borrowing iterator over the vector's elements in index order.
    pub const fn iter(self: &Vector<T, A>) VecIter<T>
        ensures |r| r.idx == 0 && r.stop == self.len() && r.data == self.ptr
    {
        return VecIter::<T> { data: self.ptr, idx: 0, stop: self.len() };
    }
}

extend<'a, T> VecIter<'a, T> as Iterator<&'a T> {
    pub const fn next(self: &mut VecIter<'a, T>) Option<&'a T>
        ensures |r| old(self.idx) >= old(self.stop) ==> r.is_none() && self.idx == old(self.idx) && self.stop == old(self.stop)
        ensures |r| old(self.idx) < old(self.stop) ==> r.is_some() && self.idx == old(self.idx) + 1 && self.stop == old(self.stop)
    {
        if self.idx >= self.stop {
            return None;
        }
        let r = unsafe &*(self.data + self.idx);
        self.idx = self.idx + 1;
        return Some(r);
    }

    pub const fn size_hint(self: &VecIter<'a, T>) (usize, Option<usize>)
        ensures |r| r.0 == if self.idx <= self.stop {
            self.stop - self.idx
        } else {
            0
        } && r.1 == Option::<usize>::Some(r.0)
    {
        let n = if self.idx <= self.stop {
            self.stop - self.idx
        } else {
            0
        };
        return (n, Option::<usize>::Some(n));
    }

    pub const fn advance_by(self: &mut VecIter<'a, T>, n: usize) bool {
        let rem = if self.idx <= self.stop {
            self.stop - self.idx
        } else {
            0
        };
        if n <= rem {
            self.idx = self.idx + n;
            return true;
        }
        if self.idx < self.stop {
            self.idx = self.stop;
        }
        return false;
    }
}

extend<'a, T> VecIter<'a, T> as DoubleEndedIterator<&'a T> {
    pub const fn next_back(self: &mut VecIter<'a, T>) Option<&'a T>
        ensures |r| old(self.idx) >= old(self.stop) ==> r.is_none() && self.idx == old(self.idx) && self.stop == old(self.stop)
        ensures |r| old(self.idx) < old(self.stop) ==> r.is_some() && self.idx == old(self.idx) && self.stop == old(self.stop) - 1
    {
        if self.idx >= self.stop {
            return None;
        }
        self.stop = self.stop - 1;
        return Some(unsafe &*(self.data + self.stop));
    }
}

extend<T, A: Allocator> Vector<T, A> as Len {
    pub const fn len(self: &Vector<T, A>) usize
        ensures |r| r as int == self.view().len()
    {
        return self.len;
    }
}

extend<T, A: Allocator> Vector<T, A> as Index<T, []T> {
    pub const fn index(self: &Vector<T, A>, i: usize) &T {
        if i >= self.len {
            panic_parts(type_info::<Self>().qualified_name, "[i]: index out of bounds");
        }
        return &unsafe self.ptr[i];
    }
    pub const fn index_range(self: &Vector<T, A>, r: Range<usize>) []T {
        if r.inclusive && r.end >= self.len {
            panic_parts(type_info::<Self>().qualified_name, "[a..b]: range out of bounds");
        }
        let hi = if r.inclusive {
            r.end + 1
        } else {
            r.end
        };
        if r.start > hi || hi > self.len {
            panic_parts(type_info::<Self>().qualified_name, "[a..b]: range out of bounds");
        }
        return unsafe Slice::<T> { ptr: self.ptr + r.start, len: hi - r.start };
    }
}

extend<T, A: Allocator> Vector<T, A> as IndexMut<T, []mut T> {
    pub const fn index_mut(self: &mut Vector<T, A>, i: usize) &mut T {
        if i >= self.len {
            panic_parts(type_info::<Self>().qualified_name, "[i]: index out of bounds");
        }
        return &mut unsafe self.ptr[i];
    }
    pub const fn index_range_mut(self: &mut Vector<T, A>, r: Range<usize>) []mut T {
        if r.inclusive && r.end >= self.len {
            panic_parts(type_info::<Self>().qualified_name, "[a..b]: range out of bounds");
        }
        let hi = if r.inclusive {
            r.end + 1
        } else {
            r.end
        };
        if r.start > hi || hi > self.len {
            panic_parts(type_info::<Self>().qualified_name, "[a..b]: range out of bounds");
        }
        return unsafe SliceMut::<T> { ptr: self.ptr + r.start, len: hi - r.start };
    }
}

extend<T: Clone, A: Allocator> Vector<T, A> as Clone {
    pub const fn clone(self: &Vector<T, A>) Vector<T, A>
        ensures |r| r.view().len() == self.view().len()
        ensures |r| forall k in 0..self.view().len() { clone_keeps(&self.view()[k], &r.view()[k]) }
    {
        let mut out = Vector::<T, A>::with_capacity_in(self.alloc, self.len());
        for i in 0..self.len()
            invariant out.invariant() && out.view().len() == i as int
            invariant forall k in 0..i as int { clone_keeps(&self.view()[k], &out.view()[k]) }
        {
            let e = self.at(i);
            out.push(e.clone());
        }
        return out;
    }
}

extend<T: Eq, A: Allocator> Vector<T, A> as Eq {
    spec fn equiv(self: &Vector<T, A>, other: &Vector<T, A>) bool {
        return seq_equiv(self.view(), other.view());
    }

    pub const fn eq(self: &Vector<T, A>, other: &Vector<T, A>) bool {
        if self.len() != other.len() {
            return false;
        }
        for i in 0..self.len()
            invariant forall k in 0..i as int { T::equiv(&self.view()[k], &other.view()[k]) }
        {
            if self[i] != other[i] {
                return false;
            }
        }
        return true;
    }

    lemma equiv_refl(a: &Vector<T, A>) {
        seq_equiv_refl(a.view());
    }

    lemma equiv_sym(a: &Vector<T, A>, b: &Vector<T, A>) {
        seq_equiv_sym(a.view(), b.view());
    }

    lemma equiv_trans(a: &Vector<T, A>, b: &Vector<T, A>, c: &Vector<T, A>) {
        seq_equiv_trans(a.view(), b.view(), c.view());
    }
}

extend<T: Hash, A: Allocator> Vector<T, A> as Hash {
    spec fn hash_chunks(self: &Vector<T, A>) Seq<Seq<u8>> {
        return chunks_of(Seq::<Seq<u8>>::empty().push(le_u64(self.len() as u64)), self.view(), self.len() as int);
    }

    lemma hash_equiv(a: &Vector<T, A>, b: &Vector<T, A>) {
        chunks_of_equiv(Seq::<Seq<u8>>::empty().push(le_u64(a.len() as u64)), a.view(), b.view(), a.len() as int);
    }

    pub fn hash_into<H: Hasher>(self: &Vector<T, A>, h: &mut H) {
        ghost let h0 = &old(*h);
        after_one(h0, le_u64(self.len() as u64));
        h.write_u64(self.len() as u64);
        for i in 0..self.len()
            invariant *h == after_all(
                h0,
                chunks_of(Seq::<Seq<u8>>::empty().push(le_u64(self.len() as u64)), self.view(), i as int),
            )
        {
            after_all_concat(
                h0,
                &*h,
                chunks_of(Seq::<Seq<u8>>::empty().push(le_u64(self.len() as u64)), self.view(), i as int),
                self.view()[i as int].hash_chunks(),
            );
            self.at(i).hash_into(h);
        }
    }
}

extend<T: Hash + Eq, A: Allocator> Slice<T> as Equivalent<Vector<T, A>> {
    pub const fn equivalent(self: &Slice<T>, key: &Vector<T, A>) bool {
        return *self == key.as_slice();
    }
}

extend<T: Format, A: Allocator> Vector<T, A> as Format {
    pub fn fmt(self: &Vector<T, A>) String {
        let mut s = String::from_str("[");
        for i in 0..self.len() {
            if i > 0 {
                s.push_str(", ");
            }
            let e = self.at(i);
            let es = e.fmt();
            s.push_string(&es);
        }
        s.push_str("]");
        return s;
    }
}

extend<T, A: Allocator> Vector<T, A> as AsSlice<T> {
    pub const fn as_slice(self: &Vector<T, A>) []T {
        return unsafe Slice::<T> { ptr: self.ptr, len: self.len };
    }
}

extend<T, A: Allocator> Vector<T, A> as AsSliceMut<T> {
    pub const fn as_mut_slice(self: &mut Vector<T, A>) []mut T {
        return unsafe SliceMut::<T> { ptr: self.ptr, len: self.len };
    }
}
