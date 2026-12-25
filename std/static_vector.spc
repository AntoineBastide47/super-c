// Fixed-capacity inline vector `StaticVector<T, const N: usize>` with no heap allocation.
// Stores up to `N` live elements inline; `push` and `insert` panic when full, and only the
// first `len` slots hold live values. Conditionally `Free` when `T: Free`, deep-freeing live
// elements at scope exit; exposes slice views (`AsSlice`, `AsSliceMut`) and indexing.
import std::spec::seq as *;

/// Fixed-capacity stack-backed vector holding at most `N` elements with no heap allocation.
///
/// ```superc
/// let mut v = StaticVector::<i32, 4>::new();
/// v.push(10);
/// v.push(20);
/// assert_eq(v.len(), 2);
/// assert_eq(v.pop().unwrap(), 20);
/// assert_eq(*v.at(0), 10);
/// ```
pub struct StaticVector<T, const N: usize>
    invariant self.len <= N
{
    data: [T; N],
    len: usize,
}

extend<T, const N: usize> StaticVector<T, N> {
    /// Construct an empty vector with capacity `N`.
    pub const fn new() StaticVector<T, N>
        ensures |r| r.len == 0
    {
        // Only slots `0..len` are ever read or freed; uninitialized tail slots stay untouched.
        let mut v = Uninit::<StaticVector<T, N>> { none: 0 };
        let p = (&mut v.value.len) as *mut usize;
        unsafe *p = 0;
        return unsafe v.value;
    }

    /// Return the fixed maximum capacity `N`.
    pub const fn capacity(self: &StaticVector<T, N>) usize {
        return N;
    }

    /// Return true if no elements are stored.
    pub const fn is_empty(self: &StaticVector<T, N>) bool {
        return self.len == 0;
    }

    /// Return true if `len == N`.
    pub const fn is_full(self: &StaticVector<T, N>) bool {
        return self.len == N;
    }

    /// Append `value` to the end of the vector.
    ///
    /// Panics: vector is already full (`len == N`).
    pub const fn push(self: &mut StaticVector<T, N>, value: T)
        panics if self.len == N
        ensures self.len == old(self.len) + 1 && self.data[old(self.len)] == value
        ensures forall k in 0..old(self.len) { self.data[k] == old(self.data)[k] }
    {
        if self.len == N {
            panic("StaticVector::push on a full vector");
        }
        let p = (&mut unsafe self.data[0]) as *mut T;
        unsafe p[self.len] = value;
        self.len = self.len + 1;
    }

    /// Remove and return the last element, or `None` if empty.
    pub const fn pop(self: &mut StaticVector<T, N>) Option<T> {
        if self.len == 0 {
            return None;
        }
        self.len = self.len - 1;
        let p = (&mut unsafe self.data[0]) as *mut T;
        return Some(unsafe p[self.len]);
    }

    /// Borrow the element at `index`.
    ///
    /// Panics: `index >= len`.
    pub const fn at(self: &StaticVector<T, N>, index: usize) &T {
        if index >= self.len {
            panic("StaticVector::at: index out of bounds");
        }
        return &self.data[index];
    }

    /// Borrow the element at `index` without bounds checking.
    ///
    /// Safety: caller must ensure `index < len`.
    pub unsafe const fn get_unsafe(self: &StaticVector<T, N>, index: usize) &T {
        return &self.data[index];
    }

    /// Borrow the element at `index`, or return `None` if out of bounds.
    pub const fn get(self: &StaticVector<T, N>, index: usize) Option<&T> {
        if index >= self.len {
            return None;
        }
        return Some(&self.data[index]);
    }

    /// Free the element at `index` and store `value` in its place.
    ///
    /// Panics: `index >= len`.
    pub const fn set(self: &mut StaticVector<T, N>, index: usize, value: T) {
        if index >= self.len {
            panic("StaticVector::set: index out of bounds");
        }
        let p = (&mut unsafe self.data[0]) as *mut T;
        // Raw pointer overwrite does not drop the previous element; free it explicitly.
        unsafe p[index].free();
        unsafe p[index] = value;
    }

    /// Borrow the first element, or return `None` if empty.
    pub const fn first(self: &StaticVector<T, N>) Option<&T> {
        return self.get(0);
    }

    /// Borrow the last element, or return `None` if empty.
    pub const fn last(self: &StaticVector<T, N>) Option<&T> {
        if self.len == 0 {
            return None;
        }
        return Some(&self.data[self.len - 1]);
    }

    /// Free all live elements and reset length to 0.
    pub const fn clear(self: &mut StaticVector<T, N>) {
        let n = self.len;
        self.len = 0;
        let p = (&mut unsafe self.data[0]) as *mut T;
        for i in 0..n {
            unsafe p[i].free();
        }
    }

    /// Shorten the vector to `new_len` elements, freeing dropped tail elements (no-op if `new_len >= len`).
    pub const fn truncate(self: &mut StaticVector<T, N>, new_len: usize) {
        if new_len < self.len {
            let old_len = self.len;
            self.len = new_len;
            let p = (&mut unsafe self.data[0]) as *mut T;
            for i in new_len..old_len {
                unsafe p[i].free();
            }
        }
    }

    /// Return a raw read-only pointer to the inline storage.
    ///
    /// Ownership: invalidated when `self` is moved.
    pub const fn as_ptr(self: &StaticVector<T, N>) *const T {
        return &unsafe self.data[0];
    }

    /// Insert `value` at `index`, shifting elements at `index..len` right by one.
    ///
    /// Panics: vector is full (`len == N`) or `index > len`.
    /// Complexity: O(len - index).
    pub const fn insert(self: &mut StaticVector<T, N>, index: usize, value: T)
        panics if self.len == N || index > self.len
    {
        if self.len == N {
            panic("StaticVector::insert on a full vector");
        }
        if index > self.len {
            panic("StaticVector::insert: index out of bounds");
        }
        let p = (&mut unsafe self.data[0]) as *mut T;
        let mut i = self.len;
        while i > index
            invariant i <= self.len && self.len < N
        {
            unsafe p[i] = unsafe p[i - 1];
            i = i - 1;
        }
        unsafe p[index] = value;
        self.len = self.len + 1;
    }

    /// Remove and return the element at `index`, shifting later elements left, or `None` if out of bounds.
    ///
    /// Complexity: O(len - index).
    pub const fn remove(self: &mut StaticVector<T, N>, index: usize) Option<T> {
        if index >= self.len {
            return None;
        }
        let p = (&mut unsafe self.data[0]) as *mut T;
        let removed = unsafe p[index];
        let mut i = index;
        while i + 1 < self.len
            invariant i < self.len && self.len <= N
        {
            unsafe p[i] = unsafe p[i + 1];
            i = i + 1;
        }
        self.len = self.len - 1;
        return Some(removed);
    }

    /// Swap the elements at indices `i` and `j`.
    ///
    /// Panics: `i >= len` or `j >= len`.
    pub const fn swap(self: &mut StaticVector<T, N>, i: usize, j: usize) {
        if i >= self.len || j >= self.len {
            panic("StaticVector::swap: index out of bounds");
        }
        let p = (&mut unsafe self.data[0]) as *mut T;
        let tmp = unsafe p[i];
        unsafe p[i] = unsafe p[j];
        unsafe p[j] = tmp;
    }

    /// Remove and return the element at `index` by swapping in the last element, or `None` if out of bounds.
    ///
    /// Complexity: O(1); does not preserve element order.
    pub const fn swap_remove(self: &mut StaticVector<T, N>, index: usize) Option<T> {
        if index >= self.len {
            return None;
        }
        let p = (&mut unsafe self.data[0]) as *mut T;
        let removed = unsafe p[index];
        self.len = self.len - 1;
        unsafe p[index] = unsafe p[self.len];
        return Some(removed);
    }

    /// Reverse the live elements in place.
    pub const fn reverse(self: &mut StaticVector<T, N>) {
        self.as_mut_slice().reverse();
    }

    /// Build a new [`StaticVector`] by applying `f` to a borrow of each live element.
    pub const fn map<U, F: fn(&T) U>(self: &StaticVector<T, N>, f: F) StaticVector<U, N> {
        let mut out = StaticVector::<U, N>::new();
        for i in 0..self.len {
            out.push(f(self.at(i)));
        }
        return out;
    }

    /// Borrow the first live element satisfying `pred`, or return `None`.
    pub const fn find<F: fn(&T) bool>(self: &StaticVector<T, N>, pred: F) Option<&T> {
        for i in 0..self.len {
            if pred(self.at(i)) {
                return Some(&self.data[i]);
            }
        }
        return None;
    }

    /// Retain only elements satisfying `pred` in order, freeing rejected elements.
    pub const fn retain<F: fn(&T) bool>(self: &mut StaticVector<T, N>, pred: F)
        ensures self.len <= old(self.len)
    {
        // Zero `len` while compacting so an abort mid-loop never leaves moved/freed slots marked live.
        let n = self.len;
        self.len = 0;
        let p = (&mut unsafe self.data[0]) as *mut T;
        let mut w: usize = 0;
        for i in 0..n
            invariant self.len == 0 && w <= i && i <= n && n <= N
        {
            if pred(&self.data[i]) {
                if w != i {
                    unsafe p[w] = unsafe p[i];
                }
                w = w + 1;
            } else {
                unsafe p[i].free();
            }
        }
        self.len = w;
    }

    /// Return a borrowing iterator over live elements in index order.
    pub const fn iter(self: &StaticVector<T, N>) VecIter<T>
        ensures |r| r.idx == 0 && r.stop == self.len
    {
        return VecIter::<T> { data: self.as_ptr(), idx: 0, stop: self.len };
    }
}

extend<T: Free, const N: usize> StaticVector<T, N> as Free {
    pub fn free(self: &mut StaticVector<T, N>) {
        for i in 0..self.len {
            self.data[i].free();
        }
        self.len = 0;
    }
}

extend<T, const N: usize> StaticVector<T, N> as Default {
    pub const fn default() StaticVector<T, N> {
        return StaticVector::<T, N>::new();
    }
}

extend<T: Eq, const N: usize> StaticVector<T, N> {
    /// Return true if any live element equals `x`.
    ///
    /// Complexity: O(len) linear scan.
    pub const fn contains(self: &StaticVector<T, N>, x: &T) bool {
        for i in 0..self.len {
            if self.data[i] == *x {
                return true;
            }
        }
        return false;
    }

    /// Return the index of the first live element equal to `x`, or `None`.
    pub const fn position(self: &StaticVector<T, N>, x: &T) Option<usize> {
        for i in 0..self.len {
            if self.data[i] == *x {
                return Some(i);
            }
        }
        return None;
    }

    /// Remove consecutive equal elements in place, freeing dropped duplicates.
    ///
    /// Complexity: O(len); sort first for global deduplication.
    pub const fn dedup(self: &mut StaticVector<T, N>) {
        let k = self.as_mut_slice().partition_dedup();
        self.truncate(k);
    }
}

extend<T: Ord, const N: usize> StaticVector<T, N> {
    /// Return true if live elements are in non-decreasing order.
    pub const fn is_sorted(self: &StaticVector<T, N>) bool {
        return self.as_slice().is_sorted();
    }

    /// Binary search a sorted vector for `x`, returning `Ok(index)` or `Err(insert_index)`.
    ///
    /// Complexity: O(log len); result is unspecified if unsorted.
    pub const fn binary_search(self: &StaticVector<T, N>, x: &T) Result<usize, usize> {
        return self.as_slice().binary_search(x);
    }

    /// Sort live elements in place in non-decreasing order (unstable, non-allocating).
    ///
    /// Complexity: O(len log len) worst case.
    pub const fn sort(self: &mut StaticVector<T, N>) {
        self.as_mut_slice().sort();
    }

    /// Sort live elements stably in place with no allocation.
    ///
    /// Complexity: O(len log len) comparisons, O(len log^2 len) moves, O(1) space.
    pub fn sort_stable_in_place(self: &mut StaticVector<T, N>) {
        self.as_mut_slice().sort_stable_in_place();
    }
}

extend<T, const N: usize> StaticVector<T, N> {
    /// Sort live elements in place using comparator `cmp` (negative, zero, positive), unstable.
    pub const fn sort_by<F: fn(&T, &T) i32>(self: &mut StaticVector<T, N>, cmp: F) {
        self.as_mut_slice().sort_by(cmp);
    }

    /// Sort live elements stably in place using comparator `cmp` with no allocation.
    pub fn sort_stable_in_place_by<F: fn(&T, &T) i32>(self: &mut StaticVector<T, N>, cmp: F) {
        self.as_mut_slice().sort_stable_in_place_by(cmp);
    }

    /// Sort live elements in place by derived [`Ord`] key `key` (unstable; `key` runs twice per comparison).
    pub const fn sort_by_key<K: Ord, F: fn(&T) K>(self: &mut StaticVector<T, N>, key: F) {
        self.as_mut_slice().sort_by_key::<K, F>(key);
    }
}

extend<T, const N: usize> StaticVector<T, N> as Len {
    pub const fn len(self: &StaticVector<T, N>) usize {
        return self.len;
    }
}

extend<T, const N: usize> StaticVector<T, N> as Index<T, []T> {
    pub const fn index(self: &StaticVector<T, N>, i: usize) &T {
        if i >= self.len {
            panic_parts(type_info::<Self>().qualified_name, "[i]: index out of bounds");
        }
        return &self.data[i];
    }
    pub const fn index_range(self: &StaticVector<T, N>, r: Range<usize>) []T {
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
        return unsafe Slice::<T> { ptr: self.as_ptr() + r.start, len: hi - r.start };
    }
}

extend<T, const N: usize> StaticVector<T, N> as IndexMut<T, []mut T> {
    pub const fn index_mut(self: &mut StaticVector<T, N>, i: usize) &mut T {
        if i >= self.len {
            panic_parts(type_info::<Self>().qualified_name, "[i]: index out of bounds");
        }
        return &mut self.data[i];
    }
    pub const fn index_range_mut(self: &mut StaticVector<T, N>, r: Range<usize>) []mut T {
        if r.inclusive && r.end >= self.len {
            panic_parts(type_info::<Self>().qualified_name, "[a..b]: range out of bounds");
        }
        let hi = if r.inclusive {
            r.end + 1
        } else {
            r.end
        };
        let p = (&mut unsafe self.data[0]) as *mut T;
        if r.start > hi || hi > self.len {
            panic_parts(type_info::<Self>().qualified_name, "[a..b]: range out of bounds");
        }
        return unsafe SliceMut::<T> { ptr: p + r.start, len: hi - r.start };
    }
}

extend<T: Clone, const N: usize> StaticVector<T, N> as Clone {
    pub const fn clone(self: &StaticVector<T, N>) StaticVector<T, N> {
        let mut out = StaticVector::<T, N>::new();
        for i in 0..self.len
            invariant out.len == i && forall k in 0..i { clone_keeps(&self.data[k], &out.data[k]) }
        {
            out.push(self.data[i].clone());
        }
        return out;
    }
}

extend<T: Eq, const N: usize> StaticVector<T, N> as Eq {
    spec fn equiv(self: &StaticVector<T, N>, other: &StaticVector<T, N>) bool {
        return self.len == other.len && forall k in 0..self.len { T::equiv(&self.data[k], &other.data[k]) };
    }

    pub const fn eq(self: &StaticVector<T, N>, other: &StaticVector<T, N>) bool {
        if self.len != other.len {
            return false;
        }
        let mut i: usize = 0;
        while i < self.len
            invariant i <= self.len && forall k in 0..i { T::equiv(&self.data[k], &other.data[k]) }
        {
            if self.data[i] != other.data[i] {
                return false;
            }
            i += 1;
        }
        return true;
    }

    lemma equiv_refl(a: &StaticVector<T, N>) {
        fixed_equiv_refl(&a.data, a.len);
    }

    lemma equiv_sym(a: &StaticVector<T, N>, b: &StaticVector<T, N>) {
        fixed_equiv_sym(&a.data, &b.data, a.len);
    }

    lemma equiv_trans(a: &StaticVector<T, N>, b: &StaticVector<T, N>, c: &StaticVector<T, N>) {
        fixed_equiv_trans(&a.data, &b.data, &c.data, a.len);
    }
}

extend<T: Hash, const N: usize> StaticVector<T, N> as Hash {
    spec fn hash_chunks(self: &StaticVector<T, N>) Seq<Seq<u8>> {
        return fixed_chunks(chunk_u64(self.len as u64), &self.data, self.len as int);
    }

    lemma hash_equiv(a: &StaticVector<T, N>, b: &StaticVector<T, N>) {
        fixed_chunks_equiv(chunk_u64(a.len as u64), &a.data, &b.data, a.len, a.len as int);
    }

    pub fn hash_into<H: Hasher>(self: &StaticVector<T, N>, h: &mut H) {
        ghost let h0 = &old(*h);
        after_one(h0, le_u64(self.len() as u64));
        h.write_u64(self.len() as u64);
        for i in 0..self.len()
            invariant *h == after_all(h0, fixed_chunks(chunk_u64(self.len as u64), &self.data, i as int))
        {
            ghost let m = &*h;
            self.data[i].hash_into(h);
            after_all_concat(
                h0,
                m,
                fixed_chunks(chunk_u64(self.len as u64), &self.data, i as int),
                self.data[i].hash_chunks(),
            );
        }
    }
}

extend<T: Format, const N: usize> StaticVector<T, N> as Format {
    pub fn fmt(self: &StaticVector<T, N>) String {
        let mut s = String::from_str("[");
        for i in 0..self.len {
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

extend<T, const N: usize> StaticVector<T, N> as AsSlice<T> {
    pub const fn as_slice(self: &StaticVector<T, N>) []T {
        return unsafe Slice::<T> { ptr: &self.data[0], len: self.len };
    }
}

extend<T, const N: usize> StaticVector<T, N> as AsSliceMut<T> {
    pub const fn as_mut_slice(self: &mut StaticVector<T, N>) []mut T {
        return unsafe SliceMut::<T> { ptr: &mut self.data[0], len: self.len };
    }
}
