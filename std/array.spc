// Fixed-length inline array `Array<T, const N: usize>` with all `N` slots always initialized.
// Stores elements inline with no heap allocation and provides length-preserving sequence methods,
// slice views (`AsSlice`, `AsSliceMut`), indexing, and conditional `Free`, `Clone`, `Eq`, `Hash`,
// `Format`, and `Default` conformances.
import std::spec::seq as *;

/// Fixed-size inline array of `N` always-initialized elements (distinct from builtin `[T; N]`).
///
/// ```superc
/// let mut a = Array::<i32, 3>::filled(&5);
/// a.set(1, 2);
/// a.sort();
/// assert_eq(*a.at(0), 2);
/// assert_eq(*a.at(2), 5);
/// ```
pub struct Array<T, const N: usize> {
    data: [T; N],
}

// Safety: element zeroability is checked on `T` by the compiler's `Zeroable` check.
unsafe extend<T, const N: usize> Array<T, N> as Zeroable {}

extern "C" {
    fn memcpy(dst: *mut void, src: *const void, n: usize) *mut void;
}

extend<T, const N: usize> Array<T, N> as Len {
    pub const fn len(self: &Array<T, N>) usize {
        return N;
    }
}

extend<T, const N: usize> Array<T, N> {
    /// Return the fixed capacity `N`.
    pub const fn capacity(self: &Array<T, N>) usize {
        return N;
    }

    /// Return true if `N == 0`.
    pub const fn is_empty(self: &Array<T, N>) bool {
        return N == 0;
    }

    /// Borrow the element at `index`.
    ///
    /// Panics: `index >= N`.
    pub const fn at(self: &Array<T, N>, index: usize) &T {
        if index >= N {
            panic("Array::at: index out of bounds");
        }
        return &self.data[index];
    }

    /// Borrow the element at `index` without bounds checking.
    ///
    /// Safety: caller must ensure `index < N`.
    pub unsafe const fn get_unsafe(self: &Array<T, N>, index: usize) &T {
        return &self.data[index];
    }

    /// Borrow the element at `index`, or return `None` when out of bounds.
    pub const fn get(self: &Array<T, N>, index: usize) Option<&T> {
        if index >= N {
            return None;
        }
        return Some(&self.data[index]);
    }

    /// Replace the element at `index` with `value`, freeing the replaced element.
    ///
    /// Panics: `index >= N`.
    pub const fn set(self: &mut Array<T, N>, index: usize, value: T) {
        if index >= N {
            panic("Array::set: index out of bounds");
        }
        self.data[index] = value;
    }

    /// Borrow the first element, or return `None` if `N == 0`.
    pub const fn first(self: &Array<T, N>) Option<&T> {
        return self.get(0);
    }

    /// Borrow the last element, or return `None` if `N == 0`.
    pub const fn last(self: &Array<T, N>) Option<&T> {
        if N == 0 {
            return None;
        }
        return Some(&self.data[N - 1]);
    }

    /// Return a raw read-only pointer to the inline element storage.
    ///
    /// Ownership: invalidated when `self` is moved.
    pub const fn as_ptr(self: &Array<T, N>) *const T {
        return &unsafe self.data[0];
    }

    /// Copy `n` raw bytes from `src` directly into the inline storage without freeing overwritten elements.
    ///
    /// Safety: `src` must be valid for `n` readable bytes, `n <= N * sizeof(T)`, and the copied bytes must form valid `T` values; overwritten `Free` elements are not dropped.
    pub unsafe const fn copy_from(self: &mut Array<T, N>, src: *const void, n: usize) {
        memcpy(&mut self.data[0], src, n);
    }

    /// Swap the elements at indices `i` and `j`.
    ///
    /// Panics: `i >= N` or `j >= N`.
    pub const fn swap(self: &mut Array<T, N>, i: usize, j: usize) {
        if i >= N || j >= N {
            panic("Array::swap: index out of bounds");
        }
        let p = (&mut unsafe self.data[0]) as *mut T;
        let tmp = unsafe p[i];
        unsafe p[i] = unsafe p[j];
        unsafe p[j] = tmp;
    }

    /// Reverse the elements in place.
    pub const fn reverse(self: &mut Array<T, N>) {
        self.as_mut_slice().reverse();
    }

    /// Build a new [`Array`] by applying `f` to a borrow of each element in order.
    pub const fn map<U, F: fn(&T) U>(self: &Array<T, N>, f: F) Array<U, N> {
        // Every slot `0..N` is initialized before returning `out.value`.
        let mut out = Uninit::<Array<U, N>> { none: 0 };
        let p = (&mut unsafe out.value.data[0]) as *mut U;
        for i in 0..N {
            unsafe p[i] = f(self.at(i));
        }
        return unsafe out.value;
    }

    /// Borrow the first element satisfying `pred`, or return `None`.
    pub const fn find<F: fn(&T) bool>(self: &Array<T, N>, pred: F) Option<&T> {
        for i in 0..N {
            if pred(self.at(i)) {
                return Some(&self.data[i]);
            }
        }
        return None;
    }

    /// Return a borrowing iterator over all elements in index order.
    pub const fn iter(self: &Array<T, N>) VecIter<T> {
        return VecIter::<T> { data: self.as_ptr(), idx: 0, stop: N };
    }
}

extend<T: Default, const N: usize> Array<T, N> {
    /// Construct an array with every slot initialized to `T::default()`.
    pub const fn new() Array<T, N> {
        let mut a = Uninit::<Array<T, N>> { none: 0 };
        let p = (&mut unsafe a.value.data[0]) as *mut T;
        for i in 0..N {
            unsafe p[i] = T::default();
        }
        return unsafe a.value;
    }
}

extend<T: Clone, const N: usize> Array<T, N> {
    /// Construct an array with every slot initialized to `x.clone()`.
    pub const fn filled(x: &T) Array<T, N> {
        let mut a = Uninit::<Array<T, N>> { none: 0 };
        let p = (&mut unsafe a.value.data[0]) as *mut T;
        for i in 0..N {
            unsafe p[i] = x.clone();
        }
        return unsafe a.value;
    }
}

extend<T: Free, const N: usize> Array<T, N> as Free {
    pub fn free(self: &mut Array<T, N>) {
        for i in 0..N {
            self.data[i].free();
        }
    }
}

extend<T: Default, const N: usize> Array<T, N> as Default {
    pub const fn default() Array<T, N> {
        return Array::<T, N>::new();
    }
}

extend<T: Eq, const N: usize> Array<T, N> {
    /// Return true if any element equals `x`.
    ///
    /// Complexity: O(N) linear scan.
    pub const fn contains(self: &Array<T, N>, x: &T) bool {
        for i in 0..N {
            if self.data[i] == *x {
                return true;
            }
        }
        return false;
    }

    /// Return the index of the first element equal to `x`, or `None`.
    pub const fn position(self: &Array<T, N>, x: &T) Option<usize> {
        for i in 0..N {
            if self.data[i] == *x {
                return Some(i);
            }
        }
        return None;
    }
}

extend<T: Ord, const N: usize> Array<T, N> {
    /// Return true if elements are in non-decreasing order.
    pub const fn is_sorted(self: &Array<T, N>) bool {
        return self.as_slice().is_sorted();
    }

    /// Binary search a sorted array for `x`, returning `Ok(index)` if found or `Err(insert_index)`.
    ///
    /// Complexity: O(log N); result is unspecified if the array is not sorted.
    pub const fn binary_search(self: &Array<T, N>, x: &T) Result<usize, usize> {
        return self.as_slice().binary_search(x);
    }

    /// Sort elements in place in non-decreasing order (unstable, non-allocating).
    ///
    /// Complexity: O(N log N) worst case.
    pub const fn sort(self: &mut Array<T, N>) {
        self.as_mut_slice().sort();
    }

    /// Sort elements in place in non-decreasing order while preserving relative order of equal elements.
    ///
    /// Complexity: O(N log N) comparisons, O(N log^2 N) moves, O(1) space.
    pub fn sort_stable_in_place(self: &mut Array<T, N>) {
        self.as_mut_slice().sort_stable_in_place();
    }
}

extend<T, const N: usize> Array<T, N> {
    /// Sort elements in place using comparator `cmp` (negative, zero, positive), unstable.
    ///
    /// Complexity: O(N log N) worst case, O(1) space.
    pub const fn sort_by<F: fn(&T, &T) i32>(self: &mut Array<T, N>, cmp: F) {
        self.as_mut_slice().sort_by(cmp);
    }

    /// Sort elements in place stably using comparator `cmp` with no allocation.
    pub fn sort_stable_in_place_by<F: fn(&T, &T) i32>(self: &mut Array<T, N>, cmp: F) {
        self.as_mut_slice().sort_stable_in_place_by(cmp);
    }

    /// Sort elements in place by derived [`Ord`] key `key` (unstable; `key` is called twice per comparison).
    pub const fn sort_by_key<K: Ord, F: fn(&T) K>(self: &mut Array<T, N>, key: F) {
        self.as_mut_slice().sort_by_key::<K, F>(key);
    }
}

extend<T, const N: usize> Array<T, N> as Index<T, []T> {
    pub const fn index(self: &Array<T, N>, i: usize) &T {
        if i >= N {
            panic_parts(type_info::<Self>().qualified_name, "[i]: index out of bounds");
        }
        return &self.data[i];
    }
    pub const fn index_range(self: &Array<T, N>, r: Range<usize>) []T {
        if r.inclusive && r.end >= N {
            panic_parts(type_info::<Self>().qualified_name, "[a..b]: range out of bounds");
        }
        let hi = if r.inclusive {
            r.end + 1
        } else {
            r.end
        };
        if r.start > hi || hi > N {
            panic_parts(type_info::<Self>().qualified_name, "[a..b]: range out of bounds");
        }
        return unsafe Slice::<T> { ptr: self.as_ptr() + r.start, len: hi - r.start };
    }
}

extend<T, const N: usize> Array<T, N> as IndexMut<T, []mut T> {
    pub const fn index_mut(self: &mut Array<T, N>, i: usize) &mut T {
        if i >= N {
            panic_parts(type_info::<Self>().qualified_name, "[i]: index out of bounds");
        }
        return &mut self.data[i];
    }
    pub const fn index_range_mut(self: &mut Array<T, N>, r: Range<usize>) []mut T {
        if r.inclusive && r.end >= N {
            panic_parts(type_info::<Self>().qualified_name, "[a..b]: range out of bounds");
        }
        let hi = if r.inclusive {
            r.end + 1
        } else {
            r.end
        };
        let p = (&mut unsafe self.data[0]) as *mut T;
        if r.start > hi || hi > N {
            panic_parts(type_info::<Self>().qualified_name, "[a..b]: range out of bounds");
        }
        return unsafe SliceMut::<T> { ptr: p + r.start, len: hi - r.start };
    }
}

extend<T: Clone, const N: usize> Array<T, N> as Clone {
    pub const fn clone(self: &Array<T, N>) Array<T, N> {
        let mut out = Uninit::<Array<T, N>> { none: 0 };
        let p = (&mut unsafe out.value.data[0]) as *mut T;
        for i in 0..N
            invariant forall k in 0..i { clone_keeps(&self.data[k], &unsafe out.value.data[k]) }
        {
            unsafe p[i] = self.data[i].clone();
        }
        return unsafe out.value;
    }
}

extend<T: Eq, const N: usize> Array<T, N> as Eq {
    spec fn equiv(self: &Array<T, N>, other: &Array<T, N>) bool {
        return forall k in 0..N { T::equiv(&self.data[k], &other.data[k]) };
    }

    pub const fn eq(self: &Array<T, N>, other: &Array<T, N>) bool {
        let mut i: usize = 0;
        while i < N
            invariant i <= N && forall k in 0..i { T::equiv(&self.data[k], &other.data[k]) }
        {
            if self.data[i] != other.data[i] {
                return false;
            }
            i += 1;
        }
        return true;
    }

    lemma equiv_refl(a: &Array<T, N>) {
        fixed_equiv_refl(&a.data, N);
    }

    lemma equiv_sym(a: &Array<T, N>, b: &Array<T, N>) {
        fixed_equiv_sym(&a.data, &b.data, N);
    }

    lemma equiv_trans(a: &Array<T, N>, b: &Array<T, N>, c: &Array<T, N>) {
        fixed_equiv_trans(&a.data, &b.data, &c.data, N);
    }
}

extend<T: Hash, const N: usize> Array<T, N> as Hash {
    spec fn hash_chunks(self: &Array<T, N>) Seq<Seq<u8>> {
        return fixed_chunks(chunk_u64(N as u64), &self.data, N as int);
    }

    lemma hash_equiv(a: &Array<T, N>, b: &Array<T, N>) {
        fixed_chunks_equiv(chunk_u64(N as u64), &a.data, &b.data, N, N as int);
    }

    pub fn hash_into<H: Hasher>(self: &Array<T, N>, h: &mut H) {
        ghost let h0 = &old(*h);
        after_one(h0, le_u64(self.len() as u64));
        h.write_u64(self.len() as u64);
        for i in 0..self.len()
            invariant *h == after_all(h0, fixed_chunks(chunk_u64(N as u64), &self.data, i as int))
        {
            ghost let m = &*h;
            self.data[i].hash_into(h);
            after_all_concat(h0, m, fixed_chunks(chunk_u64(N as u64), &self.data, i as int), self.data[i].hash_chunks());
        }
    }
}

extend<T: Format, const N: usize> Array<T, N> as Format {
    pub fn fmt(self: &Array<T, N>) String {
        let mut s = String::from_str("[");
        for i in 0..N {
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

extend<T, const N: usize> Array<T, N> as AsSlice<T> {
    pub const fn as_slice(self: &Array<T, N>) []T {
        return unsafe Slice::<T> { ptr: self.as_ptr(), len: N };
    }
}

extend<T, const N: usize> Array<T, N> as AsSliceMut<T> {
    pub const fn as_mut_slice(self: &mut Array<T, N>) []mut T {
        return unsafe SliceMut::<T> { ptr: &mut self.data[0], len: N };
    }
}
