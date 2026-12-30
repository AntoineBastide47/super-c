// Core slice types (`Slice`, `SliceMut`, `SliceIterMut`), indexing, and slice methods.
import std::spec::seq as *;

/// Borrowed read-only view (`[]T`) over `len` contiguous `T` elements at `ptr`.
///
/// Examples:
///
/// ```superc
/// let mut v: Vector<i32> = Vector::new();
/// v.push(3);
/// v.push(1);
/// v.push(2);
/// v.as_mut_slice().sort();
/// let s: Slice<i32> = v.as_slice();
/// assert(s.is_sorted());
/// assert(s.binary_search(&2) == Ok(1));
/// ```
pub struct Slice<'a, T> {
    /// Pointer to the first element (unused when `len == 0`).
    pub ptr: *const T,
    /// Number of elements in the slice.
    pub len: usize,
}

extend<T> Slice<T> as Len {
    pub const fn len(self: &Slice<T>) usize {
        return self.len;
    }
}

extend<T> Slice<T> {
    /// Returns `true` if the slice contains zero elements.
    pub const fn is_empty(self: &Slice<T>) bool {
        return self.len == 0;
    }

    /// Borrows the element at `i`.
    ///
    /// Panics: if `i >= self.len`.
    pub const fn get(self: &Slice<T>, i: usize) &T {
        if i >= self.len {
            panic("Slice::get: index out of bounds");
        }
        return &unsafe self.ptr[i];
    }

    /// Borrows the element at `i`.
    ///
    /// Panics: if `i >= self.len`.
    pub const fn at(self: &Slice<T>, i: usize) &T {
        if i >= self.len {
            panic("Slice::at: index out of bounds");
        }
        return &unsafe self.ptr[i];
    }

    /// Borrows the element at `i` without bounds checking.
    ///
    /// Safety: `i` must be `< self.len`.
    pub unsafe const fn get_unsafe(self: &Slice<T>, i: usize) &T {
        return &self.ptr[i];
    }

    /// Borrows the element at `i` as `Some(&T)`, or returns `None` if `i >= self.len`.
    pub const fn get_checked(self: &Slice<T>, i: usize) Option<&T> {
        if i >= self.len {
            return None;
        }
        return Some(&unsafe self.ptr[i]);
    }

    /// Borrows the first element.
    ///
    /// Panics: if the slice is empty.
    pub const fn first(self: &Slice<T>) &T {
        if self.len == 0 {
            panic("Slice::first on an empty slice");
        }
        return &unsafe self.ptr[0];
    }

    /// Borrows the last element.
    ///
    /// Panics: if the slice is empty.
    pub const fn last(self: &Slice<T>) &T {
        if self.len == 0 {
            panic("Slice::last on an empty slice");
        }
        return &unsafe self.ptr[self.len - 1];
    }

    /// Returns a read-only raw pointer to the first element.
    pub const fn as_ptr(self: &Slice<T>) *const T {
        return self.ptr;
    }
}

/// Borrowed exclusive mutable view (`[]mut T`) over `len` contiguous `T` elements at `ptr`.
pub struct SliceMut<'a, T> {
    /// Pointer to the first element (unused when `len == 0`).
    pub ptr: *mut T,
    /// Number of elements in the slice.
    pub len: usize,
}

extend<T> SliceMut<T> as Len {
    pub const fn len(self: &SliceMut<T>) usize {
        return self.len;
    }
}

extend<T> SliceMut<T> {
    /// Returns `true` if the mutable slice contains zero elements.
    pub const fn is_empty(self: &SliceMut<T>) bool {
        return self.len == 0;
    }

    /// Borrows the element at `i`.
    ///
    /// Panics: if `i >= self.len`.
    pub const fn get(self: &SliceMut<T>, i: usize) &T {
        if i >= self.len {
            panic("SliceMut::get: index out of bounds");
        }
        return &unsafe self.ptr[i];
    }

    /// Borrows the element at `i`.
    ///
    /// Panics: if `i >= self.len`.
    pub const fn at(self: &SliceMut<T>, i: usize) &T {
        if i >= self.len {
            panic("SliceMut::at: index out of bounds");
        }
        return &unsafe self.ptr[i];
    }

    /// Borrows the element at `i` without bounds checking.
    ///
    /// Safety: `i` must be `< self.len`.
    pub unsafe const fn get_unsafe(self: &SliceMut<T>, i: usize) &T {
        return &self.ptr[i];
    }

    /// Borrows the element at `i` as `Some(&T)`, or returns `None` if `i >= self.len`.
    pub const fn get_checked(self: &SliceMut<T>, i: usize) Option<&T> {
        if i >= self.len {
            return None;
        }
        return Some(&unsafe self.ptr[i]);
    }

    /// Replaces the element at `i` with `value`, freeing the overwritten element.
    ///
    /// Panics: if `i >= self.len`.
    pub const fn set(self: SliceMut<T>, i: usize, value: T) {
        if i >= self.len {
            panic("SliceMut::set: index out of bounds");
        }
        unsafe self.ptr[i].free();
        unsafe self.ptr[i] = value;
    }

    /// Borrows the first element.
    ///
    /// Panics: if the slice is empty.
    pub const fn first(self: &SliceMut<T>) &T {
        if self.len == 0 {
            panic("SliceMut::first on an empty slice");
        }
        return &unsafe self.ptr[0];
    }

    /// Borrows the last element.
    ///
    /// Panics: if the slice is empty.
    pub const fn last(self: &SliceMut<T>) &T {
        if self.len == 0 {
            panic("SliceMut::last on an empty slice");
        }
        return &unsafe self.ptr[self.len - 1];
    }

    /// Returns a read-only raw pointer to the first element.
    pub const fn as_ptr(self: &SliceMut<T>) *const T {
        return self.ptr;
    }

    /// Returns a writable raw pointer to the first element.
    pub const fn as_mut_ptr(self: &SliceMut<T>) *mut T {
        return self.ptr;
    }
}

extend<T> Slice<T> as Index<T, []T> {
    pub const fn index<'a>(self: &Slice<'a, T>, i: usize) &'a T {
        if i >= self.len {
            panic_parts(type_info::<Self>().qualified_name, "[i]: index out of bounds");
        }
        return &unsafe self.ptr[i];
    }
    @always_inline
    pub const fn index_range<'a>(self: &Slice<'a, T>, r: Range<usize>) []'a T {
        let hi = if r.inclusive {
            if r.end >= self.len {
                panic_parts(type_info::<Self>().qualified_name, "[a..b]: range out of bounds");
            }
            r.end + 1
        } else {
            r.end
        };
        if hi > self.len {
            panic_parts(type_info::<Self>().qualified_name, "[a..b]: range out of bounds");
        }
        if r.start > hi {
            panic_parts(type_info::<Self>().qualified_name, "[a..b]: range out of bounds");
        }
        return unsafe Slice::<T> { ptr: self.ptr + r.start, len: hi - r.start };
    }
}

extend<T> SliceMut<T> as Index<T, []T> {
    pub const fn index(self: &SliceMut<T>, i: usize) &T {
        if i >= self.len {
            panic_parts(type_info::<Self>().qualified_name, "[i]: index out of bounds");
        }
        return &unsafe self.ptr[i];
    }
    @always_inline
    pub const fn index_range(self: &SliceMut<T>, r: Range<usize>) []T {
        let hi = if r.inclusive {
            if r.end >= self.len {
                panic_parts(type_info::<Self>().qualified_name, "[a..b]: range out of bounds");
            }
            r.end + 1
        } else {
            r.end
        };
        if hi > self.len {
            panic_parts(type_info::<Self>().qualified_name, "[a..b]: range out of bounds");
        }
        if r.start > hi {
            panic_parts(type_info::<Self>().qualified_name, "[a..b]: range out of bounds");
        }
        return unsafe Slice::<T> { ptr: self.ptr + r.start, len: hi - r.start };
    }
}

extend<T> SliceMut<T> as IndexMut<T, []mut T> {
    pub const fn index_mut(self: &mut SliceMut<T>, i: usize) &mut T {
        if i >= self.len {
            panic_parts(type_info::<Self>().qualified_name, "[i]: index out of bounds");
        }
        return &mut unsafe self.ptr[i];
    }
    @always_inline
    pub const fn index_range_mut(self: &mut SliceMut<T>, r: Range<usize>) []mut T {
        let hi = if r.inclusive {
            if r.end >= self.len {
                panic_parts(type_info::<Self>().qualified_name, "[a..b]: range out of bounds");
            }
            r.end + 1
        } else {
            r.end
        };
        if hi > self.len {
            panic_parts(type_info::<Self>().qualified_name, "[a..b]: range out of bounds");
        }
        if r.start > hi {
            panic_parts(type_info::<Self>().qualified_name, "[a..b]: range out of bounds");
        }
        return unsafe SliceMut::<T> { ptr: self.ptr + r.start, len: hi - r.start };
    }
}

extern "C" {
    pub(package) fn memcpy(dst: *mut void, src: *const void, n: usize) *mut void;
    pub(package) fn memmove(dst: *mut void, src: *const void, n: usize) *mut void;
    fn memcmp(a: *const void, b: *const void, n: usize) i32;
}

pub(package) fn heap_restore_top<T: Ord>(v: []mut T)
    ensures v.view().len() == old(v.view()).len()
    ensures seq_perm(v.view(), old(v.view()))
    ensures heap_from::<T, OrdLess<T>>(old(v.view()), 1, old(v.view()).len()) ==> seq_heap(v.view())
    panics if true
{
    seq_perm_refl(v.view());
    if v.len > 1 {
        heap_sift_down(v, v.len, 0, OrdLess::<T> {});
        assert heap_from::<T, OrdLess<T>>(old(v.view()), 1, old(v.view()).len()) ==> seq_heap(v.view()) by {
            if heap_from::<T, OrdLess<T>>(old(v.view()), 1, old(v.view()).len()) {
                heap_from_to_less::<T, OrdLess<T>>(v.view(), v.len as int);
                seq_heap_ord::<T>(v.view(), v.len as int);
                assert v.view().take(v.len as int) == v.view() by {};
            }
        };
    }
}

extend<T> Slice<T> {
    /// Returns a double-ended borrowing iterator over `&T` elements with an exact size hint.
    pub const fn iter(self: &Slice<T>) VecIter<T>
        ensures |r| r.idx == 0 && r.stop == self.len && r.data == self.ptr
    {
        return VecIter::<T> { data: self.ptr, idx: 0, stop: self.len };
    }

    /// Splits the slice into `(self[0..mid], self[mid..len])`.
    ///
    /// Panics: if `mid > self.len`.
    pub const fn split_at(self: &Slice<T>, mid: usize) ([]T, []T) {
        if mid > self.len {
            panic("Slice::split_at: index out of bounds");
        }
        return (
            unsafe Slice::<T> { ptr: self.ptr, len: mid },
            unsafe Slice::<T> { ptr: self.ptr + mid, len: self.len - mid }
        );
    }

    /// Binary-searches a slice ordered by `cmp(elem)` (`< 0` means `elem` precedes the target).
    ///
    /// Returns `Ok(i)` for a matching index or `Err(pos)` for the sorted insertion index. Complexity: O(log n).
    pub fn binary_search_by<F: fn(&T) i32>(self: &Slice<T>, cmp: F) Result<usize, usize> {
        return seq_bisect(self.ptr, self.len, FnProbe::<F> { f: cmp });
    }

    /// Binary-searches for `key` using key extractor `f` on a slice sorted by `f`. Complexity: O(log n).
    pub fn binary_search_by_key<K: Ord, F: fn(&T) K>(self: &Slice<T>, key: &K, f: F) Result<usize, usize> {
        return seq_bisect(self.ptr, self.len, KeyProbe::<K, F> { key: key, f: f });
    }

    /// Returns the index of the first element for which `pred` returns `false` in a partitioned slice.
    ///
    /// Complexity: O(log n).
    pub fn partition_point<P: fn(&T) bool>(self: &Slice<T>, pred: P) usize
        ensures |r| r <= self.len()
        panics if true
    {
        let mut base: usize = 0;
        let mut size = self.len;
        while size > 0
            invariant base as int + size as int <= self.len as int
            decreases size
        {
            let half = size / 2;
            if pred(&unsafe self.ptr[base + half]) {
                base = base + half + 1;
                size = size - half - 1;
            } else {
                size = half;
            }
        }
        return base;
    }

    /// Returns `true` if every adjacent pair satisfies `cmp(a, b) <= 0`.
    pub fn is_sorted_by<F: fn(&T, &T) i32>(self: &Slice<T>, cmp: F) bool {
        let mut i: usize = 1;
        while i < self.len {
            if cmp(&self[i - 1], &self[i]) > 0 {
                return false;
            }
            i += 1;
        }
        return true;
    }

    /// Returns `true` if `key` is non-decreasing across adjacent elements.
    pub fn is_sorted_by_key<K: Ord, F: fn(&T) K>(self: &Slice<T>, key: F) bool {
        let mut i: usize = 1;
        while i < self.len {
            if key(&self[i]) < key(&self[i - 1]) {
                return false;
            }
            i += 1;
        }
        return true;
    }

    /// Returns `true` if every element satisfying `pred` precedes every element that does not.
    pub fn is_partitioned<P: fn(&T) bool>(self: &Slice<T>, pred: P) bool {
        let mut i: usize = 0;
        while i < self.len && pred(&self[i]) {
            i += 1;
        }
        while i < self.len {
            if pred(&self[i]) {
                return false;
            }
            i += 1;
        }
        return true;
    }

    /// Returns `true` if the slice forms a max-heap under comparator `cmp`.
    pub fn is_heap_by<F: fn(&T, &T) i32>(self: &Slice<T>, cmp: F) bool {
        let mut i: usize = 1;
        while i < self.len {
            if cmp(&self[(i - 1) / 2], &self[i]) < 0 {
                return false;
            }
            i += 1;
        }
        return true;
    }
}

lemma ord_le_not_gt<T: Ord>(a: &T, b: &T)
    requires T::less(a, b) || T::equiv(a, b)
    ensures !T::less(b, a)
{
    if T::less(b, a) {
        if T::equiv(a, b) {
            T::equiv_sym(a, b);
            T::less_equiv(b, a, b);
            T::less_irrefl(b);
        } else {
            T::less_trans(b, a, b);
            T::less_irrefl(b);
        }
    }
}

lemma sorted_lt_prefix<T: Ord>(s: Seq<T>, hi: int, x: &T)
    requires seq_sorted(s) && 0 <= hi && hi < s.len() && T::less(&s[hi], x)
    ensures forall j in 0..hi + 1 { T::less(&s[j], x) }
{
    let mut k: int = 0;
    while k < hi
        invariant 0 <= k && k <= hi
        invariant forall q in 0..k { T::less(&s[q], x) }
        decreases hi - k
    {
        seq_sorted_pair(s, k, hi);
        T::less_total(&s[k], &s[hi]);
        if T::less(&s[k], &s[hi]) {
            T::less_trans(&s[k], &s[hi], x);
        } else if T::equiv(&s[k], &s[hi]) {
            T::less_equiv(&s[k], &s[hi], x);
        }
        k += 1;
    }
}

lemma sorted_gt_suffix<T: Ord>(s: Seq<T>, lo: int, x: &T)
    requires seq_sorted(s) && 0 <= lo && lo < s.len() && T::less(x, &s[lo])
    ensures forall j in lo..s.len() as int { T::less(x, &s[j]) }
{
    let mut k = lo;
    while k < s.len() as int
        invariant lo <= k && k <= s.len() as int
        invariant forall q in lo..k { T::less(x, &s[q]) }
        decreases s.len() as int - k
    {
        seq_sorted_pair(s, lo, k);
        T::less_total(&s[lo], &s[k]);
        if T::less(&s[lo], &s[k]) {
            T::less_trans(x, &s[lo], &s[k]);
        } else if T::equiv(&s[lo], &s[k]) {
            T::less_equiv(&s[lo], &s[k], x);
        }
        k += 1;
    }
}

extend<T: Ord> Slice<T> {
    /// Binary-searches an ascending slice for `x`, returning `Ok(i)` or `Err(insert_pos)`.
    ///
    /// Complexity: O(log n).
    pub const fn binary_search(self: &Slice<T>, x: &T) Result<usize, usize>
        ensures |r| switch r {
            Ok(i) => i < self.len() && T::equiv(&self.view()[i as int], x),
            Err(i) => i <= self.len() && (seq_sorted(self.view()) ==> forall j in 0..i as int {
                T::less(&self.view()[j], x)
            } && forall j in i as int..self.len() as int { T::less(x, &self.view()[j]) }),
        }
        panics if false
    {
        if self.len == 0 {
            return Err(0);
        }
        let mut base: usize = 0;
        let mut size = self.len;
        while size > 1
            invariant size >= 1 && base as int + size as int <= self.len as int
            invariant seq_sorted(self.view()) ==> base == 0 || !T::less(x, &self.view()[base as int])
            invariant seq_sorted(self.view()) ==> base as int + size as int == self.len as int || T::less(
                x,
                &self.view()[(base + size) as int],
            )
            decreases size
        {
            let half = size / 2;
            let mid = base + half;
            let cm = (unsafe self.ptr[mid]).cmp(x);
            if cm <= 0 {
                ord_le_not_gt(&self.view()[mid as int], x);
                base = mid;
            } else {
                T::less_total(&self.view()[mid as int], x);

                assert seq_sorted(self.view()) && base as int + (size - half) as int < self.len as int ==> T::less(
                    x,
                    &self.view()[(base + (size - half)) as int],
                ) by {
                    if seq_sorted(self.view()) && base + (size - half) < self.len {
                        let hi = (base + (size - half)) as int;
                        seq_sorted_pair(self.view(), mid as int, hi);
                        T::less_total(&self.view()[mid as int], &self.view()[hi]);
                        if T::less(&self.view()[mid as int], &self.view()[hi]) {
                            T::less_trans(x, &self.view()[mid as int], &self.view()[hi]);
                        } else if T::equiv(&self.view()[mid as int], &self.view()[hi]) {
                            T::less_equiv(&self.view()[mid as int], &self.view()[hi], x);
                        }
                    }
                };
            }
            size -= half;
        }
        let c = (unsafe self.ptr[base]).cmp(x);
        if c == 0 {
            return Ok(base);
        }
        if c < 0 {
            assert seq_sorted(self.view()) ==> forall j in 0..base as int + 1 { T::less(&self.view()[j], x) } && forall j in base as int + 1..self.len as int {
                T::less(x, &self.view()[j])
            } by {
                if seq_sorted(self.view()) {
                    sorted_lt_prefix(self.view(), base as int, x);
                    if base + 1 < self.len {
                        sorted_gt_suffix(self.view(), base as int + 1, x);
                    }
                }
            };
            return Err(base + 1);
        }
        T::less_total(&self.view()[base as int], x);
        assert seq_sorted(self.view()) ==> base == 0 && forall j in 0..self.len as int { T::less(x, &self.view()[j]) } by {
            if seq_sorted(self.view()) {
                sorted_gt_suffix(self.view(), 0, x);
            }
        };
        return Err(base);
    }

    /// Returns `true` if elements are non-decreasing under `Ord`.
    pub const fn is_sorted(self: &Slice<T>) bool
        ensures |r| r == seq_sorted(self.view())
        panics if false
    {
        let (handled, res) = simd_is_sorted_dispatch(*self);
        if handled {
            return res;
        }
        let mut i: usize = 1;
        while i < self.len
            invariant 1 <= i && (self.len == 0 || i <= self.len)
            invariant forall k in 0..i as int - 1 { !T::less(&self.view()[k + 1], &self.view()[k]) }
            decreases self.len as int - i as int
        {
            if self[i].cmp(&self[i - 1]) < 0 {
                return false;
            }
            i += 1;
        }
        return true;
    }

    /// Returns `true` if the slice forms a max-heap under `Ord`.
    pub const fn is_heap(self: &Slice<T>) bool
        ensures |r| r == seq_heap(self.view())
        panics if false
    {
        let mut i: usize = 1;
        while i < self.len
            invariant 1 <= i && (self.len == 0 || i <= self.len)
            invariant forall k in 1..i as int { !T::less(&self.view()[(k - 1) / 2], &self.view()[k]) }
            decreases self.len as int - i as int
        {
            if self[(i - 1) / 2].cmp(&self[i]) < 0 {
                return false;
            }
            i += 1;
        }
        return true;
    }
}

extend<T: Eq> Slice<T> {
    /// Returns `true` if any element equals `x`. Complexity: O(n).
    pub const fn contains(self: &Slice<T>, x: &T) bool
        ensures |r| r == exists i in 0..self.len() as int { T::equiv(&self.view()[i], x) }
        panics if false
    {
        for i in 0..self.len
            invariant forall k in 0..i as int { !T::equiv(&self.view()[k], x) }
        {
            if self[i] == *x {
                return true;
            }
        }
        return false;
    }

    /// Returns `true` if the slice begins with `prefix`.
    pub const fn starts_with(self: &Slice<T>, prefix: []T) bool
        ensures |r| r == (prefix.len() <= self.len() && seq_equiv(self.view().take(prefix.len() as int), prefix.view()))
        panics if false
    {
        if prefix.len > self.len {
            return false;
        }
        for i in 0..prefix.len
            invariant forall k in 0..i as int { T::equiv(&self.view()[k], &prefix.view()[k]) }
        {
            if self[i] != prefix[i] {
                return false;
            }
        }
        return true;
    }

    /// Returns `true` if the slice ends with `suffix`.
    pub const fn ends_with(self: &Slice<T>, suffix: []T) bool
        ensures |r| r == (suffix.len() <= self.len() && seq_equiv(
            self.view().skip((self.len() - suffix.len()) as int),
            suffix.view(),
        ))
        panics if false
    {
        let sl = self.len;
        let fl = suffix.len;
        if fl > sl {
            return false;
        }
        let off = sl - fl;
        for i in 0..fl
            invariant forall k in 0..i as int { T::equiv(&self.view()[off as int + k], &suffix.view()[k]) }
        {
            if self[off + i] != suffix[i] {
                return false;
            }
        }
        return true;
    }
}

extend<T: Eq> Slice<T> as Eq {
    pub(package) spec fn equiv(self: &Slice<T>, other: &Slice<T>) bool {
        return seq_equiv(self.view(), other.view());
    }

    pub fn eq(self: &Slice<T>, other: &Slice<T>) bool {
        if self.len != other.len {
            return false;
        }
        let k = type_info::<T>().kind;
        if k == TypeTag::Int || k == TypeTag::Uint || k == TypeTag::Bool {
            return self.len == 0 || unsafe memcmp(self.ptr, other.ptr, self.len * sizeof(T)) == 0;
        }
        for i in 0..self.len
            invariant forall k in 0..i as int { T::equiv(&self.view()[k], &other.view()[k]) }
        {
            if self[i] != other[i] {
                return false;
            }
        }
        return true;
    }

    pub(package) lemma equiv_refl(a: &Slice<T>) {
        seq_equiv_refl(a.view());
    }

    pub(package) lemma equiv_sym(a: &Slice<T>, b: &Slice<T>) {
        seq_equiv_sym(a.view(), b.view());
    }

    lemma equiv_trans(a: &Slice<T>, b: &Slice<T>, c: &Slice<T>) {
        seq_equiv_trans(a.view(), b.view(), c.view());
    }
}

extend<T: Ord> Slice<T> as Ord {
    pub(package) spec fn less(self: &Slice<T>, other: &Slice<T>) bool {
        return seq_less(self.view(), other.view());
    }

    pub fn cmp(self: &Slice<T>, other: &Slice<T>) i32 {
        let al = self.len;
        let bl = other.len;
        let n = if al < bl {
            al
        } else {
            bl
        };
        for i in 0..n
            invariant forall k in 0..i as int { T::equiv(&self.view()[k], &other.view()[k]) }
        {
            let c = self[i].cmp(&other[i]);
            if c != 0 {
                seq_diff_is(self.view(), other.view(), i as int);
                seq_diff_sym(self.view(), other.view());
                return c;
            }
        }
        seq_diff_is(self.view(), other.view(), n as int);
        seq_diff_sym(self.view(), other.view());
        return self.len.cmp(&other.len);
    }

    pub(package) lemma less_irrefl(a: &Slice<T>) {
        seq_less_irrefl(a.view());
    }

    pub(package) lemma less_trans(a: &Slice<T>, b: &Slice<T>, c: &Slice<T>) {
        seq_less_trans(a.view(), b.view(), c.view());
    }

    pub(package) lemma less_total(a: &Slice<T>, b: &Slice<T>) {
        seq_less_total(a.view(), b.view());
    }

    pub(package) lemma less_equiv(a: &Slice<T>, b: &Slice<T>, c: &Slice<T>) {
        seq_less_equiv(a.view(), b.view(), c.view());
    }
}

extend<T: Hash> Slice<T> as Hash {
    spec fn hash_chunks(self: &Slice<T>) Seq<Seq<u8>> {
        return chunks_of(Seq::<Seq<u8>>::empty().push(le_u64(self.len() as u64)), self.view(), self.len() as int);
    }

    lemma hash_equiv(a: &Slice<T>, b: &Slice<T>) {
        chunks_of_equiv(Seq::<Seq<u8>>::empty().push(le_u64(a.len() as u64)), a.view(), b.view(), a.len() as int);
    }

    pub fn hash_into<H: Hasher>(self: &Slice<T>, h: &mut H) {
        ghost let h0 = &old(*h);
        after_one(h0, le_u64(self.len as u64));
        h.write_u64(self.len as u64);
        for i in 0..self.len
            invariant *h == after_all(
                h0,
                chunks_of(Seq::<Seq<u8>>::empty().push(le_u64(self.len as u64)), self.view(), i as int),
            )
        {
            after_all_concat(
                h0,
                &*h,
                chunks_of(Seq::<Seq<u8>>::empty().push(le_u64(self.len as u64)), self.view(), i as int),
                self.view()[i as int].hash_chunks(),
            );
            self[i].hash_into(h);
        }
    }
}

extend<T: Format> Slice<T> as Format {
    pub fn fmt(self: &Slice<T>) String {
        let mut s = String::from_str("[");
        for i in 0..self.len {
            if i > 0 {
                s.push_str(", ");
            }
            let es = self[i].fmt();
            s.push_string(&es);
        }
        s.push_str("]");
        return s;
    }
}

/// Double-ended borrowing iterator yielding `&mut T` over a [`SliceMut`].
pub struct SliceIterMut<'a, T>
    invariant self.idx <= self.stop
{
    data: *mut T,
    idx: usize,
    stop: usize,
}

extend<'a, T> SliceIterMut<'a, T> as Iterator<&'a mut T> {
    pub const fn next(self: &mut SliceIterMut<'a, T>) Option<&'a mut T>
        ensures |r| old(self.idx) >= old(self.stop) ==> r.is_none() && self.idx == old(self.idx) && self.stop == old(self.stop)
        ensures |r| old(self.idx) < old(self.stop) ==> r.is_some() && self.idx == old(self.idx) + 1 && self.stop == old(self.stop)
    {
        if self.idx >= self.stop {
            return None;
        }
        let r = unsafe &mut *(self.data + self.idx);
        self.idx += 1;
        return Some(r);
    }

    pub const fn size_hint(self: &SliceIterMut<'a, T>) (usize, Option<usize>)
        ensures |r| r.0 == self.stop - self.idx && r.1 == Option::<usize>::Some(r.0)
    {
        let n = self.stop - self.idx;
        return (n, Option::<usize>::Some(n));
    }

    pub const fn advance_by(self: &mut SliceIterMut<'a, T>, n: usize) bool
        ensures |r| r == n <= old(self.stop) - old(self.idx)
        ensures |r| r ==> self.idx == old(self.idx) + n && self.stop == old(self.stop)
        ensures |r| !r ==> self.idx == old(self.stop) && self.stop == old(self.stop)
    {
        let rem = self.stop - self.idx;
        if n <= rem {
            self.idx += n;
            return true;
        }
        self.idx = self.stop;
        return false;
    }
}

extend<'a, T> SliceIterMut<'a, T> as DoubleEndedIterator<&'a mut T> {
    pub const fn next_back(self: &mut SliceIterMut<'a, T>) Option<&'a mut T>
        ensures |r| old(self.idx) >= old(self.stop) ==> r.is_none() && self.idx == old(self.idx) && self.stop == old(self.stop)
        ensures |r| old(self.idx) < old(self.stop) ==> r.is_some() && self.idx == old(self.idx) && self.stop == old(self.stop) - 1
    {
        if self.idx >= self.stop {
            return None;
        }
        self.stop -= 1;
        return Some(unsafe &mut *(self.data + self.stop));
    }
}

extend<T> SliceMut<T> {
    /// Reborrows this mutable slice as a read-only [`Slice`].
    pub const fn as_slice(self: &SliceMut<T>) []T {
        return unsafe Slice::<T> { ptr: self.ptr, len: self.len };
    }

    /// Returns a double-ended borrowing iterator yielding `&mut T` elements.
    pub const fn iter_mut(self: SliceMut<T>) SliceIterMut<T>
        ensures |r| r.idx == 0 && r.stop == self.len && r.data == self.ptr
    {
        return SliceIterMut::<T> { data: self.ptr, idx: 0, stop: self.len };
    }

    /// Splits the slice into two disjoint mutable views `(self[0..mid], self[mid..len])`.
    ///
    /// Panics: if `mid > self.len`.
    pub const fn split_at_mut(self: SliceMut<T>, mid: usize) ([]mut T, []mut T) {
        if mid > self.len {
            panic("SliceMut::split_at_mut: index out of bounds");
        }
        return (
            unsafe SliceMut::<T> { ptr: self.ptr, len: mid },
            unsafe SliceMut::<T> { ptr: self.ptr + mid, len: self.len - mid }
        );
    }

    /// Exchanges the elements at indices `i` and `j`.
    ///
    /// Panics: if `i >= self.len` or `j >= self.len`.
    pub const fn swap(self: SliceMut<T>, i: usize, j: usize)
        panics if i >= self.len() || j >= self.len()
        ensures self.view() == old(self.view()).update(i as int, old(self.view())[j as int]).update(
            j as int,
            old(self.view())[i as int],
        )
        ensures seq_perm(self.view(), old(self.view()))
    {
        if i >= self.len || j >= self.len {
            panic("SliceMut::swap: index out of bounds");
        }
        slice_swap(self, i, j);
    }

    /// Reverses the element order in place.
    pub const fn reverse(self: SliceMut<T>)
        ensures self.view().len() == old(self.view()).len()
        ensures forall k in 0..self.len() as int { self.view()[k] == old(self.view())[self.len() as int - 1 - k] }
        ensures seq_perm(self.view(), old(self.view()))
        panics if false
    {
        seq_reverse_slice(self, 0, self.len);
    }

    /// Rotates elements left so element `mid` moves to index `0`. Complexity: O(n).
    ///
    /// Panics: if `mid > self.len`.
    pub const fn rotate_left(self: SliceMut<T>, mid: usize)
        panics if mid > self.len()
        ensures self.view() == old(self.view()).skip(mid as int).concat(old(self.view()).take(mid as int))
        ensures seq_perm(self.view(), old(self.view()))
    {
        if mid > self.len {
            panic("SliceMut::rotate_left: mid out of bounds");
        }
        seq_rotate_left(self, mid);
    }

    /// Rotates elements right so the last `k` elements move to the front. Complexity: O(n).
    ///
    /// Panics: if `k > self.len`.
    pub const fn rotate_right(self: SliceMut<T>, k: usize)
        panics if k > self.len()
        ensures self.view() == old(self.view()).skip(self.len() as int - k as int).concat(
            old(self.view()).take(self.len() as int - k as int),
        )
        ensures seq_perm(self.view(), old(self.view()))
    {
        if k > self.len {
            panic("SliceMut::rotate_right: k out of bounds");
        }
        seq_rotate_left(self, self.len - k);
    }

    /// Exchanges every element with the corresponding element of `other`.
    ///
    /// Panics: if `self.len != other.len`.
    pub const fn swap_with_slice(self: SliceMut<T>, other: []mut T)
        panics if self.len() != other.len()
        ensures self.view() == old(other.view()) && other.view() == old(self.view())
    {
        if self.len != other.len {
            panic("SliceMut::swap_with_slice: length mismatch");
        }
        ghost let s0 = self.view();
        ghost let o0 = other.view();
        for i in 0..self.len
            invariant self.view().len() == s0.len() && other.view().len() == o0.len()
            invariant forall k in 0..i as int { self.view()[k] == o0[k] && other.view()[k] == s0[k] }
            invariant forall k in i as int..self.len as int { self.view()[k] == s0[k] && other.view()[k] == o0[k] }
        {
            unsafe {
                let t = self.ptr[i];
                self.ptr[i] = other.ptr[i];
                other.ptr[i] = t;
            }
        }
    }

    /// Sorts in place with comparator `cmp` using unstable pattern-defeating quicksort (O(n log n) worst case, zero allocation).
    pub const fn sort_by<F: fn(&T, &T) i32>(self: SliceMut<T>, cmp: F)
        ensures self.view().len() == old(self.view()).len()
        ensures cell_free::<T>() ==> seq_perm(self.view(), old(self.view()))
        panics if true
    {
        sort_unstable(self, 0, self.len, CmpLess::<T, F> { f: cmp });
    }

    /// Sorts in place by key extractor `key` (unstable; evaluates `key` twice per comparison).
    pub const fn sort_by_key<K: Ord, F: fn(&T) K>(self: SliceMut<T>, key: F)
        ensures self.view().len() == old(self.view()).len()
        ensures cell_free::<T>() ==> seq_perm(self.view(), old(self.view()))
        panics if true
    {
        sort_unstable(self, 0, self.len, KeyLess::<T, K, F> { f: key });
    }

    /// Stable-sorts in place with `cmp` using a temporary heap scratch buffer of `self.len` elements.
    pub fn sort_stable_by<F: fn(&T, &T) i32>(self: SliceMut<T>, cmp: F)
        ensures self.view().len() == old(self.view()).len()
        ensures cell_free::<T>() ==> seq_perm(self.view(), old(self.view()))
        panics if true
    {
        sort_stable_impl(self, Global {}, CmpLess::<T, F> { f: cmp });
    }

    /// Stable-sorts in place with `cmp` using temporary scratch storage from `alloc`.
    pub fn sort_stable_by_in<A: Allocator, F: fn(&T, &T) i32>(self: SliceMut<T>, alloc: A, cmp: F)
        ensures self.view().len() == old(self.view()).len()
        ensures cell_free::<T>() ==> seq_perm(self.view(), old(self.view()))
        panics if true
    {
        sort_stable_impl(self, alloc, CmpLess::<T, F> { f: cmp });
    }

    /// Stable-sorts in place by key extractor `key` using heap scratch storage.
    pub fn sort_stable_by_key<K: Ord, F: fn(&T) K>(self: SliceMut<T>, key: F)
        ensures self.view().len() == old(self.view()).len()
        ensures cell_free::<T>() ==> seq_perm(self.view(), old(self.view()))
        panics if true
    {
        sort_stable_impl(self, Global {}, KeyLess::<T, K, F> { f: key });
    }

    /// Stable-sorts in place with `cmp` using no heap allocation (4 KiB stack buffer, O(n log n) comparisons, O(n log^2 n) worst-case moves).
    pub fn sort_stable_in_place_by<F: fn(&T, &T) i32>(self: SliceMut<T>, cmp: F)
        ensures self.view().len() == old(self.view()).len()
        ensures cell_free::<T>() ==> seq_perm(self.view(), old(self.view()))
        panics if true
    {
        sort_stable_in_place_impl(self, CmpLess::<T, F> { f: cmp });
    }

    /// Stable-sorts in place by key extractor `key` with no heap allocation.
    pub fn sort_stable_in_place_by_key<K: Ord, F: fn(&T) K>(self: SliceMut<T>, key: F)
        ensures self.view().len() == old(self.view()).len()
        ensures cell_free::<T>() ==> seq_perm(self.view(), old(self.view()))
        panics if true
    {
        sort_stable_in_place_impl(self, KeyLess::<T, K, F> { f: key });
    }

    /// Stable-sorts in place by key extractor `key` using scratch storage from `alloc`.
    pub fn sort_stable_by_key_in<A: Allocator, K: Ord, F: fn(&T) K>(self: SliceMut<T>, alloc: A, key: F)
        ensures self.view().len() == old(self.view()).len()
        ensures cell_free::<T>() ==> seq_perm(self.view(), old(self.view()))
        panics if true
    {
        sort_stable_impl(self, alloc, KeyLess::<T, K, F> { f: key });
    }

    /// Reorders the slice so index `k` holds its sorted-order element under `cmp`, with smaller elements before and larger after.
    ///
    /// Panics: if `k >= self.len`.
    pub const fn select_nth_unstable_by<F: fn(&T, &T) i32>(self: SliceMut<T>, k: usize, cmp: F)
        ensures self.view().len() == old(self.view()).len()
        ensures cell_free::<T>() ==> seq_perm(self.view(), old(self.view()))
        panics if true
    {
        if k >= self.len {
            panic("SliceMut::select_nth_unstable: index out of bounds");
        }
        sort_select(self, k, CmpLess::<T, F> { f: cmp });
    }

    /// Reorders the slice so index `k` holds its sorted-order element by `key`.
    ///
    /// Panics: if `k >= self.len`.
    pub const fn select_nth_unstable_by_key<K: Ord, F: fn(&T) K>(self: SliceMut<T>, k: usize, key: F)
        ensures self.view().len() == old(self.view()).len()
        ensures cell_free::<T>() ==> seq_perm(self.view(), old(self.view()))
        panics if true
    {
        if k >= self.len {
            panic("SliceMut::select_nth_unstable: index out of bounds");
        }
        sort_select(self, k, KeyLess::<T, K, F> { f: key });
    }

    /// Moves all elements satisfying `pred` before those that do not (unstable) and returns the count of matching elements. Complexity: O(n).
    pub fn partition<P: fn(&T) bool>(self: SliceMut<T>, pred: P) usize
        ensures |r| r <= self.len() && self.view().len() == old(self.view()).len()
        ensures cell_free::<T>() ==> seq_perm(self.view(), old(self.view()))
        panics if true
    {
        return part_hoare_slice(self, 0, self.len, FnPred::<P> { f: pred });
    }

    /// Moves the first element of each consecutive `same` run to the front in order, placing duplicates after, and returns the deduplicated prefix length.
    pub fn partition_dedup_by<F: fn(&T, &T) bool>(self: SliceMut<T>, same: F) usize
        ensures |r| r <= self.len() && self.view().len() == old(self.view()).len()
        ensures cell_free::<T>() ==> seq_perm(self.view(), old(self.view()))
        panics if true
    {
        return seq_dedup(self, FnSame::<F> { f: same });
    }

    /// Deduplicates consecutive elements sharing equal keys from `key`, returning the unique prefix length.
    pub fn partition_dedup_by_key<K: Eq, F: fn(&T) K>(self: SliceMut<T>, key: F) usize
        ensures |r| r <= self.len() && self.view().len() == old(self.view()).len()
        ensures cell_free::<T>() ==> seq_perm(self.view(), old(self.view()))
        panics if true
    {
        return seq_dedup(self, KeySame::<K, F> { f: key });
    }

    /// Reorders the slice into a max-heap under comparator `cmp`. Complexity: O(n).
    pub fn heapify_by<F: fn(&T, &T) i32>(self: SliceMut<T>, cmp: F)
        ensures self.view().len() == old(self.view()).len()
        ensures cell_free::<T>() ==> seq_perm(self.view(), old(self.view()))
        panics if true
    {
        heap_make(self, self.len, CmpLess::<T, F> { f: cmp });
    }

    /// Restores the max-heap invariant under `cmp` after appending an element to `self[0..len - 1]`. Complexity: O(log n).
    pub fn push_heap_by<F: fn(&T, &T) i32>(self: SliceMut<T>, cmp: F)
        ensures self.view().len() == old(self.view()).len()
        ensures cell_free::<T>() ==> seq_perm(self.view(), old(self.view()))
        panics if true
    {
        seq_perm_refl(self.view());
        if self.len > 1 {
            heap_sift_up(self, self.len - 1, CmpLess::<T, F> { f: cmp });
        }
    }

    /// Moves the maximum element under `cmp` to `self[len - 1]` while keeping `self[0..len - 1]` a max-heap. Complexity: O(log n).
    pub fn pop_heap_by<F: fn(&T, &T) i32>(self: SliceMut<T>, cmp: F)
        ensures self.view().len() == old(self.view()).len()
        ensures cell_free::<T>() ==> seq_perm(self.view(), old(self.view()))
        panics if true
    {
        heap_pop(self, self.len, CmpLess::<T, F> { f: cmp });
    }

    /// Sorts a max-heap under `cmp` into ascending order in place. Complexity: O(n log n).
    pub fn sort_heap_by<F: fn(&T, &T) i32>(self: SliceMut<T>, cmp: F)
        ensures self.view().len() == old(self.view()).len()
        ensures cell_free::<T>() ==> seq_perm(self.view(), old(self.view()))
        panics if true
    {
        heap_sort(self, self.len, CmpLess::<T, F> { f: cmp });
    }
}

extend<T: Ord> SliceMut<T> {
    /// Sorts in ascending order using unstable pattern-defeating quicksort (O(n log n) worst case, zero allocation).
    pub const fn sort(self: SliceMut<T>)
        ensures self.view().len() == old(self.view()).len()
        ensures seq_perm(self.view(), old(self.view()))
        ensures seq_sorted(self.view())
        panics if true
    {
        if simd_sort_dispatch(self) {
            return;
        }
        sort_unstable(self, 0, self.len, OrdLess::<T> {});
        assert seq_sorted(self.view()) by {
            seq_sorted_range_to_ord::<T>(self.view());
        };
    }

    /// Stable-sorts in ascending order using temporary heap scratch storage.
    pub fn sort_stable(self: SliceMut<T>)
        ensures self.view().len() == old(self.view()).len()
        ensures seq_perm(self.view(), old(self.view()))
        ensures seq_sorted(self.view())
        ensures seq_stable(self.view(), old(self.view()))
        panics if true
    {
        self.sort_stable_in(Global {});
    }

    /// Stable-sorts in ascending order in place with no heap allocation.
    pub fn sort_stable_in_place(self: SliceMut<T>)
        ensures self.view().len() == old(self.view()).len()
        ensures seq_perm(self.view(), old(self.view()))
        ensures seq_sorted(self.view())
        ensures seq_stable(self.view(), old(self.view()))
        panics if true
    {
        let tag = type_info::<T>().kind;
        let sz = sizeof(T);
        if (tag == TypeTag::Int || tag == TypeTag::Uint || tag == TypeTag::Float && (sz == 4 || sz == 8)) && sz > 0 && sz <= 8 {
            ghost let s0 = self.view();
            if simd_sort_dispatch(self) {
                radix_perm_to_stable(self.view(), s0, tag != TypeTag::Uint);
                return;
            }
        }
        sort_stable_in_place_impl(self, OrdLess::<T> {});
        assert seq_sorted(self.view()) && seq_stable(self.view(), old(self.view())) by {
            seq_sorted_range_to_ord::<T>(self.view());
            seq_stable_less_to_ord::<T>(self.view(), old(self.view()));
        };
    }

    /// Stable-sorts in ascending order using temporary scratch storage from `alloc`.
    pub fn sort_stable_in<A: Allocator>(self: SliceMut<T>, alloc: A)
        ensures self.view().len() == old(self.view()).len()
        ensures seq_perm(self.view(), old(self.view()))
        ensures seq_sorted(self.view())
        ensures seq_stable(self.view(), old(self.view()))
        panics if true
    {
        let tag = type_info::<T>().kind;
        let sz = sizeof(T);
        let is_radix_type = (tag == TypeTag::Int || tag == TypeTag::Uint || tag == TypeTag::Float && (sz == 4 || sz == 8)) && sz > 0 && sz <= 8;
        if is_radix_type {
            if sz == 1 && type_info::<T>().name.len() <= 3 {
                ghost let s0 = self.view();
                if simd_sort_dispatch(self) {
                    radix_perm_to_stable(self.view(), s0, tag != TypeTag::Uint);
                    return;
                }
            }
            if self.len >= SORT_RADIX_MIN {
                sort_stable_radix_in(self, alloc, tag != TypeTag::Uint);
                return;
            }
            ghost let s0 = self.view();
            if simd_sort_dispatch(self) {
                radix_perm_to_stable(self.view(), s0, tag != TypeTag::Uint);
                return;
            }
        }
        sort_stable_impl(self, alloc, OrdLess::<T> {});
        assert seq_sorted(self.view()) && seq_stable(self.view(), old(self.view())) by {
            seq_sorted_range_to_ord::<T>(self.view());
            seq_stable_less_to_ord::<T>(self.view(), old(self.view()));
        };
    }

    /// Reorders the slice so index `k` holds its ascending-order element.
    ///
    /// Panics: if `k >= self.len`.
    pub fn select_nth_unstable(self: SliceMut<T>, k: usize)
        ensures self.view().len() == old(self.view()).len()
        ensures seq_perm(self.view(), old(self.view()))
        ensures forall a in 0..k as int { !T::less(&self.view()[k as int], &self.view()[a]) }
        ensures forall b in k as int + 1..self.view().len() as int { !T::less(&self.view()[b], &self.view()[k as int]) }
        panics if true
    {
        if k >= self.len {
            panic("SliceMut::select_nth_unstable: index out of bounds");
        }
        if simd_select_dispatch(self, k) {
            return;
        }
        sort_select(self, k, OrdLess::<T> {});

        assert forall a in 0..k as int { !T::less(&self.view()[k as int], &self.view()[a]) } && forall b in k as int + 1..self.view().len() as int {
            !T::less(&self.view()[b], &self.view()[k as int])
        } by {
            seq_partitioned_ord::<T>(self.view(), k as int);
        };
    }

    /// Reorders the slice into a max-heap under `Ord`. Complexity: O(n).
    pub fn heapify(self: SliceMut<T>)
        ensures self.view().len() == old(self.view()).len()
        ensures seq_perm(self.view(), old(self.view()))
        ensures seq_heap(self.view())
        panics if true
    {
        heap_make(self, self.len, OrdLess::<T> {});
        assert seq_heap(self.view()) by {
            seq_heap_ord::<T>(self.view(), self.len as int);
            assert self.view().take(self.len as int) == self.view() by {};
        };
    }

    /// Restores the max-heap invariant under `Ord` after appending an element. Complexity: O(log n).
    pub fn push_heap(self: SliceMut<T>)
        ensures self.view().len() == old(self.view()).len()
        ensures seq_perm(self.view(), old(self.view()))
        ensures old(self.view()).len() > 0 && seq_heap(old(self.view()).take(old(self.view()).len() - 1)) ==> seq_heap(
            self.view(),
        )
        panics if true
    {
        seq_perm_refl(self.view());
        if self.len > 1 {
            assert seq_heap(old(self.view()).take(old(self.view()).len() - 1)) ==> seq_heap_less::<T, OrdLess<T>>(
                old(self.view()),
                self.len as int - 1,
            ) by {
                if seq_heap(old(self.view()).take(old(self.view()).len() - 1)) {
                    seq_heap_prefix_to_less::<T>(old(self.view()), self.len as int - 1);
                }
            };
            heap_sift_up(self, self.len - 1, OrdLess::<T> {});
            assert seq_heap(old(self.view()).take(old(self.view()).len() - 1)) ==> seq_heap(self.view()) by {
                if seq_heap(old(self.view()).take(old(self.view()).len() - 1)) {
                    seq_heap_ord::<T>(self.view(), self.len as int);
                    assert self.view().take(self.len as int) == self.view() by {};
                }
            };
        }
    }

    /// Moves the maximum element to the end while keeping `self[0..len - 1]` a max-heap. Complexity: O(log n).
    pub fn pop_heap(self: SliceMut<T>)
        ensures self.view().len() == old(self.view()).len()
        ensures seq_perm(self.view(), old(self.view()))
        ensures old(self.view()).len() > 0 && seq_heap(old(self.view())) ==> self.view()[self.view().len() - 1] == old(self.view())[0] && seq_heap(
            self.view().take(self.view().len() - 1),
        )
        panics if true
    {
        assert self.len > 0 && seq_heap(old(self.view())) ==> seq_heap_less::<T, OrdLess<T>>(
            old(self.view()),
            self.len as int,
        ) by {
            if self.len > 0 && seq_heap(old(self.view())) {
                seq_heap_to_less::<T>(old(self.view()));
            }
        };
        heap_pop(self, self.len, OrdLess::<T> {});
        assert self.len > 0 && seq_heap(old(self.view())) ==> seq_heap(self.view().take(self.len() as int - 1)) by {
            if self.len > 0 && seq_heap(old(self.view())) {
                seq_heap_ord::<T>(self.view(), self.len as int - 1);
            }
        };
    }

    /// Sorts a max-heap into ascending order in place. Complexity: O(n log n).
    pub fn sort_heap(self: SliceMut<T>)
        ensures self.view().len() == old(self.view()).len()
        ensures seq_perm(self.view(), old(self.view()))
        ensures seq_heap(old(self.view())) ==> seq_sorted(self.view())
        panics if true
    {
        assert seq_heap(old(self.view())) ==> seq_heap_less::<T, OrdLess<T>>(old(self.view()), self.len as int) by {
            if seq_heap(old(self.view())) {
                seq_heap_to_less::<T>(old(self.view()));
            }
        };
        heap_sort(self, self.len, OrdLess::<T> {});
        assert seq_heap(old(self.view())) ==> seq_sorted(self.view()) by {
            if seq_heap(old(self.view())) {
                assert self.view().take(self.len as int) == self.view() by {};
                seq_sorted_ord::<T>(self.view());
            }
        };
    }
}

extend<T: Eq> SliceMut<T> {
    /// Deduplicates consecutive equal elements in place, moving duplicates to the tail and returning the unique prefix length.
    pub fn partition_dedup(self: SliceMut<T>) usize
        ensures |r| r <= self.len() && self.view().len() == old(self.view()).len() && seq_perm(
            self.view(),
            old(self.view()),
        )
        panics if false
    {
        let n = self.len;
        seq_perm_refl(self.view());
        if n < 2 {
            return n;
        }
        ghost let s0 = self.view();
        let mut w: usize = 1;
        for r in 1..n
            invariant 1 <= w && w <= r && r <= n
            invariant self.view().len() == s0.len() && seq_perm(self.view(), s0)
        {
            if unsafe self.ptr[w - 1] != self[r] {
                if r != w {
                    ghost let sb = self.view();
                    slice_swap(self, r, w);
                    seq_perm_trans(self.view(), sb, s0);
                }
                w += 1;
            }
        }
        return w;
    }
}

extend<T: Clone> SliceMut<T> {
    /// Overwrites every element with clones of `value` (moving `value` into the last slot), freeing replaced elements.
    pub fn fill(self: SliceMut<T>, value: T) {
        let n = self.len;
        if n == 0 {
            return;
        }
        for i in 0..n - 1 {
            self[i] = value.clone();
        }
        self[n - 1] = value;
    }

    /// Clones each element of `src` into the corresponding slot of `self`.
    ///
    /// Panics: if `self.len != src.len`.
    pub fn clone_from_slice(self: SliceMut<T>, src: []T) {
        if self.len != src.len {
            panic("SliceMut::clone_from_slice: length mismatch");
        }
        for i in 0..self.len {
            self[i] = src[i].clone();
        }
    }
}

extend<T: Copy> SliceMut<T> {
    /// Copies all elements of `src` into `self` in one block copy.
    ///
    /// Panics: if `self.len != src.len`.
    pub const fn copy_from_slice(self: SliceMut<T>, src: []T)
        panics if self.len() != src.len()
        ensures self.view() == src.view()
    {
        if self.len != src.len {
            panic("SliceMut::copy_from_slice: length mismatch");
        }
        unsafe memcpy(self.ptr, src.ptr, self.len * sizeof(T));
    }
}
