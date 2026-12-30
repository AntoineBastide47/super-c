// Borrowed contiguous element views (`Slice<'a, T>` / `[]T` and `SliceMut<'a, T>` / `[]mut T`).
// Non-owning `(ptr, len)` fat pointers; `Slice` is shared and `Copy`, `SliceMut` is exclusive
// and permits in-place mutation, sorting, partitioning, and binary-heap algorithms.
// Constructing a slice from raw pointers or writing its fields requires `unsafe`.

import std::spec::seq as *;
import std::spec::arith as arith;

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

const SORT_INSERTION_MAX: usize = 20;
const SORT_NINTHER_MIN: usize = 50;
const SORT_PIVOT_SWAPS_MAX: usize = 12;
const SORT_PARTIAL_STEPS: usize = 5;
const SORT_PARTIAL_SHIFT_MIN: usize = 50;
const SORT_LOMUTO_SIZE_MAX: usize = 96;
const STABLE_BLOCK: usize = 16;
const STABLE_STACK_BYTES: usize = 4096;
const ROTATE_DIRECT_BYTES: usize = 256;
const STABLE_QUICK_MIN: usize = 96;
const STABLE_SAMPLE_MIN: usize = 2048;
const SORT_RADIX_MIN: usize = 512;
const SELECT_SMALL: usize = 10;

interface SortLess<T>: Copy {
    spec fn ordered() bool;
    spec fn lt_spec(a: &T, b: &T) bool;
    fn lt(self: Self, a: &T, b: &T) bool
        ensures |r| Self::ordered() ==> r == Self::lt_spec(a, b);
    lemma lt_irrefl(self: &Self, a: &T)
        requires Self::ordered()
        ensures !Self::lt_spec(a, a);
    lemma lt_trans(self: &Self, a: &T, b: &T, c: &T)
        requires Self::ordered() && Self::lt_spec(a, b) && Self::lt_spec(b, c)
        ensures Self::lt_spec(a, c);
    lemma lt_neg_trans(self: &Self, a: &T, b: &T, c: &T)
        requires Self::ordered() && !Self::lt_spec(a, b) && !Self::lt_spec(b, c)
        ensures !Self::lt_spec(a, c);
}

@derive(Copy)
// Default `SortLess<T>` comparator delegating to `Ord::cmp` (`a < b`).
struct OrdLess<T> {}

extend<T: Ord> OrdLess<T> as SortLess<T> {
    spec fn ordered() bool {
        return true;
    }

    spec fn lt_spec(a: &T, b: &T) bool {
        return T::less(a, b);
    }

    @always_inline
    pub fn lt(self: OrdLess<T>, a: &T, b: &T) bool {
        return a.cmp(b) < 0;
    }

    lemma lt_irrefl(self: &OrdLess<T>, a: &T) {
        T::less_irrefl(a);
    }

    lemma lt_trans(self: &OrdLess<T>, a: &T, b: &T, c: &T) {
        T::less_trans(a, b, c);
    }

    lemma lt_neg_trans(self: &OrdLess<T>, a: &T, b: &T, c: &T) {
        if T::less(a, c) {
            T::less_total(a, b);
            if T::less(b, a) {
                T::less_trans(b, a, c);
            } else if T::equiv(a, b) {
                T::less_equiv(a, b, c);
            }
        }
    }
}

// `SortLess<T>` comparator wrapping a user `fn(&T, &T) Ordering` closure (`Ordering::Less`).
struct CmpLess<T, F> {
    pub f: F,
}

extend<T, F: fn(&T, &T) i32> CmpLess<T, F> as SortLess<T> {
    spec fn ordered() bool {
        return false;
    }

    spec fn lt_spec(a: &T, b: &T) bool {
        return false;
    }

    @always_inline
    pub fn lt(self: CmpLess<T, F>, a: &T, b: &T) bool {
        return self.f(a, b) < 0;
    }

    lemma lt_irrefl(self: &CmpLess<T, F>, a: &T) {}
    lemma lt_trans(self: &CmpLess<T, F>, a: &T, b: &T, c: &T) {}
    lemma lt_neg_trans(self: &CmpLess<T, F>, a: &T, b: &T, c: &T) {}
}

// `SortLess<T>` comparator projecting elements through key extractor `f: fn(&T) K` and comparing via `Ord`.
struct KeyLess<T, K, F> {
    pub f: F,
}

extend<T, K: Ord, F: fn(&T) K> KeyLess<T, K, F> as SortLess<T> {
    spec fn ordered() bool {
        return false;
    }

    spec fn lt_spec(a: &T, b: &T) bool {
        return false;
    }

    @always_inline
    pub fn lt(self: KeyLess<T, K, F>, a: &T, b: &T) bool {
        return self.f(a) < self.f(b);
    }

    lemma lt_irrefl(self: &KeyLess<T, K, F>, a: &T) {}
    lemma lt_trans(self: &KeyLess<T, K, F>, a: &T, b: &T, c: &T) {}
    lemma lt_neg_trans(self: &KeyLess<T, K, F>, a: &T, b: &T, c: &T) {}
}

spec fn seq_sorted_less<T, L: SortLess<T>>(s: Seq<T>) bool {
    return forall i in 0..s.len() as int - 1 { !L::lt_spec(&s[i + 1], &s[i]) };
}

spec fn seq_heap_less<T, L: SortLess<T>>(s: Seq<T>, n: int) bool {
    return forall i in 1..n { !L::lt_spec(&s[(i - 1) / 2], &s[i]) };
}

spec fn heap_node<T, L: SortLess<T>>(s: Seq<T>, n: int, k: int) bool
    requires 0 <= k && k < n && n <= s.len()
{
    return (2 * k + 1 < n ==> !L::lt_spec(&s[k], &s[2 * k + 1])) && (2 * k + 2 < n ==> !L::lt_spec(&s[k], &s[2 * k + 2]));
}

spec fn heap_from<T, L: SortLess<T>>(s: Seq<T>, lo: int, n: int) bool
    requires 0 <= lo && lo <= n && n <= s.len()
{
    return forall k in lo..n { heap_node::<T, L>(s, n, k) };
}

spec fn is_desc(root: int, i: int) bool
    requires 0 <= root && 0 <= i
    decreases i
{
    if i <= root {
        return i == root;
    }
    return (i - 1) / 2 >= root && is_desc(root, (i - 1) / 2);
}

lemma seq_skip_eq_from<T>(a: Seq<T>, b: Seq<T>, n: int)
    requires a.len() == b.len() && 0 <= n && n <= a.len()
    requires forall k in n..a.len() as int { a[k] == b[k] }
    ensures a.skip(n) == b.skip(n)
{}

lemma heap_from_to_less<T, L: SortLess<T>>(s: Seq<T>, n: int)
    requires 0 <= n && n <= s.len() && heap_from::<T, L>(s, 0, n)
    ensures seq_heap_less::<T, L>(s, n)
{
    if n <= 1 {
        return;
    }
    let mut i: int = 1;
    while i < n
        invariant 1 <= i && i <= n
        invariant forall q in 1..i { !L::lt_spec(&s[(q - 1) / 2], &s[q]) }
        decreases n - i
    {
        let p = (i - 1) / 2;
        assert 0 <= p && p < i && (i == 2 * p + 1 || i == 2 * p + 2) by {};
        assert heap_node::<T, L>(s, n, p) by {};
        i += 1;
    }
}

lemma heap_less_to_from<T, L: SortLess<T>>(s: Seq<T>, n: int)
    requires 0 <= n && n <= s.len() && seq_heap_less::<T, L>(s, n)
    ensures heap_from::<T, L>(s, 0, n)
{
    let mut k: int = 0;
    while k < n
        invariant 0 <= k && k <= n
        invariant forall q in 0..k { heap_node::<T, L>(s, n, q) }
        decreases n - k
    {
        if 2 * k + 1 < n {
            assert (2 * k + 1 - 1) / 2 == k by {};
        }
        if 2 * k + 2 < n {
            assert (2 * k + 2 - 1) / 2 == k by {};
        }
        k += 1;
    }
}

lemma perm_trans_cf<T>(a: Seq<T>, b: Seq<T>, c: Seq<T>)
    requires cell_free::<T>() ==> seq_perm(a, b) && seq_perm(b, c)
    ensures cell_free::<T>() ==> seq_perm(a, c)
{
    if cell_free::<T>() {
        seq_perm_trans(a, b, c);
    }
}

lemma perm_swap_step_cf<T>(sb: Seq<T>, s0: Seq<T>, x: T, i: int, j: int)
    requires 0 <= i && i < sb.len() && 0 <= j && j < sb.len()
    requires cell_free::<T>() ==> seq_perm(sb.update(i, x), s0)
    ensures cell_free::<T>() ==> seq_perm(sb.update(i, sb[j]).update(j, x), s0)
{
    if cell_free::<T>() {
        let hb = sb.update(i, x);
        seq_perm_swap(hb, i, j);
        assert sb.update(i, sb[j]).update(j, x) == hb.update(i, hb[j]).update(j, hb[i]) by {};
        seq_perm_trans(sb.update(i, sb[j]).update(j, x), hb, s0);
    }
}

lemma heap_down_step<T, L: SortLess<T>>(less: L, sb: Seq<T>, root: int, n: int, i: int, c: int)
    requires L::ordered() && 0 <= root && root <= i && i < n && n <= sb.len()
    requires c == 2 * i + 1 || c == 2 * i + 2 && 2 * i + 2 < n
    requires c < n
    requires i == root ==> heap_from::<T, L>(sb, root + 1, n)
    requires i > root ==> heap_from::<T, L>(sb, root, n)
    requires c == 2 * i + 1 && 2 * i + 2 < n ==> !L::lt_spec(&sb[2 * i + 1], &sb[2 * i + 2])
    requires c == 2 * i + 2 ==> L::lt_spec(&sb[2 * i + 1], &sb[2 * i + 2])
    ensures heap_from::<T, L>(sb.update(i, sb[c]), root, n)
{
    let sn = sb.update(i, sb[c]);
    less.lt_irrefl(&sn[i]);
    let mut k = root;
    while k < n
        invariant root <= k && k <= n
        invariant forall q in root..k { heap_node::<T, L>(sn, n, q) }
        decreases n - k
    {
        if k == i {
            if c == 2 * i + 2 {
                if L::lt_spec(&sb[2 * i + 2], &sb[2 * i + 1]) {
                    less.lt_trans(&sb[2 * i + 1], &sb[2 * i + 2], &sb[2 * i + 1]);
                    less.lt_irrefl(&sb[2 * i + 1]);
                }
            }
        } else if 2 * k + 1 == i || 2 * k + 2 == i {
            assert i > root by {};
            assert heap_node::<T, L>(sb, n, k) by {};
            assert heap_node::<T, L>(sb, n, i) by {};
            less.lt_neg_trans(&sb[k], &sb[i], &sb[c]);
        } else {
            assert heap_node::<T, L>(sb, n, k) by {};
        }
        k += 1;
    }
}

lemma heap_up_step<T, L: SortLess<T>>(less: L, sb: Seq<T>, x: T, root: int, n: int, i: int, parent: int)
    requires L::ordered() && 0 <= root && root <= parent && parent < i && i < n && n <= sb.len()
    requires parent == (i - 1) / 2 && L::lt_spec(&sb[parent], &x)
    requires heap_from::<T, L>(sb, root, n)
    ensures heap_from::<T, L>(sb.update(i, sb[parent]), root, n)
    ensures 2 * parent + 1 < n ==> !L::lt_spec(&x, &sb.update(i, sb[parent])[2 * parent + 1])
    ensures 2 * parent + 2 < n ==> !L::lt_spec(&x, &sb.update(i, sb[parent])[2 * parent + 2])
{
    let sn = sb.update(i, sb[parent]);
    less.lt_irrefl(&sn[parent]);
    let mut k = root;
    while k < n
        invariant root <= k && k <= n
        invariant forall q in root..k { heap_node::<T, L>(sn, n, q) }
        decreases n - k
    {
        if k == i {
            assert i == 2 * parent + 1 || i == 2 * parent + 2 by {};
            assert heap_node::<T, L>(sb, n, parent) by {};
            assert heap_node::<T, L>(sb, n, i) by {};
            if 2 * i + 1 < n {
                less.lt_neg_trans(&sb[parent], &sb[i], &sb[2 * i + 1]);
            }
            if 2 * i + 2 < n {
                less.lt_neg_trans(&sb[parent], &sb[i], &sb[2 * i + 2]);
            }
        } else {
            assert heap_node::<T, L>(sb, n, k) by {};
        }
        k += 1;
    }
    assert heap_node::<T, L>(sb, n, parent) by {};
    if 2 * parent + 1 < n && L::lt_spec(&x, &sn[2 * parent + 1]) {
        less.lt_trans(&sb[parent], &x, &sn[2 * parent + 1]);
    }
    if 2 * parent + 2 < n && L::lt_spec(&x, &sn[2 * parent + 2]) {
        less.lt_trans(&sb[parent], &x, &sn[2 * parent + 2]);
    }
}

lemma heap_up_first<T, L: SortLess<T>>(less: L, sb: Seq<T>, x: T, i0: int, parent: int)
    requires L::ordered() && 0 < i0 && i0 < sb.len() && parent == (i0 - 1) / 2
    requires L::lt_spec(&sb[parent], &x) && heap_from::<T, L>(sb, 0, i0)
    ensures heap_from::<T, L>(sb.update(i0, sb[parent]), 0, i0 + 1)
    ensures 2 * parent + 1 < i0 + 1 ==> !L::lt_spec(&x, &sb.update(i0, sb[parent])[2 * parent + 1])
    ensures 2 * parent + 2 < i0 + 1 ==> !L::lt_spec(&x, &sb.update(i0, sb[parent])[2 * parent + 2])
{
    let n = i0 + 1;
    let sn = sb.update(i0, sb[parent]);
    less.lt_irrefl(&sn[parent]);
    let mut k: int = 0;
    while k < n
        invariant 0 <= k && k <= n
        invariant forall q in 0..k { heap_node::<T, L>(sn, n, q) }
        decreases n - k
    {
        if k < i0 {
            assert heap_node::<T, L>(sb, i0, k) by {};
        }
        k += 1;
    }
    if 2 * parent + 1 < n && L::lt_spec(&x, &sn[2 * parent + 1]) {
        less.lt_trans(&sb[parent], &x, &sn[2 * parent + 1]);
    }
    if 2 * parent + 2 < n && L::lt_spec(&x, &sn[2 * parent + 2]) {
        less.lt_trans(&sb[parent], &x, &sn[2 * parent + 2]);
    }
}

lemma heap_place_step<T, L: SortLess<T>>(sb: Seq<T>, x: T, root: int, n: int, i: int)
    requires L::ordered() && 0 <= root && root <= i && i < n && n <= sb.len()
    requires heap_from::<T, L>(sb, root, n)
    requires i > root ==> !L::lt_spec(&sb[(i - 1) / 2], &x)
    requires 2 * i + 1 < n ==> !L::lt_spec(&x, &sb[2 * i + 1])
    requires 2 * i + 2 < n ==> !L::lt_spec(&x, &sb[2 * i + 2])
    ensures heap_from::<T, L>(sb.update(i, x), root, n)
{
    let sn = sb.update(i, x);
    let mut k = root;
    while k < n
        invariant root <= k && k <= n
        invariant forall q in root..k { heap_node::<T, L>(sn, n, q) }
        decreases n - k
    {
        if k != i {
            assert heap_node::<T, L>(sb, n, k) by {};
            if 2 * k + 1 == i || 2 * k + 2 == i {
                assert k == (i - 1) / 2 by {};
            }
        }
        k += 1;
    }
}

lemma heap_place_end<T, L: SortLess<T>>(sb: Seq<T>, x: T, i0: int)
    requires L::ordered() && 0 <= i0 && i0 < sb.len()
    requires heap_from::<T, L>(sb, 0, i0)
    requires i0 > 0 ==> !L::lt_spec(&sb[(i0 - 1) / 2], &x)
    ensures heap_from::<T, L>(sb.update(i0, x), 0, i0 + 1)
{
    let n = i0 + 1;
    let sn = sb.update(i0, x);
    let mut k: int = 0;
    while k < n
        invariant 0 <= k && k <= n
        invariant forall q in 0..k { heap_node::<T, L>(sn, n, q) }
        decreases n - k
    {
        if k < i0 {
            assert heap_node::<T, L>(sb, i0, k) by {};
            if 2 * k + 1 == i0 || 2 * k + 2 == i0 {
                assert k == (i0 - 1) / 2 by {};
            }
        }
        k += 1;
    }
}

lemma heap_place_cf<T, L: SortLess<T>>(sb: Seq<T>, x: T, root: int, n: int, i: int)
    requires 0 <= root && root <= i && i < n && n <= sb.len()
    ensures cell_free::<T>() && L::ordered() && heap_from::<T, L>(sb, root, n) && (i > root ==> !L::lt_spec(
        &sb[(i - 1) / 2],
        &x,
    )) && (2 * i + 1 < n ==> !L::lt_spec(&x, &sb[2 * i + 1])) && (2 * i + 2 < n ==> !L::lt_spec(&x, &sb[2 * i + 2])) ==> heap_from::<
        T,
        L
    >(sb.update(i, x), root, n)
{
    if cell_free::<T>() && L::ordered() && heap_from::<T, L>(sb, root, n) && (i > root ==> !L::lt_spec(
        &sb[(i - 1) / 2],
        &x,
    )) && (2 * i + 1 < n ==> !L::lt_spec(&x, &sb[2 * i + 1])) && (2 * i + 2 < n ==> !L::lt_spec(&x, &sb[2 * i + 2])) {
        heap_place_step::<T, L>(sb, x, root, n, i);
    }
}

lemma heap_place_up_cf<T, L: SortLess<T>>(sb: Seq<T>, x: T, i0: int, i: int)
    requires 0 <= i && i <= i0 && i0 < sb.len()
    ensures cell_free::<T>() && L::ordered() && (i == i0 ==> heap_from::<T, L>(sb, 0, i0)) && (i < i0 ==> heap_from::<
        T,
        L
    >(sb, 0, i0 + 1)) && (i > 0 ==> !L::lt_spec(&sb[(i - 1) / 2], &x)) && (2 * i + 1 < i0 + 1 ==> !L::lt_spec(
        &x,
        &sb[2 * i + 1],
    )) && (2 * i + 2 < i0 + 1 ==> !L::lt_spec(&x, &sb[2 * i + 2])) ==> seq_heap_less::<T, L>(sb.update(i, x), i0 + 1)
{
    if cell_free::<T>() && L::ordered() && (i == i0 ==> heap_from::<T, L>(sb, 0, i0)) && (i < i0 ==> heap_from::<T, L>(
        sb,
        0,
        i0 + 1,
    )) && (i > 0 ==> !L::lt_spec(&sb[(i - 1) / 2], &x)) && (2 * i + 1 < i0 + 1 ==> !L::lt_spec(&x, &sb[2 * i + 1])) && (2 * i + 2 < i0 + 1 ==> !L::lt_spec(
        &x,
        &sb[2 * i + 2],
    )) {
        if i == i0 {
            heap_place_end::<T, L>(sb, x, i0);
        } else {
            heap_place_step::<T, L>(sb, x, 0, i0 + 1, i);
        }
        heap_from_to_less::<T, L>(sb.update(i, x), i0 + 1);
    }
}

lemma heap_pop_init_from<T, L: SortLess<T>>(s0: Seq<T>, s1: Seq<T>, n: int)
    requires 2 <= n && n <= s0.len() && s1 == s0.update(0, s0[n - 1]).update(n - 1, s0[0])
    requires seq_heap_less::<T, L>(s0, n)
    ensures heap_from::<T, L>(s1, 1, n - 1)
{
    heap_less_to_from::<T, L>(s0, n);
    let mut k: int = 1;
    while k < n - 1
        invariant 1 <= k && k <= n - 1
        invariant forall q in 1..k { heap_node::<T, L>(s1, n - 1, q) }
        decreases n - 1 - k
    {
        assert heap_node::<T, L>(s0, n, k) by {};
        k += 1;
    }
}

lemma heap_pop_bound_t1<T, L: SortLess<T>>(less: L, s0: Seq<T>, s1: Seq<T>, n: int)
    requires L::ordered() && 2 <= n && n <= s0.len() && s1.len() == s0.len()
    requires seq_heap_less::<T, L>(s0, n)
    requires s1 == s0.update(0, s0[n - 1]).update(n - 1, s0[0])
    ensures forall q in 0..n - 1 { !L::lt_spec(&s0[0], &s1.take(n - 1)[q]) }
{
    let t1 = s1.take(n - 1);
    let mut j: int = 0;
    while j < n - 1
        invariant 0 <= j && j <= n - 1
        invariant forall q in 0..j { !L::lt_spec(&s0[0], &t1[q]) }
        decreases n - 1 - j
    {
        if j == 0 {
            seq_heap_less_max::<T, L>(less, s0, n, n - 1);
        } else {
            seq_heap_less_max::<T, L>(less, s0, n, j);
        }
        j += 1;
    }
}

lemma heap_pop_bound_t2<T, L: SortLess<T>>(t1: Seq<T>, t2: Seq<T>, max_v: T)
    requires t2.len() == t1.len() && seq_perm(t2, t1)
    requires forall q in 0..t1.len() as int { !L::lt_spec(&max_v, &t1[q]) }
    ensures forall k in 0..t2.len() as int { !L::lt_spec(&max_v, &t2[k]) }
{
    let mut k: int = 0;
    while k < t2.len() as int
        invariant 0 <= k && k <= t2.len() as int
        invariant forall q in 0..k { !L::lt_spec(&max_v, &t2[q]) }
        decreases t2.len() as int - k
    {
        seq_perm_has(t2, t1, k);
        k += 1;
    }
}

lemma heap_pop_bound<T, L: SortLess<T>>(less: L, s0: Seq<T>, s1: Seq<T>, s2: Seq<T>, n: int)
    requires L::ordered() && 2 <= n && n <= s0.len() && s1.len() == s0.len() && s2.len() == s0.len()
    requires seq_heap_less::<T, L>(s0, n)
    requires s1 == s0.update(0, s0[n - 1]).update(n - 1, s0[0])
    requires forall k in n - 1..s0.len() as int { s2[k] == s1[k] } && seq_perm(s2, s1)
    ensures forall k in 0..n - 1 { !L::lt_spec(&s2[n - 1], &s2[k]) }
{
    seq_skip_eq_from(s2, s1, n - 1);
    seq_perm_prefix(s2, s1, n - 1);
    heap_pop_bound_t1::<T, L>(less, s0, s1, n);
    heap_pop_bound_t2::<T, L>(s1.take(n - 1), s2.take(n - 1), s0[0]);
    assert s2[n - 1] == s0[0] by {};
}

lemma heap_sort_step<T, L: SortLess<T>>(sb: Seq<T>, sn: Seq<T>, end: int, n: int)
    requires L::ordered() && 2 <= end && end <= n && n <= sb.len() && sn.len() == sb.len()
    requires forall k in end..sb.len() as int { sn[k] == sb[k] } && seq_perm(sn, sb)
    requires seq_sorted_less::<T, L>(sb.subrange(end, n))
    requires forall a in 0..end { forall b in end..n { !L::lt_spec(&sb[b], &sb[a]) } }
    requires sn[end - 1] == sb[0]
    requires forall a in 0..end - 1 { !L::lt_spec(&sn[end - 1], &sn[a]) }
    ensures seq_sorted_less::<T, L>(sn.subrange(end - 1, n))
    ensures forall a in 0..end - 1 { forall b in end - 1..n { !L::lt_spec(&sn[b], &sn[a]) } }
{
    seq_skip_eq_from(sn, sb, end);
    let tb = sb.take(end);
    let tn = sn.take(end);
    seq_perm_prefix(sn, sb, end);
    let sub_b = sb.subrange(end, n);
    let sub_n = sn.subrange(end - 1, n);
    let m = n - (end - 1);
    let mut i: int = 0;
    while i < m - 1
        invariant 0 <= i && i <= m - 1
        invariant forall q in 0..i { !L::lt_spec(&sub_n[q + 1], &sub_n[q]) }
        decreases m - 1 - i
    {
        assert sub_n[i] == sn[end - 1 + i] && sub_n[i + 1] == sn[end + i] by {};
        if i == 0 {
            assert sn[end] == sb[end] && sn[end - 1] == sb[0] by {};
        } else {
            assert sub_b[i - 1] == sb[end - 1 + i] && sub_b[i] == sb[end + i] by {};
        }
        i += 1;
    }
    let mut a: int = 0;
    while a < end - 1
        invariant 0 <= a && a <= end - 1
        invariant forall q in 0..a { forall b in end - 1..n { !L::lt_spec(&sn[b], &sn[q]) } }
        decreases end - 1 - a
    {
        seq_perm_has(tn, tb, a);
        assert tn[a] == sn[a] by {};
        let mut b: int = end - 1;
        while b < n
            invariant end - 1 <= b && b <= n
            invariant forall q in end - 1..b { !L::lt_spec(&sn[q], &sn[a]) }
            decreases n - b
        {
            if b > end - 1 {
                assert sn[b] == sb[b] by {};
            }
            b += 1;
        }
        a += 1;
    }
}

lemma seq_heap_prefix_to_less<T: Ord>(s: Seq<T>, n: int)
    requires 0 <= n && n <= s.len() && seq_heap(s.take(n))
    ensures seq_heap_less::<T, OrdLess<T>>(s, n)
{
    if n <= 1 {
        return;
    }
    let t = s.take(n);
    let mut i: int = 1;
    while i < n
        invariant 1 <= i && i <= n
        invariant forall q in 1..i { !T::less(&s[(q - 1) / 2], &s[q]) }
        decreases n - i
    {
        assert t[i] == s[i] && t[(i - 1) / 2] == s[(i - 1) / 2] by {};
        i += 1;
    }
}

lemma heap_sort_finish<T, L: SortLess<T>>(s: Seq<T>, end: int, n: int)
    requires 0 <= end && end <= 1 && end <= n && n <= s.len()
    requires seq_sorted_less::<T, L>(s.subrange(end, n))
    requires forall a in 0..end { forall b in end..n { !L::lt_spec(&s[b], &s[a]) } }
    ensures seq_sorted_less::<T, L>(s.take(n))
{
    if n <= 1 {
        return;
    }
    let t = s.take(n);
    let sub = s.subrange(end, n);
    let mut i: int = 0;
    while i < n - 1
        invariant 0 <= i && i <= n - 1
        invariant forall q in 0..i { !L::lt_spec(&t[q + 1], &t[q]) }
        decreases n - 1 - i
    {
        assert t[i] == s[i] && t[i + 1] == s[i + 1] by {};
        if i >= end {
            assert sub[i - end] == s[i] && sub[i - end + 1] == s[i + 1] by {};
        }
        i += 1;
    }
}

lemma seq_heap_less_max<T, L: SortLess<T>>(less: L, s: Seq<T>, n: int, i: int)
    requires L::ordered() && 0 <= i && i < n && n <= s.len() && seq_heap_less::<T, L>(s, n)
    ensures !L::lt_spec(&s[0], &s[i])
    decreases i
{
    if i == 0 {
        less.lt_irrefl(&s[0]);
    } else {
        let p = (i - 1) / 2;
        seq_heap_less_max::<T, L>(less, s, n, p);
        less.lt_neg_trans(&s[0], &s[p], &s[i]);
    }
}

lemma seq_sorted_ord<T: Ord>(s: Seq<T>)
    requires seq_sorted_less::<T, OrdLess<T>>(s)
    ensures seq_sorted(s)
{}

lemma seq_heap_ord<T: Ord>(s: Seq<T>, n: int)
    requires 0 <= n && n <= s.len() && seq_heap_less::<T, OrdLess<T>>(s, n)
    ensures seq_heap(s.take(n))
{}

lemma seq_heap_to_less<T: Ord>(s: Seq<T>)
    requires seq_heap(s)
    ensures seq_heap_less::<T, OrdLess<T>>(s, s.len())
{}

spec fn less_equiv<T, L: SortLess<T>>(a: &T, b: &T) bool {
    return !L::lt_spec(a, b) && !L::lt_spec(b, a);
}

spec fn seq_filter_less<T, L: SortLess<T>>(s: Seq<T>, x: T) Seq<T>
    decreases s.len()
{
    if s.len() == 0 {
        return Seq::<T>::empty();
    }
    let p = seq_filter_less::<T, L>(s.take(s.len() - 1), x);
    return if less_equiv::<T, L>(&s[s.len() - 1], &x) {
        p.push(s[s.len() - 1])
    } else {
        p
    };
}

@opaque
spec fn seq_stable_less<T, L: SortLess<T>>(a: Seq<T>, b: Seq<T>) bool {
    return seq_perm(a, b) && forall i in 0..b.len() as int {
        seq_filter_less::<T, L>(a, b[i]) == seq_filter_less::<T, L>(b, b[i])
    };
}

lemma less_equiv_eq<T, L: SortLess<T>>(less: L, s: Seq<T>, x: T, y: T)
    requires L::ordered() && less_equiv::<T, L>(&x, &y)
    ensures seq_filter_less::<T, L>(s, x) == seq_filter_less::<T, L>(s, y)
    decreases s.len()
{
    if s.len() > 0 {
        let m = s.len() - 1;
        assert less_equiv::<T, L>(&s[m], &x) == less_equiv::<T, L>(&s[m], &y) by {
            if less_equiv::<T, L>(&s[m], &x) {
                less.lt_neg_trans(&s[m], &x, &y);
                less.lt_neg_trans(&y, &x, &s[m]);
            }
            if less_equiv::<T, L>(&s[m], &y) {
                less.lt_neg_trans(&s[m], &y, &x);
                less.lt_neg_trans(&x, &y, &s[m]);
            }
        };
        less_equiv_eq::<T, L>(less, s.take(m), x, y);
    }
}

lemma seq_stable_less_filter_eq<T, L: SortLess<T>>(less: L, a: Seq<T>, b: Seq<T>, x: T)
    requires L::ordered() && seq_stable_less::<T, L>(a, b)
    ensures seq_filter_less::<T, L>(a, x) == seq_filter_less::<T, L>(b, x)
{
    seq_perm_len(a, b);
    let m = b.len() as int;
    let mut j: int = 0;
    while j < m
        invariant 0 <= j && j <= m
        invariant forall q in 0..j { !less_equiv::<T, L>(&b[q], &x) }
        decreases m - j
    {
        if less_equiv::<T, L>(&b[j], &x) {
            less_equiv_eq::<T, L>(less, a, b[j], x);
            less_equiv_eq::<T, L>(less, b, b[j], x);
            return;
        }
        j += 1;
    }
    seq_filter_less_none::<T, L>(b, x);
    let mut r: int = 0;
    while r < m
        invariant 0 <= r && r <= m
        invariant forall q in 0..r { !less_equiv::<T, L>(&a[q], &x) }
        decreases m - r
    {
        seq_perm_count(a, b, a[r]);
        seq_count_has(a, a[r]);
        seq_count_has(b, a[r]);
        r += 1;
    }
    seq_filter_less_none::<T, L>(a, x);
}

lemma seq_filter_less_push<T, L: SortLess<T>>(s: Seq<T>, y: T, x: T)
    ensures seq_filter_less::<T, L>(s.push(y), x) == if less_equiv::<T, L>(&y, &x) {
        seq_filter_less::<T, L>(s, x).push(y)
    } else {
        seq_filter_less::<T, L>(s, x)
    }
{
    let t = s.push(y);
    assert t.take(t.len() - 1) == s && t[t.len() - 1] == y by {};
}

lemma seq_filter_less_concat<T, L: SortLess<T>>(a: Seq<T>, b: Seq<T>, x: T)
    ensures seq_filter_less::<T, L>(a.concat(b), x) == seq_filter_less::<T, L>(a, x).concat(
        seq_filter_less::<T, L>(b, x),
    )
    decreases b.len()
{
    if b.len() == 0 {
        assert a.concat(b) == a by {};
        assert seq_filter_less::<T, L>(a, x).concat(Seq::<T>::empty()) == seq_filter_less::<T, L>(a, x) by {};
    } else {
        let m = b.len() - 1;
        assert a.concat(b).take(a.len() + m) == a.concat(b.take(m)) && a.concat(b)[a.len() + m] == b[m] by {};
        seq_filter_less_concat::<T, L>(a, b.take(m), x);
        if less_equiv::<T, L>(&b[m], &x) {
            assert seq_filter_less::<T, L>(a, x).concat(seq_filter_less::<T, L>(b.take(m), x).push(b[m])) == seq_filter_less::<
                T,
                L
            >(a, x).concat(seq_filter_less::<T, L>(b.take(m), x)).push(b[m]) by {};
        }
    }
}

lemma seq_filter_less_none<T, L: SortLess<T>>(s: Seq<T>, x: T)
    requires forall k in 0..s.len() as int { !less_equiv::<T, L>(&s[k], &x) }
    ensures seq_filter_less::<T, L>(s, x) == Seq::<T>::empty()
    decreases s.len()
{
    if s.len() > 0 {
        let p = s.take(s.len() - 1);
        assert forall k in 0..p.len() as int { p[k] == s[k] && !less_equiv::<T, L>(&p[k], &x) } by {};
        seq_filter_less_none::<T, L>(p, x);
    }
}

lemma seq_filter_less_head<T, L: SortLess<T>>(s: Seq<T>, x: T)
    requires s.len() > 0
    ensures seq_filter_less::<T, L>(s, x) == if less_equiv::<T, L>(&s[0], &x) {
        Seq::<T>::empty().push(s[0])
    } else {
        Seq::<T>::empty()
    }.concat(seq_filter_less::<T, L>(s.skip(1), x))
{
    let h = Seq::<T>::empty().push(s[0]);
    assert s == h.concat(s.skip(1)) by {};
    seq_filter_less_concat::<T, L>(h, s.skip(1), x);
    seq_filter_less_push::<T, L>(Seq::<T>::empty(), s[0], x);
}

lemma seq_stable_less_refl<T, L: SortLess<T>>(a: Seq<T>)
    ensures seq_stable_less::<T, L>(a, a)
{
    seq_perm_refl(a);
}

lemma seq_stable_less_trans<T, L: SortLess<T>>(a: Seq<T>, b: Seq<T>, c: Seq<T>)
    requires seq_stable_less::<T, L>(a, b) && seq_stable_less::<T, L>(b, c)
    ensures seq_stable_less::<T, L>(a, c)
{
    seq_perm_trans(a, b, c);
    let n = c.len() as int;
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n
        invariant forall k in 0..i { seq_filter_less::<T, L>(a, c[k]) == seq_filter_less::<T, L>(c, c[k]) }
        decreases n - i
    {
        seq_perm_count(b, c, c[i]);
        seq_count_has(c, c[i]);
        seq_count_has(b, c[i]);
        i += 1;
    }
}

lemma seq_stable_less_trans_cf<T, L: SortLess<T>>(a: Seq<T>, b: Seq<T>, c: Seq<T>)
    requires cell_free::<T>() && L::ordered() ==> seq_stable_less::<T, L>(a, b) && seq_stable_less::<T, L>(b, c)
    ensures cell_free::<T>() && L::ordered() ==> seq_stable_less::<T, L>(a, c)
{
    if cell_free::<T>() && L::ordered() {
        seq_stable_less_trans::<T, L>(a, b, c);
    }
}

lemma seq_stable_less_sub<T, L: SortLess<T>>(less: L, a: Seq<T>, b: Seq<T>, lo: int, hi: int)
    requires L::ordered() && seq_eq_outside(a, b, lo, hi)
    requires seq_stable_less::<T, L>(a.subrange(lo, hi), b.subrange(lo, hi))
    ensures seq_stable_less::<T, L>(a, b)
{
    let a0 = a.take(lo);
    let am = a.subrange(lo, hi);
    let a2 = a.skip(hi);
    let b0 = b.take(lo);
    let bm = b.subrange(lo, hi);
    let b2 = b.skip(hi);
    assert a0 == b0 by {
        assert forall k in 0..lo { a0[k] == a[k] && b0[k] == b[k] } by {};
    };
    let tail = a.len() - hi;
    let mut q: int = 0;
    while q < tail
        invariant 0 <= q && q <= tail
        invariant forall k in 0..q { a2[k] == b2[k] }
        decreases tail - q
    {
        assert a2[q] == a[hi + q] && b2[q] == b[hi + q] by {};
        q += 1;
    }
    assert a2 == b2 by {};
    seq_perm_sub(a, b, lo, hi);
    let n = b.len() as int;
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n
        invariant forall k in 0..i { seq_filter_less::<T, L>(a, b[k]) == seq_filter_less::<T, L>(b, b[k]) }
        decreases n - i
    {
        assert a == a0.concat(am).concat(a2) && b == b0.concat(bm).concat(b2) by {};
        seq_filter_less_concat::<T, L>(a0, am, b[i]);
        seq_filter_less_concat::<T, L>(a0.concat(am), a2, b[i]);
        seq_filter_less_concat::<T, L>(b0, bm, b[i]);
        seq_filter_less_concat::<T, L>(b0.concat(bm), b2, b[i]);
        seq_stable_less_filter_eq::<T, L>(less, am, bm, b[i]);
        i += 1;
    }
}

lemma seq_filter_ord_eq<T: Ord>(s: Seq<T>, x: T)
    ensures seq_filter_less::<T, OrdLess<T>>(s, x) == seq_filter_equiv(s, x)
    decreases s.len()
{
    if s.len() > 0 {
        let m = s.len() - 1;
        assert less_equiv::<T, OrdLess<T>>(&s[m], &x) == T::equiv(&s[m], &x) by {
            T::less_total(&s[m], &x);
            if T::equiv(&s[m], &x) {
                T::less_irrefl(&x);
                T::equiv_sym(&s[m], &x);
                T::less_equiv(&s[m], &x, &x);
                T::less_equiv(&x, &s[m], &x);
            }
        };
        seq_filter_ord_eq::<T>(s.take(m), x);
    }
}

lemma seq_stable_less_to_ord<T: Ord>(a: Seq<T>, b: Seq<T>)
    requires seq_stable_less::<T, OrdLess<T>>(a, b)
    ensures seq_stable(a, b)
{
    let n = b.len() as int;
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n
        invariant forall k in 0..i { seq_filter_equiv(a, b[k]) == seq_filter_equiv(b, b[k]) }
        decreases n - i
    {
        seq_filter_ord_eq::<T>(a, b[i]);
        seq_filter_ord_eq::<T>(b, b[i]);
        i += 1;
    }
}

lemma seq_stable_less_insert_tail<T, L: SortLess<T>>(less: L, s0: Seq<T>, s1: Seq<T>, lo: int, j: int, i: int)
    requires L::ordered() && 0 <= lo && lo <= j && j < i && i < s0.len() && s1.len() == s0.len()
    requires seq_perm(s1, s0) && seq_eq_outside(s1, s0, lo, i + 1)
    requires forall q in lo..j { s1[q] == s0[q] }
    requires s1[j] == s0[i]
    requires forall q in j + 1..i + 1 { s1[q] == s0[q - 1] }
    requires forall q in j..i { L::lt_spec(&s0[i], &s0[q]) }
    ensures seq_stable_less::<T, L>(s1, s0)
{
    seq_eq_outside_perm_sub(s1, s0, lo, i + 1);
    let sub0 = s0.subrange(lo, i + 1);
    let sub1 = s1.subrange(lo, i + 1);
    let m = i + 1 - lo;
    let mut k: int = 0;
    while k < m
        invariant 0 <= k && k <= m
        invariant forall q in 0..k { seq_filter_less::<T, L>(sub1, sub0[q]) == seq_filter_less::<T, L>(sub0, sub0[q]) }
        decreases m - k
    {
        seq_filter_less_insert_tail_x::<T, L>(less, s0, s1, lo, j, i, sub0[k]);
        k += 1;
    }
    assert seq_stable_less::<T, L>(sub1, sub0) by {};
    seq_stable_less_sub::<T, L>(less, s1, s0, lo, i + 1);
}

lemma seq_stable_less_swap_disjoint<T, L: SortLess<T>>(less: L, s0: Seq<T>, s1: Seq<T>, lo: int, mid: int, hi: int)
    requires L::ordered() && 0 <= lo && lo <= mid && mid <= hi && hi <= s0.len() && s1.len() == s0.len()
    requires seq_eq_outside(s1, s0, lo, hi)
    requires s1.subrange(lo, hi) == s0.subrange(mid, hi).concat(s0.subrange(lo, mid))
    requires forall a in lo..mid { forall b in mid..hi { L::lt_spec(&s0[b], &s0[a]) } }
    ensures seq_stable_less::<T, L>(s1, s0)
{
    let x = s0.subrange(lo, mid);
    let y = s0.subrange(mid, hi);
    assert s0.subrange(lo, hi) == x.concat(y) by {};
    seq_perm_rotate(x, y);
    seq_perm_sym(x.concat(y), y.concat(x));
    let n = hi - lo;
    let mut k: int = 0;
    while k < n
        invariant 0 <= k && k <= n
        invariant forall q in 0..k {
            seq_filter_less::<T, L>(s1.subrange(lo, hi), s0.subrange(lo, hi)[q]) == seq_filter_less::<T, L>(
                s0.subrange(lo, hi),
                s0.subrange(lo, hi)[q],
            )
        }
        decreases n - k
    {
        seq_filter_less_swap_disjoint_x::<T, L>(less, x, y, s0.subrange(lo, hi)[k]);
        k += 1;
    }
    assert seq_stable_less::<T, L>(s1.subrange(lo, hi), s0.subrange(lo, hi)) by {};
    seq_stable_less_sub::<T, L>(less, s1, s0, lo, hi);
}

lemma seq_stable_less_strict_desc_rev<T, L: SortLess<T>>(less: L, s0: Seq<T>, s1: Seq<T>, lo: int, hi: int)
    requires L::ordered() && 0 <= lo && lo <= hi && hi <= s0.len() && s1.len() == s0.len()
    requires seq_perm(s1, s0) && seq_eq_outside(s1, s0, lo, hi)
    requires forall i in lo..hi - 1 { L::lt_spec(&s0[i + 1], &s0[i]) }
    requires forall k in lo..hi { s1[k] == s0[lo + hi - 1 - k] }
    ensures seq_sorted_range::<T, L>(s1, lo, hi)
    ensures seq_stable_less::<T, L>(s1, s0)
{
    seq_eq_outside_perm_sub(s1, s0, lo, hi);
    let mut i = lo;
    while i < hi - 1
        invariant lo <= i && (hi - 1 < lo || i <= hi - 1)
        invariant forall q in lo..i { !L::lt_spec(&s1[q + 1], &s1[q]) }
        decreases hi - i
    {
        let r1 = lo + hi - 1 - i;
        assert s1[i] == s0[r1] && s1[i + 1] == s0[r1 - 1] && L::lt_spec(&s0[r1], &s0[r1 - 1]) by {};
        less.lt_irrefl(&s1[i]);
        if L::lt_spec(&s1[i + 1], &s1[i]) {
            less.lt_trans(&s1[i], &s1[i + 1], &s1[i]);
        }
        i += 1;
    }
    let n = hi - lo;
    let mut k: int = 0;
    while k < n
        invariant 0 <= k && k <= n
        invariant forall q in 0..k {
            seq_filter_less::<T, L>(s1.subrange(lo, hi), s0.subrange(lo, hi)[q]) == seq_filter_less::<T, L>(
                s0.subrange(lo, hi),
                s0.subrange(lo, hi)[q],
            )
        }
        decreases n - k
    {
        seq_filter_less_strict_desc_rev_x::<T, L>(less, s0, s1, lo, hi, s0.subrange(lo, hi)[k]);
        k += 1;
    }
    assert seq_stable_less::<T, L>(s1.subrange(lo, hi), s0.subrange(lo, hi)) by {};
    seq_stable_less_sub::<T, L>(less, s1, s0, lo, hi);
}

lemma seq_filter_less_insert_tail_x<T, L: SortLess<T>>(less: L, s0: Seq<T>, s1: Seq<T>, lo: int, j: int, i: int, x: T)
    requires L::ordered() && 0 <= lo && lo <= j && j < i && i < s0.len() && s1.len() == s0.len()
    requires seq_eq_outside(s1, s0, lo, i + 1)
    requires forall q in lo..j { s1[q] == s0[q] }
    requires s1[j] == s0[i]
    requires forall q in j + 1..i + 1 { s1[q] == s0[q - 1] }
    requires forall q in j..i { L::lt_spec(&s0[i], &s0[q]) }
    ensures seq_filter_less::<T, L>(s1.subrange(lo, i + 1), x) == seq_filter_less::<T, L>(s0.subrange(lo, i + 1), x)
{
    let pre = s0.subrange(lo, j);
    let mid = s0.subrange(j, i);
    let one = Seq::<T>::empty().push(s0[i]);
    let lhs = s1.subrange(lo, i + 1);
    let rhs = pre.concat(one).concat(mid);
    let mut k: int = 0;
    while k < i + 1 - lo
        invariant 0 <= k && k <= i + 1 - lo
        invariant forall q in 0..k { lhs[q] == rhs[q] }
        decreases i + 1 - lo - k
    {
        assert lhs[k] == s1[lo + k] by {};
        if lo + k < j {
            assert rhs[k] == pre[k] && pre[k] == s0[lo + k] by {};
        } else if lo + k == j {
            assert rhs[k] == s0[i] by {};
        } else {
            assert rhs[k] == mid[lo + k - j - 1] && mid[lo + k - j - 1] == s0[lo + k - 1] by {};
        }
        k += 1;
    }
    assert s0.subrange(lo, i + 1) == pre.concat(mid).concat(one) by {};
    assert lhs == rhs by {};
    seq_filter_less_concat::<T, L>(pre.concat(mid), one, x);
    seq_filter_less_concat::<T, L>(pre, mid, x);
    seq_filter_less_concat::<T, L>(pre.concat(one), mid, x);
    seq_filter_less_concat::<T, L>(pre, one, x);
    seq_filter_less_push::<T, L>(Seq::<T>::empty(), s0[i], x);
    if less_equiv::<T, L>(&s0[i], &x) {
        let mut q: int = 0;
        while q < mid.len() as int
            invariant 0 <= q && q <= mid.len()
            invariant forall r in 0..q { !less_equiv::<T, L>(&mid[r], &x) }
            decreases mid.len() as int - q
        {
            assert mid[q] == s0[j + q] && L::lt_spec(&s0[i], &mid[q]) by {};
            if less_equiv::<T, L>(&mid[q], &x) {
                less.lt_neg_trans(&s0[i], &x, &mid[q]);
            }
            q += 1;
        }
        seq_filter_less_none::<T, L>(mid, x);
        let fp = seq_filter_less::<T, L>(pre, x);
        let fo = seq_filter_less::<T, L>(one, x);
        assert fp.concat(Seq::<T>::empty()) == fp && fp.concat(fo).concat(Seq::<T>::empty()) == fp.concat(fo) by {};
    } else {
        let fp = seq_filter_less::<T, L>(pre, x);
        let fm = seq_filter_less::<T, L>(mid, x);
        assert fp.concat(fm).concat(Seq::<T>::empty()) == fp.concat(fm) && fp.concat(Seq::<T>::empty()) == fp by {};
    }
}

lemma seq_filter_less_swap_disjoint_x<T, L: SortLess<T>>(less: L, a: Seq<T>, b: Seq<T>, x: T)
    requires L::ordered()
    requires forall i in 0..a.len() as int { forall j in 0..b.len() as int { L::lt_spec(&b[j], &a[i]) } }
    ensures seq_filter_less::<T, L>(b.concat(a), x) == seq_filter_less::<T, L>(a.concat(b), x)
{
    seq_filter_less_concat::<T, L>(b, a, x);
    seq_filter_less_concat::<T, L>(a, b, x);
    if seq_filter_less::<T, L>(a, x).len() > 0 && seq_filter_less::<T, L>(b, x).len() > 0 {
        let mut ia: int = 0;
        let mut found_a = false;
        let mut ea: int = 0;
        while ia < a.len() as int
            invariant 0 <= ia && ia <= a.len()
            invariant found_a ==> 0 <= ea && ea < a.len() && less_equiv::<T, L>(&a[ea], &x)
            invariant !found_a ==> forall k in 0..ia { !less_equiv::<T, L>(&a[k], &x) }
            decreases a.len() as int - ia
        {
            if less_equiv::<T, L>(&a[ia], &x) {
                found_a = true;
                ea = ia;
            }
            ia += 1;
        }
        if !found_a {
            seq_filter_less_none::<T, L>(a, x);
        } else {
            let mut ib: int = 0;
            while ib < b.len() as int
                invariant 0 <= ib && ib <= b.len()
                invariant forall k in 0..ib { !less_equiv::<T, L>(&b[k], &x) }
                decreases b.len() as int - ib
            {
                if less_equiv::<T, L>(&b[ib], &x) {
                    less.lt_neg_trans(&b[ib], &x, &a[ea]);
                }
                ib += 1;
            }
            seq_filter_less_none::<T, L>(b, x);
        }
    }
}

lemma seq_filter_less_strict_desc_rev_x<T, L: SortLess<T>>(less: L, s0: Seq<T>, s1: Seq<T>, lo: int, hi: int, x: T)
    requires L::ordered() && 0 <= lo && lo <= hi && hi <= s0.len() && s1.len() == s0.len()
    requires forall i in lo..hi - 1 { L::lt_spec(&s0[i + 1], &s0[i]) }
    requires forall k in lo..hi { s1[k] == s0[lo + hi - 1 - k] }
    ensures seq_filter_less::<T, L>(s1.subrange(lo, hi), x) == seq_filter_less::<T, L>(s0.subrange(lo, hi), x)
{
    let n = hi - lo;
    let a = s0.subrange(lo, hi);
    let b = s1.subrange(lo, hi);
    let mut i: int = 0;
    let mut found = false;
    let mut pos: int = 0;
    while i < n
        invariant 0 <= i && i <= n
        invariant found ==> 0 <= pos && pos < i && less_equiv::<T, L>(&a[pos], &x)
        invariant found ==> forall k in 0..pos { !less_equiv::<T, L>(&a[k], &x) }
        invariant found ==> forall k in pos + 1..i { !less_equiv::<T, L>(&a[k], &x) }
        invariant !found ==> forall k in 0..i { !less_equiv::<T, L>(&a[k], &x) }
        decreases n - i
    {
        if less_equiv::<T, L>(&a[i], &x) {
            if found {
                strict_desc_pair::<T, L>(less, s0, lo, hi, lo + pos, lo + i);
                less.lt_neg_trans(&a[i], &x, &a[pos]);
            }
            found = true;
            pos = i;
        }
        i += 1;
    }
    if !found {
        seq_filter_less_none::<T, L>(a, x);
        let mut j: int = 0;
        while j < n
            invariant 0 <= j && j <= n
            invariant forall k in 0..j { !less_equiv::<T, L>(&b[k], &x) }
            decreases n - j
        {
            assert b[j] == a[n - 1 - j] by {};
            j += 1;
        }
        seq_filter_less_none::<T, L>(b, x);
    } else {
        let a_pre = a.take(pos);
        let a_mid = Seq::<T>::empty().push(a[pos]);
        let a_suf = a.skip(pos + 1);
        assert a == a_pre.concat(a_mid).concat(a_suf) by {};
        seq_filter_less_none::<T, L>(a_pre, x);
        seq_filter_less_none::<T, L>(a_suf, x);
        seq_filter_less_concat::<T, L>(a_pre.concat(a_mid), a_suf, x);
        seq_filter_less_concat::<T, L>(a_pre, a_mid, x);
        let rpos = n - 1 - pos;
        let b_pre = b.take(rpos);
        let b_mid = Seq::<T>::empty().push(b[rpos]);
        let b_suf = b.skip(rpos + 1);
        assert b[rpos] == a[pos] && b == b_pre.concat(b_mid).concat(b_suf) by {};
        let mut j1: int = 0;
        while j1 < rpos
            invariant 0 <= j1 && j1 <= rpos
            invariant forall k in 0..j1 { !less_equiv::<T, L>(&b_pre[k], &x) }
            decreases rpos - j1
        {
            assert b_pre[j1] == a[n - 1 - j1] && n - 1 - j1 > pos by {};
            j1 += 1;
        }
        seq_filter_less_none::<T, L>(b_pre, x);
        let mut j2: int = 0;
        while j2 < n - 1 - rpos
            invariant 0 <= j2 && j2 <= n - 1 - rpos
            invariant forall k in 0..j2 { !less_equiv::<T, L>(&b_suf[k], &x) }
            decreases n - 1 - rpos - j2
        {
            assert b_suf[j2] == a[pos - 1 - j2] && pos - 1 - j2 < pos by {};
            j2 += 1;
        }
        seq_filter_less_none::<T, L>(b_suf, x);
        seq_filter_less_concat::<T, L>(b_pre.concat(b_mid), b_suf, x);
        seq_filter_less_concat::<T, L>(b_pre, b_mid, x);
    }
}

lemma strict_desc_pair<T, L: SortLess<T>>(less: L, s: Seq<T>, lo: int, hi: int, i: int, j: int)
    requires L::ordered() && 0 <= lo && lo <= i && i < j && j < hi && hi <= s.len()
    requires forall k in lo..hi - 1 { L::lt_spec(&s[k + 1], &s[k]) }
    ensures L::lt_spec(&s[j], &s[i])
    decreases j - i
{
    if j > i + 1 {
        strict_desc_pair::<T, L>(less, s, lo, hi, i, j - 1);
        less.lt_trans(&s[j], &s[j - 1], &s[i]);
    }
}

interface SortPivotPred<T>: Copy {
    spec fn holds(x: &T, piv: &T) bool;
    spec fn pure() bool;
    fn test(self: Self, x: &T, piv: &T) bool
        ensures |r| Self::pure() ==> r == Self::holds(x, piv)
        panics if true;
}

// `BinaryPred<T>` adapter for `lower_bound`: holds for elements strictly less than the target key.
struct BelowLess<T, L> {
    pub less: L,
}

extend<T, L: SortLess<T>> BelowLess<T, L> as SortPivotPred<T> {
    spec fn holds(x: &T, piv: &T) bool {
        return L::lt_spec(x, piv);
    }
    spec fn pure() bool {
        return L::ordered();
    }
    @always_inline
    pub fn test(self: BelowLess<T, L>, x: &T, piv: &T) bool {
        return self.less.lt(x, piv);
    }
}

// `BinaryPred<T>` adapter for `upper_bound`: holds for elements less than or equal to the target key.
struct UpToLess<T, L> {
    pub less: L,
}

extend<T, L: SortLess<T>> UpToLess<T, L> as SortPivotPred<T> {
    spec fn holds(x: &T, piv: &T) bool {
        return !L::lt_spec(piv, x);
    }
    spec fn pure() bool {
        return L::ordered();
    }
    @always_inline
    pub fn test(self: UpToLess<T, L>, x: &T, piv: &T) bool {
        return !self.less.lt(piv, x);
    }
}

@opaque
spec fn seq_eq_outside<T>(a: Seq<T>, b: Seq<T>, lo: int, hi: int) bool {
    return a.len() == b.len() && 0 <= lo && lo <= hi && hi <= a.len() && forall k in 0..lo { a[k] == b[k] } && forall k in hi..a.len() as int {
        a[k] == b[k]
    };
}

lemma seq_eq_outside_refl<T>(s: Seq<T>, lo: int, hi: int)
    requires 0 <= lo && lo <= hi && hi <= s.len()
    ensures seq_eq_outside(s, s, lo, hi)
{}

lemma seq_eq_outside_trans<T>(a: Seq<T>, b: Seq<T>, c: Seq<T>, lo: int, hi: int)
    requires seq_eq_outside(a, b, lo, hi) && seq_eq_outside(b, c, lo, hi)
    ensures seq_eq_outside(a, c, lo, hi)
{}

lemma seq_eq_outside_widen<T>(a: Seq<T>, b: Seq<T>, lo1: int, hi1: int, lo2: int, hi2: int)
    requires seq_eq_outside(a, b, lo1, hi1) && 0 <= lo2 && lo2 <= lo1 && hi1 <= hi2 && hi2 <= a.len()
    ensures seq_eq_outside(a, b, lo2, hi2)
{}

lemma seq_eq_outside_at<T>(a: Seq<T>, b: Seq<T>, lo: int, hi: int, k: int)
    requires seq_eq_outside(a, b, lo, hi) && 0 <= k && k < a.len() && (k < lo || k >= hi)
    ensures a[k] == b[k]
{}

lemma seq_eq_outside_swap<T>(a: Seq<T>, b: Seq<T>, lo: int, hi: int, i: int, j: int)
    requires 0 <= lo && lo <= i && i < hi && lo <= j && j < hi && hi <= a.len()
    requires b == a.update(i, a[j]).update(j, a[i])
    ensures seq_eq_outside(b, a, lo, hi)
{}

lemma seq_eq_outside_update<T>(a: Seq<T>, b: Seq<T>, lo: int, hi: int, i: int, x: T)
    requires 0 <= lo && lo <= i && i < hi && hi <= a.len()
    requires seq_eq_outside(a, b, lo, hi)
    ensures seq_eq_outside(a.update(i, x), b, lo, hi)
{}

lemma seq_eq_outside_perm_sub<T>(a: Seq<T>, b: Seq<T>, lo: int, hi: int)
    requires seq_perm(a, b) && seq_eq_outside(a, b, lo, hi)
    ensures seq_perm(a.subrange(lo, hi), b.subrange(lo, hi))
{
    assert a.take(lo) == b.take(lo) by {
        assert a.take(lo).len() == b.take(lo).len() by {};
        assert forall k in 0..lo { a.take(lo)[k] == b.take(lo)[k] } by {};
    };
    let n = a.len() - hi;
    let mut q: int = 0;
    while q < n
        invariant 0 <= q && q <= n
        invariant forall k in 0..q { a.skip(hi)[k] == b.skip(hi)[k] }
        decreases n - q
    {
        assert a.skip(hi)[q] == a[hi + q] && b.skip(hi)[q] == b[hi + q] by {};
        q += 1;
    }
    assert a.skip(hi) == b.skip(hi) by {
        assert a.skip(hi).len() == b.skip(hi).len() by {};
    };
    seq_perm_subrange(a, b, lo, hi);
}

@opaque
spec fn seq_sorted_range<T, L: SortLess<T>>(s: Seq<T>, lo: int, hi: int) bool {
    return 0 <= lo && lo <= hi && hi <= s.len() && forall i in lo..hi - 1 { !L::lt_spec(&s[i + 1], &s[i]) };
}

@opaque
spec fn range_le<T, L: SortLess<T>>(s: Seq<T>, a0: int, a1: int, b0: int, b1: int) bool {
    return 0 <= a0 && a0 <= a1 && a1 <= s.len() && 0 <= b0 && b0 <= b1 && b1 <= s.len() && forall a in a0..a1 {
        forall b in b0..b1 { !L::lt_spec(&s[b], &s[a]) }
    };
}

@opaque
spec fn elem_le_range<T, L: SortLess<T>>(s: Seq<T>, p: int, lo: int, hi: int) bool {
    return 0 <= p && p < s.len() && 0 <= lo && lo <= hi && hi <= s.len() && forall q in lo..hi {
        !L::lt_spec(&s[q], &s[p])
    };
}

@opaque
spec fn range_lt_elem<T, L: SortLess<T>>(s: Seq<T>, lo: int, hi: int, p: int) bool {
    return 0 <= p && p < s.len() && 0 <= lo && lo <= hi && hi <= s.len() && forall q in lo..hi {
        L::lt_spec(&s[q], &s[p])
    };
}

@opaque
spec fn seq_partitioned_range<T, L: SortLess<T>>(s: Seq<T>, lo: int, k: int, hi: int) bool {
    return 0 <= lo && lo <= k && k < hi && hi <= s.len() && forall a in lo..k { !L::lt_spec(&s[k], &s[a]) } && forall b in k + 1..hi {
        !L::lt_spec(&s[b], &s[k])
    };
}

lemma seq_sorted_range_small<T, L: SortLess<T>>(s: Seq<T>, lo: int, hi: int)
    requires 0 <= lo && lo <= hi && hi <= s.len() && hi - lo <= 1
    ensures seq_sorted_range::<T, L>(s, lo, hi)
{}

lemma seq_sorted_range_step<T, L: SortLess<T>>(s: Seq<T>, lo: int, i: int)
    requires seq_sorted_range::<T, L>(s, lo, i) && lo < i && i < s.len() && !L::lt_spec(&s[i], &s[i - 1])
    ensures seq_sorted_range::<T, L>(s, lo, i + 1)
{}

lemma seq_sorted_range_pair<T, L: SortLess<T>>(less: L, s: Seq<T>, lo: int, hi: int, i: int, j: int)
    requires L::ordered() && seq_sorted_range::<T, L>(s, lo, hi) && lo <= i && i <= j && j < hi
    ensures !L::lt_spec(&s[j], &s[i])
    decreases j - i
{
    if i == j {
        less.lt_irrefl(&s[i]);
    } else {
        seq_sorted_range_pair::<T, L>(less, s, lo, hi, i, j - 1);
        less.lt_neg_trans(&s[j], &s[j - 1], &s[i]);
    }
}

lemma seq_sorted_range_disjoint<T, L: SortLess<T>>(a: Seq<T>, b: Seq<T>, mlo: int, mhi: int, slo: int, shi: int)
    requires seq_eq_outside(a, b, mlo, mhi) && seq_sorted_range::<T, L>(b, slo, shi)
    requires shi <= mlo || mhi <= slo
    ensures seq_sorted_range::<T, L>(a, slo, shi)
{
    let mut i = slo;
    while i < shi - 1
        invariant slo <= i && (shi - 1 < slo || i <= shi - 1)
        invariant forall q in slo..i { !L::lt_spec(&a[q + 1], &a[q]) }
        decreases shi - i
    {
        seq_eq_outside_at(a, b, mlo, mhi, i);
        seq_eq_outside_at(a, b, mlo, mhi, i + 1);
        i += 1;
    }
}

lemma seq_sorted_range_to_ord<T: Ord>(s: Seq<T>)
    requires seq_sorted_range::<T, OrdLess<T>>(s, 0, s.len())
    ensures seq_sorted(s)
{}

lemma seq_sorted_range_eq_ord<T: Ord>(s: Seq<T>)
    ensures seq_sorted_range::<T, OrdLess<T>>(s, 0, s.len()) == seq_sorted(s)
{}

lemma seq_sorted_range_from_adj<T: Ord>(s: Seq<T>, lo: int, hi: int)
    requires 0 <= lo && lo <= hi && hi <= s.len()
    requires forall q in lo..hi - 1 { !T::less(&s[q + 1], &s[q]) }
    ensures seq_sorted_range::<T, OrdLess<T>>(s, lo, hi)
{}

lemma seq_sorted_range_not_at<T: Ord>(s: Seq<T>, lo: int, hi: int, idx: int)
    requires 0 <= lo && lo <= idx && idx + 1 < hi && hi <= s.len() && T::less(&s[idx + 1], &s[idx])
    ensures !seq_sorted_range::<T, OrdLess<T>>(s, lo, hi)
{}

lemma seq_partitioned_ord<T: Ord>(s: Seq<T>, k: int)
    requires seq_partitioned_range::<T, OrdLess<T>>(s, 0, k, s.len())
    ensures forall a in 0..k { !T::less(&s[k], &s[a]) }
    ensures forall b in k + 1..s.len() as int { !T::less(&s[b], &s[k]) }
{}

lemma seq_sorted_range_from_less<T, L: SortLess<T>>(s: Seq<T>, lo: int, hi: int)
    requires 0 <= lo && lo <= hi && hi <= s.len() && seq_sorted_less::<T, L>(s.subrange(lo, hi))
    ensures seq_sorted_range::<T, L>(s, lo, hi)
{
    let sub = s.subrange(lo, hi);
    let mut i = lo;
    while i < hi - 1
        invariant lo <= i && (hi - 1 < lo || i <= hi - 1)
        invariant forall q in lo..i { !L::lt_spec(&s[q + 1], &s[q]) }
        decreases hi - i
    {
        assert sub[i - lo] == s[i] && sub[i - lo + 1] == s[i + 1] by {};
        i += 1;
    }
}

lemma seq_eq_outside_from_take_skip<T>(a: Seq<T>, b: Seq<T>, lo: int, hi: int)
    requires a.len() == b.len() && 0 <= lo && lo <= hi && hi <= a.len()
    requires a.take(lo) == b.take(lo) && a.skip(hi) == b.skip(hi)
    ensures seq_eq_outside(a, b, lo, hi)
{
    let mut k: int = 0;
    while k < lo
        invariant 0 <= k && k <= lo
        invariant forall q in 0..k { a[q] == b[q] }
        decreases lo - k
    {
        assert a.take(lo)[k] == a[k] && b.take(lo)[k] == b[k] by {};
        k += 1;
    }
    let mut m = hi;
    while m < a.len() as int
        invariant hi <= m && m <= a.len()
        invariant forall q in hi..m { a[q] == b[q] }
        decreases a.len() as int - m
    {
        assert a.skip(hi)[m - hi] == a[m] && b.skip(hi)[m - hi] == b[m] by {};
        m += 1;
    }
}

lemma seq_sorted_range_sub<T, L: SortLess<T>>(s: Seq<T>, lo1: int, hi1: int, lo2: int, hi2: int)
    requires seq_sorted_range::<T, L>(s, lo1, hi1) && lo1 <= lo2 && lo2 <= hi2 && hi2 <= hi1
    ensures seq_sorted_range::<T, L>(s, lo2, hi2)
{}

lemma seq_sorted_range_join_le<T, L: SortLess<T>>(s: Seq<T>, lo: int, mid: int, hi: int)
    requires seq_sorted_range::<T, L>(s, lo, mid) && seq_sorted_range::<T, L>(s, mid, hi)
    requires range_le::<T, L>(s, lo, mid, mid, hi)
    ensures seq_sorted_range::<T, L>(s, lo, hi)
{}

lemma range_le_empty<T, L: SortLess<T>>(s: Seq<T>, a0: int, a1: int, b0: int, b1: int)
    requires 0 <= a0 && a0 <= a1 && a1 <= s.len() && 0 <= b0 && b0 <= b1 && b1 <= s.len()
    requires a0 == a1 || b0 == b1
    ensures range_le::<T, L>(s, a0, a1, b0, b1)
{}

lemma range_le_sub<T, L: SortLess<T>>(s: Seq<T>, a0: int, a1: int, b0: int, b1: int, c0: int, c1: int, d0: int, d1: int)
    requires range_le::<T, L>(s, a0, a1, b0, b1)
    requires a0 <= c0 && c0 <= c1 && c1 <= a1 && b0 <= d0 && d0 <= d1 && d1 <= b1
    ensures range_le::<T, L>(s, c0, c1, d0, d1)
{}

lemma range_le_join_left<T, L: SortLess<T>>(s: Seq<T>, a0: int, a1: int, a2: int, b0: int, b1: int)
    requires range_le::<T, L>(s, a0, a1, b0, b1) && range_le::<T, L>(s, a1, a2, b0, b1)
    ensures range_le::<T, L>(s, a0, a2, b0, b1)
{}

lemma range_le_join_right<T, L: SortLess<T>>(s: Seq<T>, a0: int, a1: int, b0: int, b1: int, b2: int)
    requires range_le::<T, L>(s, a0, a1, b0, b1) && range_le::<T, L>(s, a0, a1, b1, b2)
    ensures range_le::<T, L>(s, a0, a1, b0, b2)
{}

lemma seq_perm_sub_has<T>(a: Seq<T>, b: Seq<T>, lo: int, hi: int, idx: int)
    requires 0 <= lo && lo <= idx && idx < hi && hi <= a.len() && b.len() == a.len()
    requires seq_perm(a.subrange(lo, hi), b.subrange(lo, hi))
    ensures exists k in lo..hi { b[k] == a[idx] }
{
    let asub = a.subrange(lo, hi);
    let bsub = b.subrange(lo, hi);
    assert asub[idx - lo] == a[idx] by {};
    seq_perm_has(asub, bsub, idx - lo);
    assert forall q in 0..bsub.len() as int { bsub[q] == b[lo + q] } by {};
}

lemma range_le_from_piv<T, L: SortLess<T>>(less: L, s: Seq<T>, lo: int, mid: int, hi: int)
    requires L::ordered() && 0 <= lo && lo <= mid && mid < hi && hi <= s.len()
    requires range_lt_elem::<T, L>(s, lo, mid, mid) && elem_le_range::<T, L>(s, mid, mid + 1, hi)
    ensures range_le::<T, L>(s, lo, mid, mid, hi) && range_le::<T, L>(s, lo, mid + 1, mid + 1, hi)
{
    let mut a = lo;
    while a < mid
        invariant lo <= a && a <= mid
        invariant forall x in lo..a { forall y in mid..hi { !L::lt_spec(&s[y], &s[x]) } }
        decreases mid - a
    {
        let mut b = mid;
        while b < hi
            invariant mid <= b && b <= hi
            invariant forall y in mid..b { !L::lt_spec(&s[y], &s[a]) }
            decreases hi - b
        {
            if b == mid {
                less.lt_irrefl(&s[a]);
                if L::lt_spec(&s[mid], &s[a]) {
                    less.lt_trans(&s[a], &s[mid], &s[a]);
                }
            } else {
                if L::lt_spec(&s[b], &s[a]) {
                    less.lt_trans(&s[b], &s[a], &s[mid]);
                }
            }
            b += 1;
        }
        a += 1;
    }
    let mut b = mid + 1;
    while b < hi
        invariant mid + 1 <= b && b <= hi
        invariant forall y in mid + 1..b { !L::lt_spec(&s[y], &s[mid]) }
        decreases hi - b
    {
        b += 1;
    }
}

lemma range_le_perm_left<T, L: SortLess<T>>(a: Seq<T>, b: Seq<T>, lo: int, hi: int, a0: int, a1: int, b0: int, b1: int)
    requires seq_perm(a, b) && seq_eq_outside(a, b, lo, hi)
    requires range_le::<T, L>(b, a0, a1, b0, b1)
    requires a0 <= lo && hi <= a1 && (hi <= b0 || b1 <= lo)
    ensures range_le::<T, L>(a, a0, a1, b0, b1)
{
    seq_eq_outside_perm_sub(a, b, lo, hi);
    let asub = a.subrange(lo, hi);
    let bsub = b.subrange(lo, hi);
    let mut i = a0;
    while i < a1
        invariant a0 <= i && i <= a1
        invariant forall x in a0..i { forall y in b0..b1 { !L::lt_spec(&a[y], &a[x]) } }
        decreases a1 - i
    {
        let mut j = b0;
        while j < b1
            invariant b0 <= j && j <= b1
            invariant forall y in b0..j { !L::lt_spec(&a[y], &a[i]) }
            decreases b1 - j
        {
            seq_eq_outside_at(a, b, lo, hi, j);
            if i < lo || i >= hi {
                seq_eq_outside_at(a, b, lo, hi, i);
            } else {
                assert asub[i - lo] == a[i] by {};
                seq_perm_has(asub, bsub, i - lo);
                assert exists q in 0..bsub.len() as int { bsub[q] == asub[i - lo] } by {};
                let mut k: int = 0;
                while k < hi - lo
                    invariant 0 <= k && k <= hi - lo
                    invariant forall q in 0..k { bsub[q] != a[i] || !L::lt_spec(&a[j], &a[i]) }
                    decreases hi - lo - k
                {
                    assert bsub[k] == b[lo + k] by {};
                    k += 1;
                }
            }
            j += 1;
        }
        i += 1;
    }
}

lemma range_le_perm_right<T, L: SortLess<T>>(a: Seq<T>, b: Seq<T>, lo: int, hi: int, a0: int, a1: int, b0: int, b1: int)
    requires seq_perm(a, b) && seq_eq_outside(a, b, lo, hi)
    requires range_le::<T, L>(b, a0, a1, b0, b1)
    requires b0 <= lo && hi <= b1 && (hi <= a0 || a1 <= lo)
    ensures range_le::<T, L>(a, a0, a1, b0, b1)
{
    seq_eq_outside_perm_sub(a, b, lo, hi);
    let asub = a.subrange(lo, hi);
    let bsub = b.subrange(lo, hi);
    let mut i = a0;
    while i < a1
        invariant a0 <= i && i <= a1
        invariant forall x in a0..i { forall y in b0..b1 { !L::lt_spec(&a[y], &a[x]) } }
        decreases a1 - i
    {
        seq_eq_outside_at(a, b, lo, hi, i);
        let mut j = b0;
        while j < b1
            invariant b0 <= j && j <= b1
            invariant forall y in b0..j { !L::lt_spec(&a[y], &a[i]) }
            decreases b1 - j
        {
            if j < lo || j >= hi {
                seq_eq_outside_at(a, b, lo, hi, j);
            } else {
                assert asub[j - lo] == a[j] by {};
                seq_perm_has(asub, bsub, j - lo);
                assert exists q in 0..bsub.len() as int { bsub[q] == asub[j - lo] } by {};
                let mut k: int = 0;
                while k < hi - lo
                    invariant 0 <= k && k <= hi - lo
                    invariant forall q in 0..k { bsub[q] != a[j] || !L::lt_spec(&a[j], &a[i]) }
                    decreases hi - lo - k
                {
                    assert bsub[k] == b[lo + k] by {};
                    k += 1;
                }
            }
            j += 1;
        }
        i += 1;
    }
}

lemma elem_le_range_perm<T, L: SortLess<T>>(a: Seq<T>, b: Seq<T>, p: int, lo: int, hi: int)
    requires seq_perm(a, b) && seq_eq_outside(a, b, lo, hi)
    requires elem_le_range::<T, L>(b, p, lo, hi) && (p < lo || p >= hi)
    ensures elem_le_range::<T, L>(a, p, lo, hi)
{
    seq_eq_outside_at(a, b, lo, hi, p);
    seq_eq_outside_perm_sub(a, b, lo, hi);
    let asub = a.subrange(lo, hi);
    let bsub = b.subrange(lo, hi);
    let mut i = lo;
    while i < hi
        invariant lo <= i && i <= hi
        invariant forall q in lo..i { !L::lt_spec(&a[q], &a[p]) }
        decreases hi - i
    {
        assert asub[i - lo] == a[i] by {};
        seq_perm_has(asub, bsub, i - lo);
        assert exists q in 0..bsub.len() as int { bsub[q] == asub[i - lo] } by {};
        let mut k: int = 0;
        while k < hi - lo
            invariant 0 <= k && k <= hi - lo
            invariant forall q in 0..k { bsub[q] != a[i] || !L::lt_spec(&a[i], &a[p]) }
            decreases hi - lo - k
        {
            assert bsub[k] == b[lo + k] by {};
            k += 1;
        }
        i += 1;
    }
}

lemma range_lt_elem_perm<T, L: SortLess<T>>(a: Seq<T>, b: Seq<T>, lo: int, hi: int, p: int)
    requires seq_perm(a, b) && seq_eq_outside(a, b, lo, hi)
    requires range_lt_elem::<T, L>(b, lo, hi, p) && (p < lo || p >= hi)
    ensures range_lt_elem::<T, L>(a, lo, hi, p)
{
    seq_eq_outside_at(a, b, lo, hi, p);
    seq_eq_outside_perm_sub(a, b, lo, hi);
    let asub = a.subrange(lo, hi);
    let bsub = b.subrange(lo, hi);
    let mut i = lo;
    while i < hi
        invariant lo <= i && i <= hi
        invariant forall q in lo..i { L::lt_spec(&a[q], &a[p]) }
        decreases hi - i
    {
        assert asub[i - lo] == a[i] by {};
        seq_perm_has(asub, bsub, i - lo);
        assert exists q in 0..bsub.len() as int { bsub[q] == asub[i - lo] } by {};
        let mut k: int = 0;
        while k < hi - lo
            invariant 0 <= k && k <= hi - lo
            invariant forall q in 0..k { bsub[q] != a[i] || L::lt_spec(&a[i], &a[p]) }
            decreases hi - lo - k
        {
            assert bsub[k] == b[lo + k] by {};
            k += 1;
        }
        i += 1;
    }
}

lemma equal_prefix_equiv<T, L: SortLess<T>>(less: L, s: Seq<T>, p: int, lo: int, lo2: int, hi: int)
    requires L::ordered() && 0 <= p && p < lo && lo < lo2 && lo2 <= hi && hi <= s.len()
    requires elem_le_range::<T, L>(s, p, lo, hi) && !L::lt_spec(&s[p], &s[lo])
    requires forall q in lo..lo2 { !L::lt_spec(&s[lo], &s[q]) }
    ensures forall x in lo..lo2 { !L::lt_spec(&s[x], &s[lo]) && !L::lt_spec(&s[lo], &s[x]) }
{
    let mut i = lo;
    while i < lo2
        invariant lo <= i && i <= lo2
        invariant forall x in lo..i { !L::lt_spec(&s[x], &s[lo]) && !L::lt_spec(&s[lo], &s[x]) }
        decreases lo2 - i
    {
        less.lt_neg_trans(&s[i], &s[p], &s[lo]);
        i += 1;
    }
}

lemma equal_prefix_sorted<T, L: SortLess<T>>(less: L, s: Seq<T>, lo: int, lo2: int)
    requires L::ordered() && 0 <= lo && lo < lo2 && lo2 <= s.len()
    requires forall x in lo..lo2 { !L::lt_spec(&s[x], &s[lo]) && !L::lt_spec(&s[lo], &s[x]) }
    ensures seq_sorted_range::<T, L>(s, lo, lo2)
{
    let mut i2 = lo;
    while i2 < lo2 - 1
        invariant lo <= i2 && i2 <= lo2 - 1
        invariant forall q in lo..i2 { !L::lt_spec(&s[q + 1], &s[q]) }
        decreases lo2 - 1 - i2
    {
        less.lt_neg_trans(&s[i2 + 1], &s[lo], &s[i2]);
        i2 += 1;
    }
}

lemma equal_prefix_lt_trans<T, L: SortLess<T>>(less: L, a: &T, b: &T, c: &T)
    requires L::ordered() && !L::lt_spec(a, b) && !L::lt_spec(b, a) && L::lt_spec(b, c)
    ensures !L::lt_spec(c, a)
{
    if L::lt_spec(c, a) {
        less.lt_neg_trans(a, b, c);
        less.lt_trans(b, c, a);
    }
}

lemma equal_prefix_range_le<T, L: SortLess<T>>(less: L, s: Seq<T>, lo: int, lo2: int, hi: int)
    requires L::ordered() && 0 <= lo && lo < lo2 && lo2 <= hi && hi <= s.len()
    requires forall x in lo..lo2 { !L::lt_spec(&s[x], &s[lo]) && !L::lt_spec(&s[lo], &s[x]) }
    requires forall q in lo2..hi { L::lt_spec(&s[lo], &s[q]) }
    ensures range_le::<T, L>(s, lo, lo2, lo2, hi)
{
    let mut a = lo;
    while a < lo2
        invariant lo <= a && a <= lo2
        invariant forall x in lo..a { forall y in lo2..hi { !L::lt_spec(&s[y], &s[x]) } }
        decreases lo2 - a
    {
        let mut b = lo2;
        while b < hi
            invariant lo2 <= b && b <= hi
            invariant forall y in lo2..b { !L::lt_spec(&s[y], &s[a]) }
            decreases hi - b
        {
            equal_prefix_lt_trans::<T, L>(less, &s[a], &s[lo], &s[b]);
            b += 1;
        }
        a += 1;
    }
}

lemma equal_prefix_part_at<T, L: SortLess<T>>(less: L, s: Seq<T>, lo: int, k: int, lo2: int, hi: int)
    requires L::ordered() && 0 <= lo && lo <= k && k < lo2 && lo2 <= hi && hi <= s.len()
    requires forall x in lo..lo2 { !L::lt_spec(&s[x], &s[lo]) && !L::lt_spec(&s[lo], &s[x]) }
    requires range_le::<T, L>(s, lo, lo2, lo2, hi)
    ensures seq_partitioned_range::<T, L>(s, lo, k, hi)
{
    let mut x = lo;
    while x < k
        invariant lo <= x && x <= k
        invariant forall q in lo..x { !L::lt_spec(&s[k], &s[q]) }
        decreases k - x
    {
        less.lt_neg_trans(&s[k], &s[lo], &s[x]);
        x += 1;
    }
    let mut y = k + 1;
    while y < lo2
        invariant k + 1 <= y && y <= lo2
        invariant forall q in k + 1..y { !L::lt_spec(&s[q], &s[k]) }
        decreases lo2 - y
    {
        less.lt_neg_trans(&s[y], &s[lo], &s[k]);
        y += 1;
    }
}

lemma equal_prefix_facts<T, L: SortLess<T>>(less: L, s: Seq<T>, p: int, lo: int, lo2: int, hi: int)
    requires L::ordered() && 0 <= p && p < lo && lo < lo2 && lo2 <= hi && hi <= s.len()
    requires elem_le_range::<T, L>(s, p, lo, hi)
    requires !L::lt_spec(&s[p], &s[lo])
    requires forall q in lo..lo2 { !L::lt_spec(&s[lo], &s[q]) }
    requires forall q in lo2..hi { L::lt_spec(&s[lo], &s[q]) }
    ensures seq_sorted_range::<T, L>(s, lo, lo2)
    ensures range_le::<T, L>(s, lo, lo2, lo2, hi)
    ensures elem_le_range::<T, L>(s, p, lo2, hi)
    ensures forall k in lo..lo2 { seq_partitioned_range::<T, L>(s, lo, k, hi) }
{
    equal_prefix_equiv::<T, L>(less, s, p, lo, lo2, hi);
    equal_prefix_sorted::<T, L>(less, s, lo, lo2);
    equal_prefix_range_le::<T, L>(less, s, lo, lo2, hi);
    let mut k = lo;
    while k < lo2
        invariant lo <= k && k <= lo2
        invariant forall c in lo..k { seq_partitioned_range::<T, L>(s, lo, c, hi) }
        decreases lo2 - k
    {
        equal_prefix_part_at::<T, L>(less, s, lo, k, lo2, hi);
        k += 1;
    }
}

lemma partitioned_from_sorted<T, L: SortLess<T>>(less: L, s: Seq<T>, lo: int, k: int, hi: int)
    requires L::ordered() && seq_sorted_range::<T, L>(s, lo, hi) && lo <= k && k < hi
    ensures seq_partitioned_range::<T, L>(s, lo, k, hi)
{
    let mut a = lo;
    while a < k
        invariant lo <= a && a <= k
        invariant forall q in lo..a { !L::lt_spec(&s[k], &s[q]) }
        decreases k - a
    {
        seq_sorted_range_pair::<T, L>(less, s, lo, hi, a, k);
        a += 1;
    }
    let mut b = k + 1;
    while b < hi
        invariant k + 1 <= b && b <= hi
        invariant forall q in k + 1..b { !L::lt_spec(&s[q], &s[k]) }
        decreases hi - b
    {
        seq_sorted_range_pair::<T, L>(less, s, lo, hi, k, b);
        b += 1;
    }
}

lemma partitioned_from_piv<T, L: SortLess<T>>(less: L, s: Seq<T>, lo: int, mid: int, hi: int)
    requires L::ordered() && 0 <= lo && lo <= mid && mid < hi && hi <= s.len()
    requires range_lt_elem::<T, L>(s, lo, mid, mid) && elem_le_range::<T, L>(s, mid, mid + 1, hi)
    ensures seq_partitioned_range::<T, L>(s, lo, mid, hi)
{
    let mut a = lo;
    while a < mid
        invariant lo <= a && a <= mid
        invariant forall q in lo..a { !L::lt_spec(&s[mid], &s[q]) }
        decreases mid - a
    {
        less.lt_irrefl(&s[a]);
        if L::lt_spec(&s[mid], &s[a]) {
            less.lt_trans(&s[a], &s[mid], &s[a]);
        }
        a += 1;
    }
}

lemma partitioned_widen<T, L: SortLess<T>>(s: Seq<T>, lo0: int, lo: int, k: int, hi: int, hi0: int)
    requires 0 <= lo0 && lo0 <= lo && lo <= k && k < hi && hi <= hi0 && hi0 <= s.len()
    requires range_le::<T, L>(s, lo0, lo, lo, hi) && range_le::<T, L>(s, lo, hi, hi, hi0)
    requires seq_partitioned_range::<T, L>(s, lo, k, hi)
    ensures seq_partitioned_range::<T, L>(s, lo0, k, hi0)
{}

interface SortPred<T>: Copy {
    fn test(self: Self, x: &T) bool;
}

// `SlicePred<T>` adapter wrapping a user `fn(&T) bool` closure for partition-point / search routines.
struct FnPred<P> {
    pub f: P,
}

extend<T, P: fn(&T) bool> FnPred<P> as SortPred<T> {
    @always_inline
    pub fn test(self: FnPred<P>, x: &T) bool {
        return self.f(x);
    }
}

interface SortProbe<T>: Copy {
    fn probe(self: Self, e: &T) i32;
}

// `SliceProbe<T>` adapter wrapping a user `fn(&T) Ordering` comparator for `binary_search_by`.
struct FnProbe<F> {
    pub f: F,
}

extend<T, F: fn(&T) i32> FnProbe<F> as SortProbe<T> {
    @always_inline
    pub fn probe(self: FnProbe<F>, e: &T) i32 {
        return self.f(e);
    }
}

// `SliceProbe<T>` adapter comparing extracted key `f(x)` against borrowed target `*key` for `binary_search_by_key`.
struct KeyProbe<K, F> {
    pub key: *const K,
    pub f: F,
}

extend<T, K: Ord, F: fn(&T) K> KeyProbe<K, F> as SortProbe<T> {
    @always_inline
    pub fn probe(self: KeyProbe<K, F>, e: &T) i32 {
        return self.f(e).cmp(&unsafe self.key[0]);
    }
}

interface SortSame<T>: Copy {
    fn same(self: Self, earlier: &T, later: &T) bool;
}

// `SliceSame<T>` adapter wrapping a user equivalence predicate `fn(&T, &T) bool` for dedup/chunking.
struct FnSame<F> {
    pub f: F,
}

extend<T, F: fn(&T, &T) bool> FnSame<F> as SortSame<T> {
    @always_inline
    pub fn same(self: FnSame<F>, earlier: &T, later: &T) bool {
        return self.f(earlier, later);
    }
}

// `SliceSame<T>` adapter testing equality of projected keys `f(a) == f(b)` for key-based dedup/chunking.
struct KeySame<K, F> {
    pub f: F,
}

extend<T, K: Eq, F: fn(&T) K> KeySame<K, F> as SortSame<T> {
    @always_inline
    pub fn same(self: KeySame<K, F>, earlier: &T, later: &T) bool {
        return self.f(earlier) == self.f(later);
    }
}

const fn slice_swap<T>(v: []mut T, i: usize, j: usize)
    requires i < v.len() && j < v.len()
    ensures v.view() == old(v.view()).update(i as int, old(v.view())[j as int]).update(
        j as int,
        old(v.view())[i as int],
    )
    ensures seq_perm(v.view(), old(v.view()))
    panics if false
{
    ghost let s0 = v.view();
    unsafe {
        let t = v.ptr[i];
        v.ptr[i] = v.ptr[j];
        v.ptr[j] = t;
    }
    seq_perm_swap(s0, i as int, j as int);
}

const fn seq_reverse_slice<T>(v: []mut T, lo: usize, hi: usize)
    requires lo <= hi && hi <= v.len()
    ensures v.view().len() == old(v.view()).len()
    ensures v.view().take(lo as int) == old(v.view()).take(lo as int)
    ensures v.view().skip(hi as int) == old(v.view()).skip(hi as int)
    ensures forall k in lo as int..hi as int { v.view()[k] == old(v.view())[lo as int + hi as int - 1 - k] }
    ensures seq_perm(v.view(), old(v.view()))
    panics if false
{
    seq_perm_refl(v.view());
    if hi - lo < 2 {
        return;
    }
    ghost let s0 = v.view();
    let mut i = lo;
    let mut j = hi - 1;
    while i < j
        invariant lo <= i && i as int <= j as int + 1 && j < hi
        invariant i as int + j as int == lo as int + hi as int - 1
        invariant v.view().len() == s0.len()
        invariant v.view().take(lo as int) == s0.take(lo as int) && v.view().skip(hi as int) == s0.skip(hi as int)
        invariant forall k in lo as int..i as int { v.view()[k] == s0[lo as int + hi as int - 1 - k] }
        invariant forall k in j as int + 1..hi as int { v.view()[k] == s0[lo as int + hi as int - 1 - k] }
        invariant forall k in i as int..j as int + 1 { v.view()[k] == s0[k] }
        invariant seq_perm(v.view(), s0)
        decreases j as int + 1 - i as int
    {
        ghost let sb = v.view();
        slice_swap(v, i, j);
        seq_perm_trans(v.view(), sb, s0);
        i += 1;
        j -= 1;
    }
}

lemma perm_eq_step_cf<T>(s: Seq<T>, sb: Seq<T>, s0: Seq<T>, lo1: int, hi1: int, lo0: int, hi0: int)
    requires 0 <= lo0 && lo0 <= lo1 && lo1 <= hi1 && hi1 <= hi0 && hi0 <= s0.len()
    requires cell_free::<T>() ==> seq_perm(s, sb) && seq_perm(sb, s0)
    requires cell_free::<T>() ==> seq_eq_outside(s, sb, lo1, hi1) && seq_eq_outside(sb, s0, lo0, hi0)
    ensures cell_free::<T>() ==> seq_perm(s, s0) && seq_eq_outside(s, s0, lo0, hi0)
{
    if cell_free::<T>() {
        seq_perm_trans(s, sb, s0);
        seq_eq_outside_widen(s, sb, lo1, hi1, lo0, hi0);
        seq_eq_outside_trans(s, sb, s0, lo0, hi0);
    }
}

lemma swap_eq_step_cf<T>(s: Seq<T>, sb: Seq<T>, s0: Seq<T>, lo: int, hi: int, i: int, j: int)
    requires 0 <= lo && lo <= i && i < hi && lo <= j && j < hi && hi <= s0.len()
    requires cell_free::<T>() ==> s == sb.update(i, sb[j]).update(j, sb[i])
    requires cell_free::<T>() ==> seq_perm(s, sb) && seq_perm(sb, s0)
    requires cell_free::<T>() ==> seq_eq_outside(sb, s0, lo, hi)
    ensures cell_free::<T>() ==> seq_perm(s, s0) && seq_eq_outside(s, s0, lo, hi)
{
    if cell_free::<T>() {
        seq_perm_trans(s, sb, s0);
        seq_eq_outside_swap(sb, s, lo, hi, i, j);
        seq_eq_outside_trans(s, sb, s0, lo, hi);
    }
}

lemma swap_eq_outside_cf<T>(a: Seq<T>, b: Seq<T>, lo: int, hi: int, i: int, j: int)
    requires 0 <= lo && lo <= i && i < hi && lo <= j && j < hi && hi <= a.len()
    requires cell_free::<T>() ==> b == a.update(i, a[j]).update(j, a[i])
    ensures cell_free::<T>() ==> seq_eq_outside(b, a, lo, hi)
{
    if cell_free::<T>() {
        seq_eq_outside_swap(a, b, lo, hi, i, j);
    }
}

lemma eq_outside_at_cf<T>(a: Seq<T>, b: Seq<T>, lo: int, hi: int, k: int)
    requires cell_free::<T>() ==> seq_eq_outside(a, b, lo, hi) && 0 <= k && k < a.len() && (k < lo || k >= hi)
    ensures cell_free::<T>() ==> a[k] == b[k]
{
    if cell_free::<T>() {
        seq_eq_outside_at(a, b, lo, hi, k);
    }
}

lemma sorted_disjoint_cf<T, L: SortLess<T>>(a: Seq<T>, b: Seq<T>, mlo: int, mhi: int, slo: int, shi: int)
    requires shi <= mlo || mhi <= slo
    requires cell_free::<T>() && L::ordered() ==> seq_eq_outside(a, b, mlo, mhi) && seq_sorted_range::<T, L>(
        b,
        slo,
        shi,
    )
    ensures cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(a, slo, shi)
{
    if cell_free::<T>() && L::ordered() {
        seq_sorted_range_disjoint::<T, L>(a, b, mlo, mhi, slo, shi);
    }
}

lemma insert_tail_shift_cf<T>(sb: Seq<T>, s0: Seq<T>, tmp: T, lo: int, j: int, i: int)
    requires 0 <= lo && lo <= j && j < i && i < sb.len() && s0.len() == sb.len()
    requires cell_free::<T>() ==> seq_perm(sb.update(j + 1, tmp), s0)
    requires cell_free::<T>() ==> seq_eq_outside(sb.update(j + 1, tmp), s0, lo, i + 1)
    ensures cell_free::<T>() ==> seq_perm(sb.update(j + 1, sb[j]).update(j, tmp), s0)
    ensures cell_free::<T>() ==> seq_eq_outside(sb.update(j + 1, sb[j]).update(j, tmp), s0, lo, i + 1)
{
    if cell_free::<T>() {
        perm_swap_step_cf(sb, s0, tmp, j + 1, j);
        seq_eq_outside_update(sb.update(j + 1, tmp), s0, lo, i + 1, j + 1, sb[j]);
        assert sb.update(j + 1, tmp).update(j + 1, sb[j]) == sb.update(j + 1, sb[j]) by {
            assert forall k in 0..sb.len() as int {
                sb.update(j + 1, tmp).update(j + 1, sb[j])[k] == sb.update(j + 1, sb[j])[k]
            } by {};
        };
        seq_eq_outside_update(sb.update(j + 1, sb[j]), s0, lo, i + 1, j, tmp);
    }
}

lemma insert_head_shift_cf<T>(sb: Seq<T>, s0: Seq<T>, tmp: T, lo: int, j: int, hi: int)
    requires 0 <= lo && lo < j && j < hi && hi <= sb.len() && s0.len() == sb.len()
    requires cell_free::<T>() ==> seq_perm(sb.update(j - 1, tmp), s0)
    requires cell_free::<T>() ==> seq_eq_outside(sb.update(j - 1, tmp), s0, lo, hi)
    ensures cell_free::<T>() ==> seq_perm(sb.update(j - 1, sb[j]).update(j, tmp), s0)
    ensures cell_free::<T>() ==> seq_eq_outside(sb.update(j - 1, sb[j]).update(j, tmp), s0, lo, hi)
{
    if cell_free::<T>() {
        perm_swap_step_cf(sb, s0, tmp, j - 1, j);
        seq_eq_outside_update(sb.update(j - 1, tmp), s0, lo, hi, j - 1, sb[j]);
        assert sb.update(j - 1, tmp).update(j - 1, sb[j]) == sb.update(j - 1, sb[j]) by {
            assert forall k in 0..sb.len() as int {
                sb.update(j - 1, tmp).update(j - 1, sb[j])[k] == sb.update(j - 1, sb[j])[k]
            } by {};
        };
        seq_eq_outside_update(sb.update(j - 1, sb[j]), s0, lo, hi, j, tmp);
    }
}

lemma insert_tail_end_cf<T, L: SortLess<T>>(less: L, s0: Seq<T>, s1: Seq<T>, lo: int, j: int, i: int)
    requires 0 <= lo && lo <= j && j < i && i < s0.len() && s1.len() == s0.len()
    requires cell_free::<T>() ==> seq_perm(s1, s0) && seq_eq_outside(s1, s0, lo, i + 1)
    requires cell_free::<T>() && L::ordered() && seq_sorted_range::<T, L>(s0, lo, i) ==> forall q in lo..j {
        s1[q] == s0[q]
    } && s1[j] == s0[i] && forall q in j + 1..i + 1 { s1[q] == s0[q - 1] } && forall q in j..i {
        L::lt_spec(&s0[i], &s0[q])
    } && (j == lo || !L::lt_spec(&s1[j], &s1[j - 1]))
    ensures cell_free::<T>() && L::ordered() && seq_sorted_range::<T, L>(s0, lo, i) ==> seq_sorted_range::<T, L>(
        s1,
        lo,
        i + 1,
    ) && seq_stable_less::<T, L>(s1, s0)
{
    if cell_free::<T>() && L::ordered() && seq_sorted_range::<T, L>(s0, lo, i) {
        insert_tail_sorted::<T, L>(less, s0, s1, lo, j, i);
        seq_stable_less_insert_tail::<T, L>(less, s0, s1, lo, j, i);
    }
}

fn sort_insert_tail<T, L: SortLess<T>>(v: []mut T, lo: usize, i: usize, less: L)
    requires lo < i && i < v.len()
    ensures v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> seq_eq_outside(v.view(), old(v.view()), lo as int, i as int + 1)
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    ensures cell_free::<T>() && L::ordered() && seq_sorted_range::<T, L>(old(v.view()), lo as int, i as int) ==> seq_sorted_range::<
        T,
        L
    >(v.view(), lo as int, i as int + 1) && seq_stable_less::<T, L>(v.view(), old(v.view()))
    panics if true
{
    ghost let s0 = v.view();
    ghost let pre_sorted = L::ordered() && seq_sorted_range::<T, L>(s0, lo as int, i as int);
    seq_perm_refl(s0);
    seq_eq_outside_refl(s0, lo as int, i as int + 1);
    seq_stable_less_refl::<T, L>(s0);
    unsafe {
        if !less.lt(&v.ptr[i], &v.ptr[i - 1]) {
            assert cell_free::<T>() && pre_sorted ==> seq_sorted_range::<T, L>(v.view(), lo as int, i as int + 1) by {
                if cell_free::<T>() && pre_sorted {
                    seq_sorted_range_step::<T, L>(v.view(), lo as int, i as int);
                }
            };
            return;
        }
        let tmp = v.ptr[i];
        let mut j = i;
        ghost let sb0 = v.view();
        assert cell_free::<T>() ==> sb0.update(i as int, tmp) == s0 by {};
        v.ptr[j] = v.ptr[j - 1];
        j -= 1;
        insert_tail_shift_cf(sb0, s0, tmp, lo as int, j as int, i as int);
        while j > lo && less.lt(&tmp, &v.ptr[j - 1])
            invariant lo <= j && j < i && i < v.len()
            invariant v.view().len() == s0.len()
            invariant cell_free::<T>() ==> seq_eq_outside(v.view().update(j as int, tmp), s0, lo as int, i as int + 1)
            invariant cell_free::<T>() ==> seq_perm(v.view().update(j as int, tmp), s0)
            invariant cell_free::<T>() ==> forall q in lo as int..j as int { v.view()[q] == s0[q] }
            invariant cell_free::<T>() ==> forall q in j as int + 1..i as int + 1 { v.view()[q] == s0[q - 1] }
            invariant cell_free::<T>() && pre_sorted ==> forall q in j as int..i as int { L::lt_spec(&tmp, &s0[q]) }
            decreases j as int - lo as int
        {
            ghost let sb = v.view();
            v.ptr[j] = v.ptr[j - 1];
            j -= 1;
            insert_tail_shift_cf(sb, s0, tmp, lo as int, j as int, i as int);
        }
        ghost let sb_end = v.view();
        v.ptr[j] = tmp;
        assert cell_free::<T>() ==> v.view() == sb_end.update(j as int, tmp) by {};
        insert_tail_end_cf::<T, L>(less, s0, v.view(), lo as int, j as int, i as int);
    }
}

lemma insert_tail_sorted<T, L: SortLess<T>>(less: L, s0: Seq<T>, s1: Seq<T>, lo: int, j: int, i: int)
    requires L::ordered() && 0 <= lo && lo <= j && j < i && i < s0.len() && s1.len() == s0.len()
    requires seq_sorted_range::<T, L>(s0, lo, i)
    requires forall q in lo..j { s1[q] == s0[q] }
    requires forall q in j + 1..i + 1 { s1[q] == s0[q - 1] }
    requires L::lt_spec(&s1[j], &s1[j + 1])
    requires j == lo || !L::lt_spec(&s1[j], &s1[j - 1])
    ensures seq_sorted_range::<T, L>(s1, lo, i + 1)
{
    let mut q = lo;
    while q < i
        invariant lo <= q && q <= i
        invariant forall k in lo..q { !L::lt_spec(&s1[k + 1], &s1[k]) }
        decreases i - q
    {
        if q == j {
            less.lt_irrefl(&s1[j]);
            if L::lt_spec(&s1[j + 1], &s1[j]) {
                less.lt_trans(&s1[j], &s1[j + 1], &s1[j]);
            }
        } else if q > j {
            assert s1[q] == s0[q - 1] && s1[q + 1] == s0[q] by {};
        } else if q + 1 < j {
            assert s1[q] == s0[q] && s1[q + 1] == s0[q + 1] by {};
        }
        q += 1;
    }
}

fn sort_insert_head<T, L: SortLess<T>>(v: []mut T, lo: usize, hi: usize, less: L)
    requires lo <= hi && hi <= v.len()
    ensures v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    panics if true
{
    ghost let s0 = v.view();
    seq_perm_refl(s0);
    seq_eq_outside_refl(s0, lo as int, hi as int);
    unsafe {
        if hi - lo < 2 || !less.lt(&v.ptr[lo + 1], &v.ptr[lo]) {
            return;
        }
        let tmp = v.ptr[lo];
        ghost let sb0 = v.view();
        assert cell_free::<T>() ==> sb0.update(lo as int, tmp) == s0 by {};
        v.ptr[lo] = v.ptr[lo + 1];
        let mut j = lo + 1;
        insert_head_shift_cf(sb0, s0, tmp, lo as int, j as int, hi as int);
        while j + 1 < hi && less.lt(&v.ptr[j + 1], &tmp)
            invariant lo < j && j < hi && hi <= v.len()
            invariant v.view().len() == s0.len()
            invariant cell_free::<T>() ==> seq_eq_outside(v.view().update(j as int, tmp), s0, lo as int, hi as int)
            invariant cell_free::<T>() ==> seq_perm(v.view().update(j as int, tmp), s0)
            decreases hi as int - j as int
        {
            ghost let sb = v.view();
            v.ptr[j] = v.ptr[j + 1];
            j += 1;
            insert_head_shift_cf(sb, s0, tmp, lo as int, j as int, hi as int);
        }
        ghost let sb_end = v.view();
        v.ptr[j] = tmp;
        assert cell_free::<T>() ==> v.view() == sb_end.update(j as int, tmp) by {};
    }
}

fn sort_insertion<T, L: SortLess<T>>(v: []mut T, lo: usize, hi: usize, less: L)
    requires lo <= hi && hi <= v.len()
    ensures v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    ensures cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), lo as int, hi as int) && seq_stable_less::<
        T,
        L
    >(v.view(), old(v.view()))
    panics if true
{
    ghost let s0 = v.view();
    seq_perm_refl(s0);
    seq_eq_outside_refl(s0, lo as int, hi as int);
    seq_stable_less_refl::<T, L>(s0);
    if hi - lo < 2 {
        seq_sorted_range_small::<T, L>(s0, lo as int, hi as int);
        return;
    }
    let mut i = lo + 1;
    seq_sorted_range_small::<T, L>(s0, lo as int, i as int);
    while i < hi
        invariant lo < i && i <= hi && hi <= v.len()
        invariant v.view().len() == s0.len()
        invariant cell_free::<T>() ==> seq_eq_outside(v.view(), s0, lo as int, hi as int)
        invariant cell_free::<T>() ==> seq_perm(v.view(), s0)
        invariant cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), lo as int, i as int)
        invariant cell_free::<T>() && L::ordered() ==> seq_stable_less::<T, L>(v.view(), s0)
        decreases hi as int - i as int
    {
        ghost let sb = v.view();
        sort_insert_tail(v, lo, i, less);
        perm_eq_step_cf(v.view(), sb, s0, lo as int, i as int + 1, lo as int, hi as int);
        seq_stable_less_trans_cf::<T, L>(v.view(), sb, s0);
        i += 1;
    }
}

fn heap_sift_down<T, L: SortLess<T>>(v: []mut T, n: usize, root: usize, less: L)
    requires n <= v.len() && root < n
    ensures v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> forall k in n as int..old(v.view()).len() as int { v.view()[k] == old(v.view())[k] }
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    ensures cell_free::<T>() && L::ordered() && heap_from::<T, L>(old(v.view()), root as int + 1, n as int) ==> heap_from::<
        T,
        L
    >(v.view(), root as int, n as int)
    panics if true
{
    ghost let s0 = v.view();
    ghost let pre_heap = L::ordered() && heap_from::<T, L>(s0, root as int + 1, n as int);
    let mut i = root;
    unsafe {
        let x = v.ptr[root];
        assert v.view().update(i as int, x) == s0 by {};
        seq_perm_refl(s0);
        let half = n / 2;
        while i < half
            invariant root <= i && i < n && is_desc(root as int, i as int)
            invariant v.view().len() == s0.len()
            invariant cell_free::<T>() ==> forall k in n as int..s0.len() as int { v.view()[k] == s0[k] }
            invariant cell_free::<T>() ==> seq_perm(v.view().update(i as int, x), s0)
            invariant cell_free::<T>() && pre_heap ==> i == root ==> heap_from::<T, L>(
                v.view(),
                root as int + 1,
                n as int,
            )
            invariant cell_free::<T>() && pre_heap ==> i > root ==> heap_from::<T, L>(v.view(), root as int, n as int)
            decreases n as int - i as int
        {
            let mut c = 2 * i + 1;
            if c + 1 < n && less.lt(&v.ptr[c], &v.ptr[c + 1]) {
                c += 1;
            }
            ghost let sb = v.view();
            v.ptr[i] = v.ptr[c];
            perm_swap_step_cf(sb, s0, x, i as int, c as int);
            assert cell_free::<T>() && pre_heap ==> heap_from::<T, L>(v.view(), root as int, n as int) by {
                if cell_free::<T>() && pre_heap {
                    heap_down_step(less, sb, root as int, n as int, i as int, c as int);
                }
            };
            assert (c as int - 1) / 2 == i as int && is_desc(root as int, c as int) by {};
            i = c;
        }
        assert cell_free::<T>() && pre_heap ==> heap_from::<T, L>(v.view(), root as int, n as int) by {
            if cell_free::<T>() && pre_heap && i == root {
                assert 2 * root as int + 1 >= n as int by {};
            }
        };
        while i > root
            invariant root <= i && i < n && is_desc(root as int, i as int)
            invariant v.view().len() == s0.len()
            invariant cell_free::<T>() ==> forall k in n as int..s0.len() as int { v.view()[k] == s0[k] }
            invariant cell_free::<T>() ==> seq_perm(v.view().update(i as int, x), s0)
            invariant cell_free::<T>() && pre_heap ==> heap_from::<T, L>(v.view(), root as int, n as int)
            invariant cell_free::<T>() && pre_heap ==> 2 * i as int + 1 < n as int ==> !L::lt_spec(
                &x,
                &v.view()[2 * i as int + 1],
            )
            invariant cell_free::<T>() && pre_heap ==> 2 * i as int + 2 < n as int ==> !L::lt_spec(
                &x,
                &v.view()[2 * i as int + 2],
            )
            decreases i as int
        {
            let parent = (i - 1) / 2;
            if !less.lt(&v.ptr[parent], &x) {
                break;
            }
            ghost let sb = v.view();
            v.ptr[i] = v.ptr[parent];
            perm_swap_step_cf(sb, s0, x, i as int, parent as int);

            assert cell_free::<T>() && pre_heap ==> heap_from::<T, L>(v.view(), root as int, n as int) && (2 * parent as int + 1 < n as int ==> !L::lt_spec(
                &x,
                &v.view()[2 * parent as int + 1],
            )) && (2 * parent as int + 2 < n as int ==> !L::lt_spec(&x, &v.view()[2 * parent as int + 2])) by {
                if cell_free::<T>() && pre_heap {
                    heap_up_step(less, sb, x, root as int, n as int, i as int, parent as int);
                }
            };
            i = parent;
        }
        ghost let sb = v.view();
        v.ptr[i] = x;
        heap_place_cf::<T, L>(sb, v.view()[i as int], root as int, n as int, i as int);
    }
}

fn heap_sift_up<T, L: SortLess<T>>(v: []mut T, i0: usize, less: L)
    requires i0 < v.len()
    ensures v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> forall k in i0 as int + 1..old(v.view()).len() as int {
        v.view()[k] == old(v.view())[k]
    }
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    ensures cell_free::<T>() && L::ordered() && seq_heap_less::<T, L>(old(v.view()), i0 as int) ==> seq_heap_less::<
        T,
        L
    >(v.view(), i0 as int + 1)
    panics if true
{
    ghost let s0 = v.view();
    ghost let n = i0 as int + 1;
    ghost let pre_heap = L::ordered() && seq_heap_less::<T, L>(s0, i0 as int);
    assert cell_free::<T>() && pre_heap ==> heap_from::<T, L>(s0, 0, i0 as int) by {
        if cell_free::<T>() && pre_heap {
            heap_less_to_from::<T, L>(s0, i0 as int);
        }
    };
    unsafe {
        let x = v.ptr[i0];
        let mut i = i0;
        assert v.view().update(i as int, x) == s0 by {};
        seq_perm_refl(s0);
        while i > 0
            invariant i <= i0
            invariant v.view().len() == s0.len()
            invariant cell_free::<T>() ==> forall k in n..s0.len() as int { v.view()[k] == s0[k] }
            invariant cell_free::<T>() ==> seq_perm(v.view().update(i as int, x), s0)
            invariant cell_free::<T>() && pre_heap ==> i == i0 ==> heap_from::<T, L>(v.view(), 0, i0 as int)
            invariant cell_free::<T>() && pre_heap ==> i < i0 ==> heap_from::<T, L>(v.view(), 0, n)
            invariant cell_free::<T>() && pre_heap ==> 2 * i as int + 1 < n ==> !L::lt_spec(
                &x,
                &v.view()[2 * i as int + 1],
            )
            invariant cell_free::<T>() && pre_heap ==> 2 * i as int + 2 < n ==> !L::lt_spec(
                &x,
                &v.view()[2 * i as int + 2],
            )
            decreases i as int
        {
            let parent = (i - 1) / 2;
            if !less.lt(&v.ptr[parent], &x) {
                break;
            }
            ghost let sb = v.view();
            v.ptr[i] = v.ptr[parent];
            perm_swap_step_cf(sb, s0, x, i as int, parent as int);

            assert cell_free::<T>() && pre_heap ==> heap_from::<T, L>(v.view(), 0, n) && (2 * parent as int + 1 < n ==> !L::lt_spec(
                &x,
                &v.view()[2 * parent as int + 1],
            )) && (2 * parent as int + 2 < n ==> !L::lt_spec(&x, &v.view()[2 * parent as int + 2])) by {
                if cell_free::<T>() && pre_heap {
                    if i == i0 {
                        heap_up_first(less, sb, x, i0 as int, parent as int);
                    } else {
                        heap_up_step(less, sb, x, 0, n, i as int, parent as int);
                    }
                }
            };
            i = parent;
        }
        ghost let sb = v.view();
        v.ptr[i] = x;
        heap_place_up_cf::<T, L>(sb, v.view()[i as int], i0 as int, i as int);
    }
}

fn heap_make<T, L: SortLess<T>>(v: []mut T, n: usize, less: L)
    requires n <= v.len()
    ensures v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> forall k in n as int..old(v.view()).len() as int { v.view()[k] == old(v.view())[k] }
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    ensures cell_free::<T>() && L::ordered() ==> seq_heap_less::<T, L>(v.view(), n as int)
    panics if true
{
    ghost let s0 = v.view();
    seq_perm_refl(s0);
    let mut i = n / 2;
    while i > 0
        invariant i <= n / 2
        invariant v.view().len() == s0.len()
        invariant cell_free::<T>() ==> forall k in n as int..s0.len() as int { v.view()[k] == s0[k] }
        invariant cell_free::<T>() ==> seq_perm(v.view(), s0)
        invariant cell_free::<T>() && L::ordered() ==> heap_from::<T, L>(v.view(), i as int, n as int)
        decreases i as int
    {
        i -= 1;
        ghost let sb = v.view();
        heap_sift_down(v, n, i, less);
        perm_trans_cf(v.view(), sb, s0);
    }
    assert cell_free::<T>() && L::ordered() ==> seq_heap_less::<T, L>(v.view(), n as int) by {
        if cell_free::<T>() && L::ordered() {
            heap_from_to_less::<T, L>(v.view(), n as int);
        }
    };
}

fn heap_pop<T, L: SortLess<T>>(v: []mut T, n: usize, less: L)
    requires n <= v.len()
    ensures v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> forall k in n as int..old(v.view()).len() as int { v.view()[k] == old(v.view())[k] }
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    ensures cell_free::<T>() && L::ordered() && n >= 1 && seq_heap_less::<T, L>(old(v.view()), n as int) ==> v.view()[n as int - 1] == old(v.view())[0] && seq_heap_less::<
        T,
        L
    >(v.view(), n as int - 1) && forall k in 0..n as int - 1 { !L::lt_spec(&v.view()[n as int - 1], &v.view()[k]) }
    panics if true
{
    seq_perm_refl(v.view());
    if n < 2 {
        return;
    }
    ghost let s0 = v.view();
    slice_swap(v, 0, n - 1);
    ghost let s1 = v.view();
    assert forall k in n as int..s0.len() as int { s1[k] == s0[k] } by {};

    assert cell_free::<T>() && L::ordered() && seq_heap_less::<T, L>(s0, n as int) ==> heap_from::<T, L>(
        s1,
        1,
        n as int - 1,
    ) by {
        if cell_free::<T>() && L::ordered() && seq_heap_less::<T, L>(s0, n as int) {
            heap_pop_init_from::<T, L>(s0, s1, n as int);
        }
    };
    heap_sift_down(v, n - 1, 0, less);
    perm_trans_cf(v.view(), s1, s0);

    assert cell_free::<T>() && L::ordered() && seq_heap_less::<T, L>(s0, n as int) ==> seq_heap_less::<T, L>(
        v.view(),
        n as int - 1,
    ) && forall k in 0..n as int - 1 { !L::lt_spec(&v.view()[n as int - 1], &v.view()[k]) } by {
        if cell_free::<T>() && L::ordered() && seq_heap_less::<T, L>(s0, n as int) {
            heap_from_to_less::<T, L>(v.view(), n as int - 1);
            heap_pop_bound(less, s0, s1, v.view(), n as int);
        }
    };
}

fn heap_sort<T, L: SortLess<T>>(v: []mut T, n: usize, less: L)
    requires n <= v.len()
    ensures v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> forall k in n as int..old(v.view()).len() as int { v.view()[k] == old(v.view())[k] }
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    ensures cell_free::<T>() && L::ordered() && seq_heap_less::<T, L>(old(v.view()), n as int) ==> seq_sorted_less::<
        T,
        L
    >(v.view().take(n as int))
    panics if true
{
    ghost let s0 = v.view();
    seq_perm_refl(s0);
    ghost let pre_heap = L::ordered() && seq_heap_less::<T, L>(s0, n as int);
    let mut end = n;
    while end > 1
        invariant end <= n
        invariant v.view().len() == s0.len()
        invariant cell_free::<T>() ==> forall k in n as int..s0.len() as int { v.view()[k] == s0[k] }
        invariant cell_free::<T>() ==> seq_perm(v.view(), s0)
        invariant cell_free::<T>() && pre_heap ==> seq_heap_less::<T, L>(v.view(), end as int)
        invariant cell_free::<T>() && pre_heap ==> seq_sorted_less::<T, L>(v.view().subrange(end as int, n as int))
        invariant cell_free::<T>() && pre_heap ==> forall a in 0..end as int {
            forall b in end as int..n as int { !L::lt_spec(&v.view()[b], &v.view()[a]) }
        }
        decreases end as int
    {
        ghost let sb = v.view();
        heap_pop(v, end, less);
        perm_trans_cf(v.view(), sb, s0);

        assert cell_free::<T>() && pre_heap ==> seq_sorted_less::<T, L>(v.view().subrange(end as int - 1, n as int)) && forall a in 0..end as int - 1 {
            forall b in end as int - 1..n as int { !L::lt_spec(&v.view()[b], &v.view()[a]) }
        } by {
            if cell_free::<T>() && pre_heap {
                heap_sort_step::<T, L>(sb, v.view(), end as int, n as int);
            }
        };
        end -= 1;
    }
    assert cell_free::<T>() && pre_heap ==> seq_sorted_less::<T, L>(v.view().take(n as int)) by {
        if cell_free::<T>() && pre_heap {
            heap_sort_finish::<T, L>(v.view(), end as int, n as int);
        }
    };
}

fn sort_order3<T, L: SortLess<T>>(
    v: []mut T,
    lo: usize,
    hi: usize,
    a: &mut usize,
    b: &mut usize,
    c: &mut usize,
    swaps: &mut usize,
    less: L,
)
    requires lo <= hi && hi <= v.len() && lo <= *a && *a < hi && lo <= *b && *b < hi && lo <= *c && *c < hi
    requires *swaps <= usize::MAX - 3
    ensures lo <= *a && *a < hi && lo <= *b && *b < hi && lo <= *c && *c < hi
    ensures *swaps <= old(*swaps) + 3
    ensures v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> v.view() == old(v.view())
    panics if true
{
    if less.lt(&unsafe v.ptr[*b], &unsafe v.ptr[*a]) {
        let t = *a;
        *a = *b;
        *b = t;
        *swaps += 1;
    }
    if less.lt(&unsafe v.ptr[*c], &unsafe v.ptr[*b]) {
        let t = *b;
        *b = *c;
        *c = t;
        *swaps += 1;
    }
    if less.lt(&unsafe v.ptr[*b], &unsafe v.ptr[*a]) {
        let t = *a;
        *a = *b;
        *b = t;
        *swaps += 1;
    }
}

fn sort_choose_pivot<T, L: SortLess<T>>(v: []mut T, lo: usize, hi: usize, less: L) (usize, usize)
    requires lo < hi && hi <= v.len()
    ensures |r| lo <= r.0 && r.0 < hi && v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> v.view() == old(v.view())
    panics if true
{
    let n = hi - lo;
    let q = n / 4;
    let mut a = lo + q;
    let mut b = lo + q * 2;
    let mut c = lo + q * 3;
    let mut swaps: usize = 0;
    if n >= 8 {
        if n >= SORT_NINTHER_MIN {
            let mut l1 = a - 1;
            let mut h1 = a + 1;
            sort_order3(v, lo, hi, &mut l1, &mut a, &mut h1, &mut swaps, less);
            l1 = b - 1;
            h1 = b + 1;
            sort_order3(v, lo, hi, &mut l1, &mut b, &mut h1, &mut swaps, less);
            l1 = c - 1;
            h1 = c + 1;
            sort_order3(v, lo, hi, &mut l1, &mut c, &mut h1, &mut swaps, less);
        }
        sort_order3(v, lo, hi, &mut a, &mut b, &mut c, &mut swaps, less);
    }
    return (b, swaps);
}

const fn sort_break_patterns<T>(v: []mut T, lo: usize, hi: usize)
    requires lo <= hi && hi <= v.len()
    ensures v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures seq_perm(v.view(), old(v.view()))
    panics if false
{
    ghost let s0 = v.view();
    seq_perm_refl(s0);
    seq_eq_outside_refl(s0, lo as int, hi as int);
    let n = hi - lo;
    if n < 8 {
        return;
    }
    let mut seed = n as u64;
    let mut mask: usize = 1;
    while mask < n && mask <= usize::MAX / 2
        invariant mask >= 1
        decreases usize::MAX as int - mask as int
    {
        mask = mask << 1;
    }
    mask = if mask >= n {
        mask - 1
    } else {
        usize::MAX
    };
    let pos = lo + n / 4 * 2;
    let mut i: usize = 0;
    while i < 3
        invariant i <= 3 && v.view().len() == s0.len()
        invariant seq_eq_outside(v.view(), s0, lo as int, hi as int)
        invariant seq_perm(v.view(), s0)
        decreases 3 - i as int
    {
        seed = seed ^ seed << 13;
        seed = seed ^ seed >> 7;
        seed = seed ^ seed << 17;
        let mut other = seed as usize & mask;
        if other >= n {
            other = other % n;
        }
        ghost let sb = v.view();
        slice_swap(v, pos - 1 + i, lo + other);
        seq_perm_trans(v.view(), sb, s0);
        seq_eq_outside_swap(sb, v.view(), lo as int, hi as int, (pos - 1 + i) as int, (lo + other) as int);
        seq_eq_outside_trans(v.view(), sb, s0, lo as int, hi as int);
        i += 1;
    }
}

fn sort_partial_insertion<T, L: SortLess<T>>(v: []mut T, lo: usize, hi: usize, less: L) bool
    requires lo <= hi && hi <= v.len()
    ensures v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    ensures |r| r && cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), lo as int, hi as int)
    panics if true
{
    ghost let s0 = v.view();
    seq_perm_refl(s0);
    seq_eq_outside_refl(s0, lo as int, hi as int);
    let n = hi - lo;
    if n < 2 {
        seq_sorted_range_small::<T, L>(s0, lo as int, hi as int);
        return true;
    }
    let mut i = lo + 1;
    seq_sorted_range_small::<T, L>(s0, lo as int, i as int);
    let mut step: usize = 0;
    while step < SORT_PARTIAL_STEPS
        invariant step <= SORT_PARTIAL_STEPS && lo < i && i <= hi
        invariant v.view().len() == s0.len()
        invariant cell_free::<T>() ==> seq_eq_outside(v.view(), s0, lo as int, hi as int)
        invariant cell_free::<T>() ==> seq_perm(v.view(), s0)
        invariant cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), lo as int, i as int)
        decreases SORT_PARTIAL_STEPS as int - step as int
    {
        while i < hi && !less.lt(&unsafe v.ptr[i], &unsafe v.ptr[i - 1])
            invariant lo < i && i <= hi && v.view().len() == s0.len()
            invariant cell_free::<T>() ==> seq_eq_outside(v.view(), s0, lo as int, hi as int)
            invariant cell_free::<T>() ==> seq_perm(v.view(), s0)
            invariant cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), lo as int, i as int)
            decreases hi as int - i as int
        {
            assert cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), lo as int, i as int + 1) by {
                if cell_free::<T>() && L::ordered() {
                    seq_sorted_range_step::<T, L>(v.view(), lo as int, i as int);
                }
            };
            i += 1;
        }
        if i == hi {
            return true;
        }
        if n < SORT_PARTIAL_SHIFT_MIN {
            return false;
        }
        ghost let sb0 = v.view();
        assert cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(sb0, lo as int, i as int - 1) by {
            if cell_free::<T>() && L::ordered() {
                seq_sorted_range_sub::<T, L>(sb0, lo as int, i as int, lo as int, i as int - 1);
            }
        };
        slice_swap(v, i - 1, i);
        swap_eq_step_cf(v.view(), sb0, s0, lo as int, hi as int, i as int - 1, i as int);
        swap_eq_outside_cf(sb0, v.view(), i as int - 1, hi as int, i as int - 1, i as int);
        sorted_disjoint_cf::<T, L>(v.view(), sb0, i as int - 1, hi as int, lo as int, i as int - 1);
        if i - lo >= 2 {
            ghost let sb1 = v.view();
            sort_insert_tail(v, lo, i - 1, less);
            perm_eq_step_cf(v.view(), sb1, s0, lo as int, i as int, lo as int, hi as int);
        } else {
            seq_sorted_range_small::<T, L>(v.view(), lo as int, i as int);
        }
        ghost let sb2 = v.view();
        sort_insert_head(v, i, hi, less);
        perm_eq_step_cf(v.view(), sb2, s0, i as int, hi as int, lo as int, hi as int);
        sorted_disjoint_cf::<T, L>(v.view(), sb2, i as int, hi as int, lo as int, i as int);
        step += 1;
    }
    return false;
}

lemma lomuto_step_perm<T>(sb: Seq<T>, sn: Seq<T>, s0: Seq<T>, lo: int, hi: int, lt: int, i: int, first: T)
    requires 0 <= lo && lo <= lt && lt < i && i < hi && hi <= sb.len() && sn.len() == sb.len() && s0.len() == sb.len()
    requires seq_perm(sb.update(i - 1, first), s0)
    requires seq_eq_outside(sb.update(i - 1, first), s0, lo, hi)
    requires sn == sb.update(i - 1, sb[lt]).update(lt, sb[i])
    ensures seq_perm(sn.update(i, first), s0)
    ensures seq_eq_outside(sn.update(i, first), s0, lo, hi)
{
    let cur = sb.update(i - 1, first);
    let nxt = sn.update(i, first);
    if lt == i - 1 {
        let s1 = cur.update(i - 1, cur[i]).update(i, cur[i - 1]);
        assert nxt == s1 by {
            assert nxt.len() == s1.len() by {};
            assert forall k in 0..nxt.len() as int { nxt[k] == s1[k] } by {};
        };
        seq_perm_swap(cur, i - 1, i);
        seq_perm_trans(nxt, cur, s0);
        seq_eq_outside_swap(cur, nxt, lo, hi, i - 1, i);
        seq_eq_outside_trans(nxt, cur, s0, lo, hi);
    } else {
        let s1 = cur.update(i - 1, cur[i]).update(i, cur[i - 1]);
        let s2 = s1.update(lt, s1[i - 1]).update(i - 1, s1[lt]);
        assert nxt == s2 by {
            assert nxt.len() == s2.len() by {};
            assert forall k in 0..nxt.len() as int { nxt[k] == s2[k] } by {};
        };
        seq_perm_swap(cur, i - 1, i);
        seq_perm_swap(s1, lt, i - 1);
        seq_perm_trans(s2, s1, cur);
        seq_perm_trans(nxt, cur, s0);
        seq_eq_outside_swap(cur, s1, lo, hi, i - 1, i);
        seq_eq_outside_swap(s1, s2, lo, hi, lt, i - 1);
        seq_eq_outside_trans(s2, s1, cur, lo, hi);
        seq_eq_outside_trans(nxt, cur, s0, lo, hi);
    }
}

lemma lomuto_end_perm<T>(sb: Seq<T>, sn: Seq<T>, s0: Seq<T>, lo: int, hi: int, lt: int, first: T)
    requires 0 <= lo && lo <= lt && lt < hi && hi <= sb.len() && sn.len() == sb.len() && s0.len() == sb.len()
    requires seq_perm(sb.update(hi - 1, first), s0)
    requires seq_eq_outside(sb.update(hi - 1, first), s0, lo, hi)
    requires sn == sb.update(hi - 1, sb[lt]).update(lt, first)
    ensures seq_perm(sn, s0)
    ensures seq_eq_outside(sn, s0, lo, hi)
{
    let cur = sb.update(hi - 1, first);
    let s1 = cur.update(hi - 1, cur[lt]).update(lt, cur[hi - 1]);
    assert sn == s1 by {
        assert sn.len() == s1.len() by {};
        assert forall k in 0..sn.len() as int { sn[k] == s1[k] } by {};
    };
    seq_perm_swap(cur, hi - 1, lt);
    seq_perm_trans(sn, cur, s0);
    seq_eq_outside_swap(cur, sn, lo, hi, hi - 1, lt);
    seq_eq_outside_trans(sn, cur, s0, lo, hi);
}

fn part_lomuto_pivot<T, P: SortPivotPred<T>>(v: []mut T, lo: usize, hi: usize, piv: usize, pred: P) usize
    requires lo <= hi && hi <= v.len() && piv < v.len() && (piv < lo || piv >= hi)
    ensures |r| r <= hi - lo && v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    ensures |r| cell_free::<T>() && P::pure() ==> forall q in lo as int..lo as int + r as int {
        P::holds(&v.view()[q], &old(v.view())[piv as int])
    }
    ensures |r| cell_free::<T>() && P::pure() ==> forall q in lo as int + r as int..hi as int {
        !P::holds(&v.view()[q], &old(v.view())[piv as int])
    }
    panics if true
{
    ghost let s0 = v.view();
    seq_perm_refl(s0);
    seq_eq_outside_refl(s0, lo as int, hi as int);
    if lo == hi {
        return 0;
    }
    unsafe {
        let first = v.ptr[lo];
        assert v.view().update(lo as int, first) == s0 by {};
        let mut lt = lo;
        let mut i = lo + 1;
        while i < hi
            invariant lo <= lt && lt < i && i <= hi && hi <= v.len()
            invariant v.view().len() == s0.len()
            invariant cell_free::<T>() ==> seq_eq_outside(
                v.view().update(i as int - 1, first),
                s0,
                lo as int,
                hi as int,
            )
            invariant cell_free::<T>() ==> seq_perm(v.view().update(i as int - 1, first), s0)
            invariant cell_free::<T>() ==> v.view()[piv as int] == s0[piv as int]
            invariant cell_free::<T>() && P::pure() ==> forall q in lo as int..lt as int {
                P::holds(&v.view()[q], &s0[piv as int])
            }
            invariant cell_free::<T>() && P::pure() ==> forall q in lt as int..i as int - 1 {
                !P::holds(&v.view()[q], &s0[piv as int])
            }
            decreases hi as int - i as int
        {
            let is_left = pred.test(&v.ptr[i], &v.ptr[piv]);
            ghost let sb = v.view();
            v.ptr[i - 1] = v.ptr[lt];
            v.ptr[lt] = v.ptr[i];

            assert cell_free::<T>() ==> seq_perm(v.view().update(i as int, first), s0) && seq_eq_outside(
                v.view().update(i as int, first),
                s0,
                lo as int,
                hi as int,
            ) by {
                if cell_free::<T>() {
                    lomuto_step_perm(sb, v.view(), s0, lo as int, hi as int, lt as int, i as int, first);
                    seq_eq_outside_at(v.view().update(i as int, first), s0, lo as int, hi as int, piv as int);
                }
            };
            lt += is_left as usize;
            i += 1;
        }
        let is_left = pred.test(&first, &v.ptr[piv]);
        ghost let sb_end = v.view();
        v.ptr[hi - 1] = v.ptr[lt];
        v.ptr[lt] = first;
        assert cell_free::<T>() ==> seq_perm(v.view(), s0) && seq_eq_outside(v.view(), s0, lo as int, hi as int) by {
            if cell_free::<T>() {
                lomuto_end_perm(sb_end, v.view(), s0, lo as int, hi as int, lt as int, first);
            }
        };
        lt += is_left as usize;
        return lt - lo;
    }
}

fn part_hoare_pivot<T, P: SortPivotPred<T>>(v: []mut T, lo: usize, hi: usize, piv: usize, pred: P) usize
    requires lo <= hi && hi <= v.len() && piv < v.len() && (piv < lo || piv >= hi)
    ensures |r| r <= hi - lo && v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    ensures |r| cell_free::<T>() && P::pure() ==> forall q in lo as int..lo as int + r as int {
        P::holds(&v.view()[q], &old(v.view())[piv as int])
    }
    ensures |r| cell_free::<T>() && P::pure() ==> forall q in lo as int + r as int..hi as int {
        !P::holds(&v.view()[q], &old(v.view())[piv as int])
    }
    panics if true
{
    ghost let s0 = v.view();
    seq_perm_refl(s0);
    seq_eq_outside_refl(s0, lo as int, hi as int);
    let mut l = lo;
    let mut r = hi;
    while l < r
        invariant lo <= l && l <= hi && lo <= r && r <= hi && l as int <= r as int + 1
        invariant cell_free::<T>() && P::pure() ==> l <= r
        invariant v.view().len() == s0.len()
        invariant cell_free::<T>() ==> seq_eq_outside(v.view(), s0, lo as int, hi as int)
        invariant cell_free::<T>() ==> seq_perm(v.view(), s0)
        invariant cell_free::<T>() ==> v.view()[piv as int] == s0[piv as int]
        invariant cell_free::<T>() && P::pure() ==> forall q in lo as int..l as int {
            P::holds(&v.view()[q], &s0[piv as int])
        }
        invariant cell_free::<T>() && P::pure() ==> forall q in r as int..hi as int {
            !P::holds(&v.view()[q], &s0[piv as int])
        }
        decreases r as int + 1 - l as int
    {
        ghost let l0 = l;
        ghost let r0 = r;
        while l < r && pred.test(&unsafe v.ptr[l], &unsafe v.ptr[piv])
            invariant lo <= l0 && l0 <= l && l <= r && r == r0 && r <= hi
            invariant v.view().len() == s0.len()
            invariant cell_free::<T>() ==> seq_eq_outside(v.view(), s0, lo as int, hi as int)
            invariant cell_free::<T>() ==> seq_perm(v.view(), s0)
            invariant cell_free::<T>() ==> v.view()[piv as int] == s0[piv as int]
            invariant cell_free::<T>() && P::pure() ==> forall q in lo as int..l as int {
                P::holds(&v.view()[q], &s0[piv as int])
            }
            invariant cell_free::<T>() && P::pure() ==> forall q in r as int..hi as int {
                !P::holds(&v.view()[q], &s0[piv as int])
            }
            decreases r as int - l as int
        {
            l += 1;
        }
        while l < r && !pred.test(&unsafe v.ptr[r - 1], &unsafe v.ptr[piv])
            invariant lo <= l0 && l0 <= l && l <= r && r <= r0 && r0 <= hi
            invariant v.view().len() == s0.len()
            invariant cell_free::<T>() ==> seq_eq_outside(v.view(), s0, lo as int, hi as int)
            invariant cell_free::<T>() ==> seq_perm(v.view(), s0)
            invariant cell_free::<T>() ==> v.view()[piv as int] == s0[piv as int]
            invariant cell_free::<T>() && P::pure() && l < r0 ==> !P::holds(&v.view()[l as int], &s0[piv as int])
            invariant cell_free::<T>() && P::pure() ==> forall q in lo as int..l as int {
                P::holds(&v.view()[q], &s0[piv as int])
            }
            invariant cell_free::<T>() && P::pure() ==> forall q in r as int..hi as int {
                !P::holds(&v.view()[q], &s0[piv as int])
            }
            decreases r as int - l as int
        {
            r -= 1;
        }
        if l >= r {
            return l - lo;
        }
        r -= 1;
        assert cell_free::<T>() && P::pure() ==> l < r by {};
        ghost let sb = v.view();
        slice_swap(v, l, r);
        swap_eq_step_cf(v.view(), sb, s0, lo as int, hi as int, l as int, r as int);
        eq_outside_at_cf(v.view(), s0, lo as int, hi as int, piv as int);
        l += 1;
    }
    return l - lo;
}

fn part_hoare_slice<T, P: SortPred<T>>(v: []mut T, lo: usize, hi: usize, left: P) usize
    requires lo <= hi && hi <= v.len()
    ensures |r| r <= hi - lo && v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> v.view().take(lo as int) == old(v.view()).take(lo as int)
    ensures cell_free::<T>() ==> v.view().skip(hi as int) == old(v.view()).skip(hi as int)
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    panics if true
{
    ghost let s0 = v.view();
    seq_perm_refl(s0);
    let mut l = lo;
    let mut r = hi;
    while l < r
        invariant lo <= l && l <= hi && lo <= r && r <= hi && l as int <= r as int + 1
        invariant v.view().len() == s0.len()
        invariant cell_free::<T>() ==> v.view().take(lo as int) == s0.take(lo as int) && v.view().skip(hi as int) == s0.skip(
            hi as int,
        )
        invariant cell_free::<T>() ==> seq_perm(v.view(), s0)
        decreases r as int + 1 - l as int
    {
        ghost let l0 = l;
        ghost let r0 = r;
        while l < r && left.test(&unsafe v.ptr[l])
            invariant lo <= l0 && l0 <= l && l <= r && r <= hi
            invariant v.view().len() == s0.len()
            invariant cell_free::<T>() ==> v.view().take(lo as int) == s0.take(lo as int) && v.view().skip(hi as int) == s0.skip(
                hi as int,
            )
            invariant cell_free::<T>() ==> seq_perm(v.view(), s0)
            decreases r as int - l as int
        {
            l += 1;
        }
        while l < r && !left.test(&unsafe v.ptr[r - 1])
            invariant lo <= l0 && l0 <= l && l <= r && r <= r0 && r0 <= hi
            invariant v.view().len() == s0.len()
            invariant cell_free::<T>() ==> v.view().take(lo as int) == s0.take(lo as int) && v.view().skip(hi as int) == s0.skip(
                hi as int,
            )
            invariant cell_free::<T>() ==> seq_perm(v.view(), s0)
            decreases r as int - l as int
        {
            r -= 1;
        }
        if l >= r {
            return l - lo;
        }
        r -= 1;
        ghost let sb = v.view();
        slice_swap(v, l, r);
        perm_trans_cf(v.view(), sb, s0);
        l += 1;
    }
    return l - lo;
}

fn sort_partition_by<T, L: SortLess<T>>(v: []mut T, lo: usize, hi: usize, pi: usize, less: L, hoare: bool) (usize, bool)
    requires lo <= pi && pi < hi && hi <= v.len()
    ensures |r| lo <= r.0 && r.0 < hi && v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    ensures |r| cell_free::<T>() && L::ordered() ==> range_lt_elem::<T, L>(v.view(), lo as int, r.0 as int, r.0 as int)
    ensures |r| cell_free::<T>() && L::ordered() ==> elem_le_range::<T, L>(
        v.view(),
        r.0 as int,
        r.0 as int + 1,
        hi as int,
    )
    panics if true
{
    ghost let s0 = v.view();
    slice_swap(v, lo, pi);
    swap_eq_outside_cf(s0, v.view(), lo as int, hi as int, lo as int, pi as int);
    ghost let s1 = v.view();
    let mut l = lo + 1;
    while l < hi && less.lt(&unsafe v.ptr[l], &unsafe v.ptr[lo])
        invariant lo < l && l <= hi && v.view().len() == s0.len()
        invariant cell_free::<T>() ==> v.view() == s1
        invariant cell_free::<T>() && L::ordered() ==> forall q in lo as int + 1..l as int {
            L::lt_spec(&v.view()[q], &s1[lo as int])
        }
        decreases hi as int - l as int
    {
        l += 1;
    }
    let mut r = hi;
    while l < r && !less.lt(&unsafe v.ptr[r - 1], &unsafe v.ptr[lo])
        invariant lo < l && l <= r && r <= hi && v.view().len() == s0.len()
        invariant cell_free::<T>() ==> v.view() == s1
        invariant cell_free::<T>() && L::ordered() ==> forall q in lo as int + 1..l as int {
            L::lt_spec(&v.view()[q], &s1[lo as int])
        }
        invariant cell_free::<T>() && L::ordered() ==> forall q in r as int..hi as int {
            !L::lt_spec(&v.view()[q], &s1[lo as int])
        }
        decreases r as int - l as int
    {
        r -= 1;
    }
    let pred = BelowLess::<T, L> { less: less };
    let mut split = l;
    if l < r {
        ghost let sb = v.view();
        let k = if hoare || sizeof(T) > SORT_LOMUTO_SIZE_MAX {
            part_hoare_pivot(v, l, r, lo, pred)
        } else {
            part_lomuto_pivot(v, l, r, lo, pred)
        };
        split = l + k;
        perm_eq_step_cf(v.view(), sb, s0, l as int, r as int, lo as int, hi as int);
        eq_outside_at_cf(v.view(), sb, l as int, r as int, lo as int);

        assert cell_free::<T>() && L::ordered() ==> forall q in lo as int + 1..split as int {
            L::lt_spec(&v.view()[q], &v.view()[lo as int])
        } && forall q in split as int..hi as int { !L::lt_spec(&v.view()[q], &v.view()[lo as int]) } by {
            if cell_free::<T>() && L::ordered() {
                part_by_merge_bounds::<T, L>(v.view(), sb, lo as int, l as int, split as int, r as int, hi as int);
            }
        };
    }
    let mid = split - 1;
    ghost let sb2 = v.view();
    slice_swap(v, lo, mid);
    swap_eq_step_cf(v.view(), sb2, s0, lo as int, hi as int, lo as int, mid as int);

    assert cell_free::<T>() && L::ordered() ==> range_lt_elem::<T, L>(v.view(), lo as int, mid as int, mid as int) && elem_le_range::<
        T,
        L
    >(v.view(), mid as int, mid as int + 1, hi as int) by {
        if cell_free::<T>() && L::ordered() {
            part_by_finish::<T, L>(sb2, v.view(), lo as int, mid as int, hi as int);
        }
    };
    return (mid, l >= r);
}

lemma part_by_merge_bounds<T, L: SortLess<T>>(s: Seq<T>, sb: Seq<T>, lo: int, l: int, split: int, r: int, hi: int)
    requires 0 <= lo && lo < l && l <= split && split <= r && r <= hi && hi <= s.len()
    requires seq_eq_outside(s, sb, l, r)
    requires forall q in lo + 1..l { L::lt_spec(&sb[q], &sb[lo]) }
    requires forall q in r..hi { !L::lt_spec(&sb[q], &sb[lo]) }
    requires forall q in l..split { L::lt_spec(&s[q], &sb[lo]) }
    requires forall q in split..r { !L::lt_spec(&s[q], &sb[lo]) }
    ensures forall q in lo + 1..split { L::lt_spec(&s[q], &s[lo]) }
    ensures forall q in split..hi { !L::lt_spec(&s[q], &s[lo]) }
{
    seq_eq_outside_at(s, sb, l, r, lo);
    let mut i = lo + 1;
    while i < split
        invariant lo + 1 <= i && i <= split
        invariant forall q in lo + 1..i { L::lt_spec(&s[q], &s[lo]) }
        decreases split - i
    {
        if i < l {
            seq_eq_outside_at(s, sb, l, r, i);
        }
        i += 1;
    }
    let mut j = split;
    while j < hi
        invariant split <= j && j <= hi
        invariant forall q in split..j { !L::lt_spec(&s[q], &s[lo]) }
        decreases hi - j
    {
        if j >= r {
            seq_eq_outside_at(s, sb, l, r, j);
        }
        j += 1;
    }
}

lemma part_by_finish<T, L: SortLess<T>>(sb: Seq<T>, s: Seq<T>, lo: int, mid: int, hi: int)
    requires 0 <= lo && lo <= mid && mid < hi && hi <= sb.len()
    requires s == sb.update(lo, sb[mid]).update(mid, sb[lo])
    requires forall q in lo + 1..mid + 1 { L::lt_spec(&sb[q], &sb[lo]) }
    requires forall q in mid + 1..hi { !L::lt_spec(&sb[q], &sb[lo]) }
    ensures range_lt_elem::<T, L>(s, lo, mid, mid)
    ensures elem_le_range::<T, L>(s, mid, mid + 1, hi)
{}

fn sort_partition_equal<T, L: SortLess<T>>(v: []mut T, lo: usize, hi: usize, pi: usize, less: L) usize
    requires lo <= pi && pi < hi && hi <= v.len()
    ensures |r| 1 <= r && r <= hi - lo && v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    ensures cell_free::<T>() ==> v.view()[lo as int] == old(v.view())[pi as int]
    ensures |r| cell_free::<T>() && L::ordered() ==> forall q in lo as int..lo as int + r as int {
        !L::lt_spec(&v.view()[lo as int], &v.view()[q])
    }
    ensures |r| cell_free::<T>() && L::ordered() ==> forall q in lo as int + r as int..hi as int {
        L::lt_spec(&v.view()[lo as int], &v.view()[q])
    }
    panics if true
{
    ghost let s0 = v.view();
    slice_swap(v, lo, pi);
    swap_eq_outside_cf(s0, v.view(), lo as int, hi as int, lo as int, pi as int);
    ghost let sb = v.view();
    let k = part_lomuto_pivot(v, lo + 1, hi, lo, UpToLess::<T, L> { less: less });
    perm_eq_step_cf(v.view(), sb, s0, lo as int + 1, hi as int, lo as int, hi as int);
    eq_outside_at_cf(v.view(), sb, lo as int + 1, hi as int, lo as int);
    assert cell_free::<T>() && L::ordered() ==> !L::lt_spec(&v.view()[lo as int], &v.view()[lo as int]) by {
        if cell_free::<T>() && L::ordered() {
            less.lt_irrefl(&v.view()[lo as int]);
        }
    };
    return 1 + k;
}

@opaque
spec fn sub_heap_from<T, L: SortLess<T>>(s: Seq<T>, lo: int, start: int, n: int) bool {
    return 0 <= lo && 0 <= start && start <= n && lo + n <= s.len() && forall i in start..n {
        (2 * i + 1 < n ==> !L::lt_spec(&s[lo + i], &s[lo + 2 * i + 1])) && (2 * i + 2 < n ==> !L::lt_spec(
            &s[lo + i],
            &s[lo + 2 * i + 2],
        ))
    };
}

lemma sub_heap_sift_step<T, L: SortLess<T>>(less: L, sb: Seq<T>, s: Seq<T>, lo: int, root: int, n: int, i: int, c: int)
    requires L::ordered() && 0 <= lo && 0 <= root && root <= i && i < c && c < n && lo + n <= sb.len()
    requires c == 2 * i + 1 || c == 2 * i + 2
    requires s == sb.update(lo + i, sb[lo + c]).update(lo + c, sb[lo + i])
    requires L::lt_spec(&sb[lo + i], &sb[lo + c])
    requires 2 * i + 1 < n ==> !L::lt_spec(&sb[lo + c], &sb[lo + 2 * i + 1])
    requires 2 * i + 2 < n ==> !L::lt_spec(&sb[lo + c], &sb[lo + 2 * i + 2])
    requires i > root ==> !L::lt_spec(&sb[lo + (i - 1) / 2], &sb[lo + c])
    requires forall k in root..n {
        k != i ==> (2 * k + 1 < n ==> !L::lt_spec(&sb[lo + k], &sb[lo + 2 * k + 1])) && (2 * k + 2 < n ==> !L::lt_spec(
            &sb[lo + k],
            &sb[lo + 2 * k + 2],
        ))
    }
    ensures !L::lt_spec(&s[lo + i], &s[lo + c])
    ensures forall k in root..n {
        k != c ==> (2 * k + 1 < n ==> !L::lt_spec(&s[lo + k], &s[lo + 2 * k + 1])) && (2 * k + 2 < n ==> !L::lt_spec(
            &s[lo + k],
            &s[lo + 2 * k + 2],
        ))
    }
{
    less.lt_irrefl(&sb[lo + i]);
    if L::lt_spec(&s[lo + i], &s[lo + c]) {
        less.lt_trans(&sb[lo + i], &sb[lo + c], &sb[lo + i]);
    }
    let mut k = root;
    while k < n
        invariant root <= k && k <= n
        invariant forall q in root..k {
            q != c ==> (2 * q + 1 < n ==> !L::lt_spec(&s[lo + q], &s[lo + 2 * q + 1])) && (2 * q + 2 < n ==> !L::lt_spec(
                &s[lo + q],
                &s[lo + 2 * q + 2],
            ))
        }
        decreases n - k
    {
        if k != c {
            sub_heap_sift_node::<T, L>(sb, s, lo, root, n, i, c, k);
        }
        k += 1;
    }
}

lemma sub_heap_sift_node<T, L: SortLess<T>>(sb: Seq<T>, s: Seq<T>, lo: int, root: int, n: int, i: int, c: int, k: int)
    requires 0 <= lo && 0 <= root && root <= i && i < c && c < n && lo + n <= sb.len() && root <= k && k < n && k != c
    requires c == 2 * i + 1 || c == 2 * i + 2
    requires s == sb.update(lo + i, sb[lo + c]).update(lo + c, sb[lo + i])
    requires !L::lt_spec(&s[lo + i], &s[lo + c])
    requires 2 * i + 1 < n ==> !L::lt_spec(&sb[lo + c], &sb[lo + 2 * i + 1])
    requires 2 * i + 2 < n ==> !L::lt_spec(&sb[lo + c], &sb[lo + 2 * i + 2])
    requires i > root ==> !L::lt_spec(&sb[lo + (i - 1) / 2], &sb[lo + c])
    requires k != i ==> (2 * k + 1 < n ==> !L::lt_spec(&sb[lo + k], &sb[lo + 2 * k + 1])) && (2 * k + 2 < n ==> !L::lt_spec(
        &sb[lo + k],
        &sb[lo + 2 * k + 2],
    ))
    ensures 2 * k + 1 < n ==> !L::lt_spec(&s[lo + k], &s[lo + 2 * k + 1])
    ensures 2 * k + 2 < n ==> !L::lt_spec(&s[lo + k], &s[lo + 2 * k + 2])
{
    if k != i {
        if 2 * k + 1 == i {
            assert k == (i - 1) / 2 && i > root && s[lo + k] == sb[lo + k] && s[lo + i] == sb[lo + c] by {};
        }
        if 2 * k + 2 == i {
            assert k == (i - 1) / 2 && i > root && s[lo + k] == sb[lo + k] && s[lo + i] == sb[lo + c] by {};
        }
    }
}

lemma sub_heap_max<T, L: SortLess<T>>(less: L, s: Seq<T>, lo: int, n: int, i: int)
    requires L::ordered() && sub_heap_from::<T, L>(s, lo, 0, n) && 0 <= i && i < n
    ensures !L::lt_spec(&s[lo], &s[lo + i])
    decreases i
{
    if i == 0 {
        less.lt_irrefl(&s[lo]);
    } else {
        let p = (i - 1) / 2;
        assert i == 2 * p + 1 || i == 2 * p + 2 by {};
        sub_heap_max::<T, L>(less, s, lo, n, p);
        less.lt_neg_trans(&s[lo], &s[lo + p], &s[lo + i]);
    }
}

lemma sub_heap_finish_sift<T, L: SortLess<T>>(s: Seq<T>, lo: int, root: int, n: int, i: int)
    requires 0 <= lo && 0 <= root && root <= i && i < n && lo + n <= s.len()
    requires (2 * i + 1 < n ==> !L::lt_spec(&s[lo + i], &s[lo + 2 * i + 1])) && (2 * i + 2 < n ==> !L::lt_spec(
        &s[lo + i],
        &s[lo + 2 * i + 2],
    ))
    requires forall k in root..n {
        k != i ==> (2 * k + 1 < n ==> !L::lt_spec(&s[lo + k], &s[lo + 2 * k + 1])) && (2 * k + 2 < n ==> !L::lt_spec(
            &s[lo + k],
            &s[lo + 2 * k + 2],
        ))
    }
    ensures sub_heap_from::<T, L>(s, lo, root, n)
{}

lemma sub_heap_start_sift<T, L: SortLess<T>>(s: Seq<T>, lo: int, root: int, n: int)
    requires sub_heap_from::<T, L>(s, lo, root + 1, n) && 0 <= root && root < n
    ensures forall k in root..n {
        k != root ==> (2 * k + 1 < n ==> !L::lt_spec(&s[lo + k], &s[lo + 2 * k + 1])) && (2 * k + 2 < n ==> !L::lt_spec(
            &s[lo + k],
            &s[lo + 2 * k + 2],
        ))
    }
{}

// Sift element at heap index `root` down through the max-heap rooted at `v[lo..lo + n]`
// to restore the max-heap property (used by pdqsort's heapsort fallback).
fn pdq_heap_sift_down<T, L: SortLess<T>>(v: []mut T, lo: usize, n: usize, root: usize, less: L)
    requires lo <= v.len() && n <= v.len() - lo && root < n
    ensures v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> seq_eq_outside(v.view(), old(v.view()), lo as int, (lo + n) as int)
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    ensures cell_free::<T>() && L::ordered() && sub_heap_from::<T, L>(
        old(v.view()),
        lo as int,
        root as int + 1,
        n as int,
    ) ==> sub_heap_from::<T, L>(v.view(), lo as int, root as int, n as int)
    panics if true
{
    ghost let s0 = v.view();
    ghost let pre_heap = L::ordered() && sub_heap_from::<T, L>(s0, lo as int, root as int + 1, n as int);
    seq_perm_refl(s0);
    seq_eq_outside_refl(s0, lo as int, (lo + n) as int);

    assert cell_free::<T>() && pre_heap ==> forall k in root as int..n as int {
        k != root as int ==> (2 * k + 1 < n as int ==> !L::lt_spec(&s0[lo as int + k], &s0[lo as int + 2 * k + 1])) && (2 * k + 2 < n as int ==> !L::lt_spec(
            &s0[lo as int + k],
            &s0[lo as int + 2 * k + 2],
        ))
    } by {
        if cell_free::<T>() && pre_heap {
            sub_heap_start_sift::<T, L>(s0, lo as int, root as int, n as int);
        }
    };
    let mut i = root;
    let half = n / 2;
    while i < half
        invariant root <= i && i < n && is_desc(root as int, i as int)
        invariant v.view().len() == s0.len()
        invariant cell_free::<T>() ==> seq_eq_outside(v.view(), s0, lo as int, (lo + n) as int)
        invariant cell_free::<T>() ==> seq_perm(v.view(), s0)
        invariant cell_free::<T>() && pre_heap ==> forall k in root as int..n as int {
            k != i as int ==> (2 * k + 1 < n as int ==> !L::lt_spec(
                &v.view()[lo as int + k],
                &v.view()[lo as int + 2 * k + 1],
            )) && (2 * k + 2 < n as int ==> !L::lt_spec(&v.view()[lo as int + k], &v.view()[lo as int + 2 * k + 2]))
        }
        invariant cell_free::<T>() && pre_heap && i > root ==> (2 * i as int + 1 < n as int ==> !L::lt_spec(
            &v.view()[lo as int + (i as int - 1) / 2],
            &v.view()[lo as int + 2 * i as int + 1],
        )) && (2 * i as int + 2 < n as int ==> !L::lt_spec(
            &v.view()[lo as int + (i as int - 1) / 2],
            &v.view()[lo as int + 2 * i as int + 2],
        ))
        decreases n as int - i as int
    {
        let mut c = 2 * i + 1;
        if c + 1 < n && less.lt(&unsafe v.ptr[lo + c], &unsafe v.ptr[lo + c + 1]) {
            c += 1;
        }
        if !less.lt(&unsafe v.ptr[lo + i], &unsafe v.ptr[lo + c]) {
            assert cell_free::<T>() && pre_heap ==> sub_heap_from::<T, L>(v.view(), lo as int, root as int, n as int) by {
                if cell_free::<T>() && pre_heap {
                    if 2 * i + 2 < n {
                        if c == 2 * i + 1 {
                            less.lt_neg_trans(
                                &v.view()[lo as int + i as int],
                                &v.view()[lo as int + c as int],
                                &v.view()[lo as int + 2 * i as int + 2],
                            );
                        } else {
                            less.lt_irrefl(&v.view()[lo as int + 2 * i as int + 1]);
                            if L::lt_spec(&v.view()[lo as int + i as int], &v.view()[lo as int + 2 * i as int + 1]) {
                                less.lt_trans(
                                    &v.view()[lo as int + i as int],
                                    &v.view()[lo as int + 2 * i as int + 1],
                                    &v.view()[lo as int + c as int],
                                );
                            }
                        }
                    }
                    sub_heap_finish_sift::<T, L>(v.view(), lo as int, root as int, n as int, i as int);
                }
            };
            return;
        }
        ghost let sb = v.view();
        slice_swap(v, lo + i, lo + c);
        assert cell_free::<T>() ==> seq_perm(v.view(), s0) && seq_eq_outside(v.view(), s0, lo as int, (lo + n) as int) by {
            if cell_free::<T>() {
                perm_trans_cf(v.view(), sb, s0);
                seq_eq_outside_swap(sb, v.view(), lo as int, (lo + n) as int, (lo + i) as int, (lo + c) as int);
                seq_eq_outside_trans(v.view(), sb, s0, lo as int, (lo + n) as int);
            }
        };

        assert cell_free::<T>() && pre_heap ==> forall k in root as int..n as int {
            k != c as int ==> (2 * k + 1 < n as int ==> !L::lt_spec(
                &v.view()[lo as int + k],
                &v.view()[lo as int + 2 * k + 1],
            )) && (2 * k + 2 < n as int ==> !L::lt_spec(&v.view()[lo as int + k], &v.view()[lo as int + 2 * k + 2]))
        } && (2 * c as int + 1 < n as int ==> !L::lt_spec(
            &v.view()[lo as int + (c as int - 1) / 2],
            &v.view()[lo as int + 2 * c as int + 1],
        )) && (2 * c as int + 2 < n as int ==> !L::lt_spec(
            &v.view()[lo as int + (c as int - 1) / 2],
            &v.view()[lo as int + 2 * c as int + 2],
        )) by {
            if cell_free::<T>() && pre_heap {
                less.lt_irrefl(&sb[lo as int + c as int]);
                if 2 * i + 2 < n {
                    if c == 2 * i + 2 {
                        less.lt_irrefl(&sb[lo as int + 2 * i as int + 1]);
                        if L::lt_spec(&sb[lo as int + c as int], &sb[lo as int + 2 * i as int + 1]) {
                            less.lt_trans(
                                &sb[lo as int + 2 * i as int + 1],
                                &sb[lo as int + c as int],
                                &sb[lo as int + 2 * i as int + 1],
                            );
                        }
                    }
                }
                sub_heap_sift_step::<T, L>(less, sb, v.view(), lo as int, root as int, n as int, i as int, c as int);
            }
        };
        i = c;
    }
    assert cell_free::<T>() && pre_heap ==> sub_heap_from::<T, L>(v.view(), lo as int, root as int, n as int) by {
        if cell_free::<T>() && pre_heap {
            sub_heap_finish_sift::<T, L>(v.view(), lo as int, root as int, n as int, i as int);
        }
    };
}

lemma sub_heap_leaves<T, L: SortLess<T>>(s: Seq<T>, lo: int, n: int)
    requires 0 <= lo && 0 <= n && lo + n <= s.len()
    ensures sub_heap_from::<T, L>(s, lo, n / 2, n)
{}

lemma pdq_heap_pop_sub<T, L: SortLess<T>>(sb: Seq<T>, s: Seq<T>, lo: int, end: int)
    requires 0 <= lo && lo + 1 < end && end <= sb.len()
    requires sub_heap_from::<T, L>(sb, lo, 0, end - lo)
    requires s == sb.update(lo, sb[end - 1]).update(end - 1, sb[lo])
    ensures sub_heap_from::<T, L>(s, lo, 1, end - 1 - lo)
{
    let n = end - lo;
    let mut k: int = 1;
    while k < n - 1
        invariant 1 <= k && k <= n - 1
        invariant forall q in 1..k {
            (2 * q + 1 < n - 1 ==> !L::lt_spec(&s[lo + q], &s[lo + 2 * q + 1])) && (2 * q + 2 < n - 1 ==> !L::lt_spec(
                &s[lo + q],
                &s[lo + 2 * q + 2],
            ))
        }
        decreases n - 1 - k
    {
        assert s[lo + k] == sb[lo + k] by {};
        assert 2 * k + 1 < n - 1 ==> s[lo + 2 * k + 1] == sb[lo + 2 * k + 1] by {};
        assert 2 * k + 2 < n - 1 ==> s[lo + 2 * k + 2] == sb[lo + 2 * k + 2] by {};
        k += 1;
    }
}

lemma pdq_heap_pop_sorted<T, L: SortLess<T>>(sb: Seq<T>, s: Seq<T>, lo: int, end: int, hi: int)
    requires 0 <= lo && lo + 1 < end && end <= hi && hi <= sb.len()
    requires seq_sorted_range::<T, L>(sb, end, hi)
    requires range_le::<T, L>(sb, lo, end, end, hi)
    requires s == sb.update(lo, sb[end - 1]).update(end - 1, sb[lo])
    ensures seq_sorted_range::<T, L>(s, end - 1, hi)
{
    let mut i = end - 1;
    while i < hi - 1
        invariant end - 1 <= i && i <= hi - 1
        invariant forall q in end - 1..i { !L::lt_spec(&s[q + 1], &s[q]) }
        decreases hi - 1 - i
    {
        if i == end - 1 {
            assert s[end - 1] == sb[lo] && s[end] == sb[end] by {};
        } else {
            assert s[i] == sb[i] && s[i + 1] == sb[i + 1] by {};
        }
        i += 1;
    }
}

lemma pdq_heap_pop_max_all<T, L: SortLess<T>>(less: L, sb: Seq<T>, lo: int, end: int)
    requires L::ordered() && 0 <= lo && lo + 1 < end && end <= sb.len()
    requires sub_heap_from::<T, L>(sb, lo, 0, end - lo)
    ensures forall x in lo..end { !L::lt_spec(&sb[lo], &sb[x]) }
{
    let n = end - lo;
    let mut a = lo;
    while a < end
        invariant lo <= a && a <= end
        invariant forall x in lo..a { !L::lt_spec(&sb[lo], &sb[x]) }
        decreases end - a
    {
        sub_heap_max::<T, L>(less, sb, lo, n, a - lo);
        a += 1;
    }
}

lemma pdq_heap_pop_range<T, L: SortLess<T>>(less: L, sb: Seq<T>, s: Seq<T>, lo: int, end: int, hi: int)
    requires L::ordered() && 0 <= lo && lo + 1 < end && end <= hi && hi <= sb.len()
    requires sub_heap_from::<T, L>(sb, lo, 0, end - lo)
    requires range_le::<T, L>(sb, lo, end, end, hi)
    requires s == sb.update(lo, sb[end - 1]).update(end - 1, sb[lo])
    ensures range_le::<T, L>(s, lo, end - 1, end - 1, hi)
{
    pdq_heap_pop_max_all::<T, L>(less, sb, lo, end);
}

lemma pdq_heap_pop_step<T, L: SortLess<T>>(less: L, sb: Seq<T>, s: Seq<T>, lo: int, end: int, hi: int)
    requires L::ordered() && 0 <= lo && lo + 1 < end && end <= hi && hi <= sb.len()
    requires sub_heap_from::<T, L>(sb, lo, 0, end - lo)
    requires seq_sorted_range::<T, L>(sb, end, hi)
    requires range_le::<T, L>(sb, lo, end, end, hi)
    requires s == sb.update(lo, sb[end - 1]).update(end - 1, sb[lo])
    ensures sub_heap_from::<T, L>(s, lo, 1, end - 1 - lo)
    ensures seq_sorted_range::<T, L>(s, end - 1, hi)
    ensures range_le::<T, L>(s, lo, end - 1, end - 1, hi)
{
    pdq_heap_pop_sub::<T, L>(sb, s, lo, end);
    pdq_heap_pop_sorted::<T, L>(sb, s, lo, end, hi);
    pdq_heap_pop_range::<T, L>(less, sb, s, lo, end, hi);
}

fn pdq_heapsort<T, L: SortLess<T>>(v: []mut T, lo: usize, hi: usize, less: L)
    requires lo <= hi && hi <= v.len()
    ensures v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    ensures cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), lo as int, hi as int)
    panics if true
{
    ghost let s0 = v.view();
    seq_perm_refl(s0);
    seq_eq_outside_refl(s0, lo as int, hi as int);
    let n = hi - lo;
    if n < 2 {
        seq_sorted_range_small::<T, L>(s0, lo as int, hi as int);
        return;
    }
    let mut i = n / 2;
    sub_heap_leaves::<T, L>(s0, lo as int, n as int);
    while i > 0
        invariant i <= n / 2 && v.view().len() == s0.len()
        invariant cell_free::<T>() ==> seq_eq_outside(v.view(), s0, lo as int, hi as int)
        invariant cell_free::<T>() ==> seq_perm(v.view(), s0)
        invariant cell_free::<T>() && L::ordered() ==> sub_heap_from::<T, L>(v.view(), lo as int, i as int, n as int)
        decreases i as int
    {
        i -= 1;
        ghost let sb = v.view();
        pdq_heap_sift_down(v, lo, n, i, less);
        perm_eq_step_cf(v.view(), sb, s0, lo as int, hi as int, lo as int, hi as int);
    }
    let mut end = hi;
    seq_sorted_range_small::<T, L>(v.view(), end as int, hi as int);
    range_le_empty::<T, L>(v.view(), lo as int, end as int, end as int, hi as int);
    while end - lo > 1
        invariant lo < end && end <= hi && v.view().len() == s0.len()
        invariant cell_free::<T>() ==> seq_eq_outside(v.view(), s0, lo as int, hi as int)
        invariant cell_free::<T>() ==> seq_perm(v.view(), s0)
        invariant cell_free::<T>() && L::ordered() ==> sub_heap_from::<T, L>(v.view(), lo as int, 0, (end - lo) as int)
        invariant cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), end as int, hi as int)
        invariant cell_free::<T>() && L::ordered() ==> range_le::<T, L>(
            v.view(),
            lo as int,
            end as int,
            end as int,
            hi as int,
        )
        decreases end as int - lo as int
    {
        ghost let sb = v.view();
        slice_swap(v, lo, end - 1);
        swap_eq_step_cf(v.view(), sb, s0, lo as int, hi as int, lo as int, end as int - 1);

        assert cell_free::<T>() && L::ordered() ==> sub_heap_from::<T, L>(v.view(), lo as int, 1, (end - 1 - lo) as int) && seq_sorted_range::<
            T,
            L
        >(v.view(), end as int - 1, hi as int) && range_le::<T, L>(
            v.view(),
            lo as int,
            end as int - 1,
            end as int - 1,
            hi as int,
        ) by {
            if cell_free::<T>() && L::ordered() {
                pdq_heap_pop_step::<T, L>(less, sb, v.view(), lo as int, end as int, hi as int);
            }
        };
        end -= 1;
        ghost let sb2 = v.view();
        pdq_heap_sift_down(v, lo, end - lo, 0, less);
        perm_eq_step_cf(v.view(), sb2, s0, lo as int, end as int, lo as int, hi as int);

        assert cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), end as int, hi as int) && range_le::<
            T,
            L
        >(v.view(), lo as int, end as int, end as int, hi as int) by {
            if cell_free::<T>() && L::ordered() {
                seq_sorted_range_disjoint::<T, L>(v.view(), sb2, lo as int, end as int, end as int, hi as int);
                range_le_perm_left::<T, L>(
                    v.view(),
                    sb2,
                    lo as int,
                    end as int,
                    lo as int,
                    end as int,
                    end as int,
                    hi as int,
                );
            }
        };
    }
    assert cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), lo as int, hi as int) by {
        if cell_free::<T>() && L::ordered() {
            seq_sorted_range_small::<T, L>(v.view(), lo as int, end as int);
            seq_sorted_range_join_le::<T, L>(v.view(), lo as int, end as int, hi as int);
        }
    };
}

lemma pdq_keep_outer<T, L: SortLess<T>>(
    s: Seq<T>,
    sb: Seq<T>,
    s0: Seq<T>,
    lo0: int,
    lo: int,
    hi: int,
    hi0: int,
    has_pred: bool,
    pred: int,
)
    requires 0 <= lo0 && lo0 <= lo && lo <= hi && hi <= hi0 && hi0 <= s0.len()
    requires has_pred ==> 0 <= pred && pred < lo
    requires seq_perm(s, sb) && seq_perm(sb, s0)
    requires seq_eq_outside(s, sb, lo, hi) && seq_eq_outside(sb, s0, lo0, hi0)
    requires seq_sorted_range::<T, L>(sb, lo0, lo) && seq_sorted_range::<T, L>(sb, hi, hi0)
    requires range_le::<T, L>(sb, lo0, lo, lo, hi0) && range_le::<T, L>(sb, lo0, hi, hi, hi0)
    requires has_pred ==> elem_le_range::<T, L>(sb, pred, lo, hi)
    ensures seq_perm(s, s0) && seq_eq_outside(s, s0, lo0, hi0)
    ensures seq_sorted_range::<T, L>(s, lo0, lo) && seq_sorted_range::<T, L>(s, hi, hi0)
    ensures range_le::<T, L>(s, lo0, lo, lo, hi0) && range_le::<T, L>(s, lo0, hi, hi, hi0)
    ensures has_pred ==> elem_le_range::<T, L>(s, pred, lo, hi)
{
    seq_perm_trans(s, sb, s0);
    seq_eq_outside_widen(s, sb, lo, hi, lo0, hi0);
    seq_eq_outside_trans(s, sb, s0, lo0, hi0);
    seq_sorted_range_disjoint::<T, L>(s, sb, lo, hi, lo0, lo);
    seq_sorted_range_disjoint::<T, L>(s, sb, lo, hi, hi, hi0);
    range_le_perm_right::<T, L>(s, sb, lo, hi, lo0, lo, lo, hi0);
    range_le_perm_left::<T, L>(s, sb, lo, hi, lo0, hi, hi, hi0);
    if has_pred {
        elem_le_range_perm::<T, L>(s, sb, pred, lo, hi);
    }
}

lemma pdq_finish<T, L: SortLess<T>>(s: Seq<T>, lo0: int, lo: int, hi: int, hi0: int)
    requires 0 <= lo0 && lo0 <= lo && lo <= hi && hi <= hi0 && hi0 <= s.len()
    requires seq_sorted_range::<T, L>(s, lo0, lo) && seq_sorted_range::<T, L>(s, lo, hi) && seq_sorted_range::<T, L>(
        s,
        hi,
        hi0,
    )
    requires range_le::<T, L>(s, lo0, lo, lo, hi0) && range_le::<T, L>(s, lo0, hi, hi, hi0)
    ensures seq_sorted_range::<T, L>(s, lo0, hi0)
{
    range_le_sub::<T, L>(s, lo0, lo, lo, hi0, lo0, lo, lo, hi);
    seq_sorted_range_join_le::<T, L>(s, lo0, lo, hi);
    seq_sorted_range_join_le::<T, L>(s, lo0, hi, hi0);
}

lemma pdq_step_left<T, L: SortLess<T>>(less: L, s: Seq<T>, lo0: int, lo: int, mid: int, hi: int, hi0: int)
    requires L::ordered() && 0 <= lo0 && lo0 <= lo && lo <= mid && mid < hi && hi <= hi0 && hi0 <= s.len()
    requires seq_sorted_range::<T, L>(s, lo0, lo) && seq_sorted_range::<T, L>(s, lo, mid) && seq_sorted_range::<T, L>(
        s,
        hi,
        hi0,
    )
    requires range_le::<T, L>(s, lo0, lo, lo, hi0) && range_le::<T, L>(s, lo0, hi, hi, hi0)
    requires range_lt_elem::<T, L>(s, lo, mid, mid) && elem_le_range::<T, L>(s, mid, mid + 1, hi)
    ensures seq_sorted_range::<T, L>(s, lo0, mid + 1)
    ensures range_le::<T, L>(s, lo0, mid + 1, mid + 1, hi0)
    ensures range_le::<T, L>(s, lo0, hi, hi, hi0)
{
    range_le_from_piv::<T, L>(less, s, lo, mid, hi);
    range_le_sub::<T, L>(s, lo0, lo, lo, hi0, lo0, lo, lo, mid);
    seq_sorted_range_join_le::<T, L>(s, lo0, lo, mid);
    range_le_sub::<T, L>(s, lo0, lo, lo, hi0, lo0, lo, mid, mid + 1);
    range_le_sub::<T, L>(s, lo, mid, mid, hi, lo, mid, mid, mid + 1);
    range_le_join_left::<T, L>(s, lo0, lo, mid, mid, mid + 1);
    seq_sorted_range_small::<T, L>(s, mid, mid + 1);
    seq_sorted_range_join_le::<T, L>(s, lo0, mid, mid + 1);
    range_le_sub::<T, L>(s, lo0, lo, lo, hi0, lo0, lo, mid + 1, hi0);
    range_le_sub::<T, L>(s, lo0, hi, hi, hi0, lo, mid + 1, hi, hi0);
    range_le_join_right::<T, L>(s, lo, mid + 1, mid + 1, hi, hi0);
    range_le_join_left::<T, L>(s, lo0, lo, mid + 1, mid + 1, hi0);
}

lemma pdq_step_right<T, L: SortLess<T>>(less: L, s: Seq<T>, lo0: int, lo: int, mid: int, hi: int, hi0: int)
    requires L::ordered() && 0 <= lo0 && lo0 <= lo && lo <= mid && mid < hi && hi <= hi0 && hi0 <= s.len()
    requires seq_sorted_range::<T, L>(s, lo0, lo) && seq_sorted_range::<T, L>(s, mid + 1, hi) && seq_sorted_range::<
        T,
        L
    >(s, hi, hi0)
    requires range_le::<T, L>(s, lo0, lo, lo, hi0) && range_le::<T, L>(s, lo0, hi, hi, hi0)
    requires range_lt_elem::<T, L>(s, lo, mid, mid) && elem_le_range::<T, L>(s, mid, mid + 1, hi)
    ensures seq_sorted_range::<T, L>(s, mid, hi0)
    ensures range_le::<T, L>(s, lo0, mid, mid, hi0)
    ensures range_le::<T, L>(s, lo0, lo, lo, hi0)
{
    range_le_from_piv::<T, L>(less, s, lo, mid, hi);
    seq_sorted_range_small::<T, L>(s, mid, mid + 1);
    range_le_sub::<T, L>(s, lo, mid + 1, mid + 1, hi, mid, mid + 1, mid + 1, hi);
    seq_sorted_range_join_le::<T, L>(s, mid, mid + 1, hi);
    range_le_sub::<T, L>(s, lo0, hi, hi, hi0, mid, hi, hi, hi0);
    seq_sorted_range_join_le::<T, L>(s, mid, hi, hi0);
    range_le_sub::<T, L>(s, lo0, lo, lo, hi0, lo0, lo, mid, hi0);
    range_le_sub::<T, L>(s, lo0, hi, hi, hi0, lo, mid, hi, hi0);
    range_le_join_right::<T, L>(s, lo, mid, mid, hi, hi0);
    range_le_join_left::<T, L>(s, lo0, lo, mid, mid, hi0);
}

lemma pdq_keep_cf<T, L: SortLess<T>>(
    s: Seq<T>,
    sb: Seq<T>,
    s0: Seq<T>,
    lo0: int,
    lo: int,
    hi: int,
    hi0: int,
    has_pred: bool,
    pred: int,
)
    requires 0 <= lo0 && lo0 <= lo && lo <= hi && hi <= hi0 && hi0 <= s0.len()
    requires has_pred ==> 0 <= pred && pred < lo
    requires cell_free::<T>() ==> seq_perm(s, sb) && seq_perm(sb, s0)
    requires cell_free::<T>() ==> seq_eq_outside(s, sb, lo, hi) && seq_eq_outside(sb, s0, lo0, hi0)
    requires cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(sb, lo0, lo) && seq_sorted_range::<T, L>(
        sb,
        hi,
        hi0,
    )
    requires cell_free::<T>() && L::ordered() ==> range_le::<T, L>(sb, lo0, lo, lo, hi0) && range_le::<T, L>(
        sb,
        lo0,
        hi,
        hi,
        hi0,
    )
    requires cell_free::<T>() && L::ordered() && has_pred ==> elem_le_range::<T, L>(sb, pred, lo, hi)
    ensures cell_free::<T>() ==> seq_perm(s, s0) && seq_eq_outside(s, s0, lo0, hi0)
    ensures cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(s, lo0, lo) && seq_sorted_range::<T, L>(
        s,
        hi,
        hi0,
    )
    ensures cell_free::<T>() && L::ordered() ==> range_le::<T, L>(s, lo0, lo, lo, hi0) && range_le::<T, L>(
        s,
        lo0,
        hi,
        hi,
        hi0,
    )
    ensures cell_free::<T>() && L::ordered() && has_pred ==> elem_le_range::<T, L>(s, pred, lo, hi)
{
    if cell_free::<T>() {
        if L::ordered() {
            pdq_keep_outer::<T, L>(s, sb, s0, lo0, lo, hi, hi0, has_pred, pred);
        } else {
            seq_perm_trans(s, sb, s0);
            seq_eq_outside_widen(s, sb, lo, hi, lo0, hi0);
            seq_eq_outside_trans(s, sb, s0, lo0, hi0);
        }
    }
}

lemma pdq_finish_cf<T, L: SortLess<T>>(s: Seq<T>, lo0: int, lo: int, hi: int, hi0: int)
    requires 0 <= lo0 && lo0 <= lo && lo <= hi && hi <= hi0 && hi0 <= s.len()
    requires cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(s, lo0, lo) && seq_sorted_range::<T, L>(
        s,
        lo,
        hi,
    ) && seq_sorted_range::<T, L>(s, hi, hi0)
    requires cell_free::<T>() && L::ordered() ==> range_le::<T, L>(s, lo0, lo, lo, hi0) && range_le::<T, L>(
        s,
        lo0,
        hi,
        hi,
        hi0,
    )
    ensures cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(s, lo0, hi0)
{
    if cell_free::<T>() && L::ordered() {
        pdq_finish::<T, L>(s, lo0, lo, hi, hi0);
    }
}

lemma pdq_eq_step_cf<T, L: SortLess<T>>(
    less: L,
    s: Seq<T>,
    sb: Seq<T>,
    s0: Seq<T>,
    lo0: int,
    lo: int,
    lo2: int,
    hi: int,
    hi0: int,
    pred: int,
)
    requires 0 <= pred && pred < lo && lo0 <= lo && lo < lo2 && lo2 <= hi && hi <= hi0 && hi0 <= s0.len()
    requires cell_free::<T>() ==> seq_perm(s, sb) && seq_perm(sb, s0)
    requires cell_free::<T>() ==> seq_eq_outside(s, sb, lo, hi) && seq_eq_outside(sb, s0, lo0, hi0)
    requires cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(sb, lo0, lo) && seq_sorted_range::<T, L>(
        sb,
        hi,
        hi0,
    )
    requires cell_free::<T>() && L::ordered() ==> range_le::<T, L>(sb, lo0, lo, lo, hi0) && range_le::<T, L>(
        sb,
        lo0,
        hi,
        hi,
        hi0,
    )
    requires cell_free::<T>() && L::ordered() ==> elem_le_range::<T, L>(sb, pred, lo, hi) && !L::lt_spec(
        &sb[pred],
        &s[lo],
    )
    requires cell_free::<T>() && L::ordered() ==> forall q in lo..lo2 { !L::lt_spec(&s[lo], &s[q]) } && forall q in lo2..hi {
        L::lt_spec(&s[lo], &s[q])
    }
    ensures cell_free::<T>() ==> seq_perm(s, s0) && seq_eq_outside(s, s0, lo0, hi0)
    ensures cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(s, lo0, lo2) && seq_sorted_range::<T, L>(
        s,
        hi,
        hi0,
    )
    ensures cell_free::<T>() && L::ordered() ==> range_le::<T, L>(s, lo0, lo2, lo2, hi0) && range_le::<T, L>(
        s,
        lo0,
        hi,
        hi,
        hi0,
    )
    ensures cell_free::<T>() && L::ordered() ==> elem_le_range::<T, L>(s, pred, lo2, hi)
{
    if cell_free::<T>() {
        if L::ordered() {
            pdq_keep_outer::<T, L>(s, sb, s0, lo0, lo, hi, hi0, true, pred);
            seq_eq_outside_at(s, sb, lo, hi, pred);
            equal_prefix_facts::<T, L>(less, s, pred, lo, lo2, hi);
            range_le_sub::<T, L>(s, lo0, lo, lo, hi0, lo0, lo, lo, lo2);
            seq_sorted_range_join_le::<T, L>(s, lo0, lo, lo2);
            range_le_sub::<T, L>(s, lo0, lo, lo, hi0, lo0, lo, lo2, hi0);
            range_le_sub::<T, L>(s, lo0, hi, hi, hi0, lo, lo2, hi, hi0);
            range_le_join_right::<T, L>(s, lo, lo2, lo2, hi, hi0);
            range_le_join_left::<T, L>(s, lo0, lo, lo2, lo2, hi0);
        } else {
            seq_perm_trans(s, sb, s0);
            seq_eq_outside_widen(s, sb, lo, hi, lo0, hi0);
            seq_eq_outside_trans(s, sb, s0, lo0, hi0);
        }
    }
}

lemma elem_le_range_eq_outside<T, L: SortLess<T>>(s: Seq<T>, sb: Seq<T>, lo: int, mid: int, hi: int)
    requires 0 <= lo && lo <= mid && mid < hi && hi <= sb.len() && s.len() == sb.len()
    requires seq_eq_outside(s, sb, lo, mid) && elem_le_range::<T, L>(sb, mid, mid + 1, hi)
    ensures elem_le_range::<T, L>(s, mid, mid + 1, hi)
{
    seq_eq_outside_at(s, sb, lo, mid, mid);
}

lemma range_lt_elem_eq_outside<T, L: SortLess<T>>(s: Seq<T>, sb: Seq<T>, lo: int, mid: int, hi: int)
    requires 0 <= lo && lo <= mid && mid < hi && hi <= sb.len() && s.len() == sb.len()
    requires seq_eq_outside(s, sb, mid + 1, hi) && range_lt_elem::<T, L>(sb, lo, mid, mid)
    ensures range_lt_elem::<T, L>(s, lo, mid, mid)
{
    seq_eq_outside_at(s, sb, mid + 1, hi, mid);
}

lemma pdq_left_cf<T, L: SortLess<T>>(
    less: L,
    s: Seq<T>,
    sb: Seq<T>,
    s0: Seq<T>,
    lo0: int,
    lo: int,
    mid: int,
    hi: int,
    hi0: int,
    has_pred: bool,
    pred: int,
)
    requires 0 <= lo0 && lo0 <= lo && lo <= mid && mid < hi && hi <= hi0 && hi0 <= s0.len()
    requires has_pred ==> 0 <= pred && pred < lo
    requires cell_free::<T>() ==> seq_perm(s, sb) && seq_perm(sb, s0)
    requires cell_free::<T>() ==> seq_eq_outside(s, sb, lo, mid) && seq_eq_outside(sb, s0, lo0, hi0)
    requires cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(sb, lo0, lo) && seq_sorted_range::<T, L>(
        s,
        lo,
        mid,
    ) && seq_sorted_range::<T, L>(sb, hi, hi0)
    requires cell_free::<T>() && L::ordered() ==> range_le::<T, L>(sb, lo0, lo, lo, hi0) && range_le::<T, L>(
        sb,
        lo0,
        hi,
        hi,
        hi0,
    )
    requires cell_free::<T>() && L::ordered() ==> range_lt_elem::<T, L>(sb, lo, mid, mid) && elem_le_range::<T, L>(
        sb,
        mid,
        mid + 1,
        hi,
    )
    requires cell_free::<T>() && L::ordered() && has_pred ==> elem_le_range::<T, L>(sb, pred, lo, hi)
    ensures cell_free::<T>() ==> seq_perm(s, s0) && seq_eq_outside(s, s0, lo0, hi0)
    ensures cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(s, lo0, mid + 1) && seq_sorted_range::<T, L>(
        s,
        hi,
        hi0,
    )
    ensures cell_free::<T>() && L::ordered() ==> range_le::<T, L>(s, lo0, mid + 1, mid + 1, hi0) && range_le::<T, L>(
        s,
        lo0,
        hi,
        hi,
        hi0,
    )
    ensures cell_free::<T>() && L::ordered() ==> elem_le_range::<T, L>(s, mid, mid + 1, hi)
{
    if cell_free::<T>() {
        seq_eq_outside_widen(s, sb, lo, mid, lo, hi);
        if L::ordered() {
            pdq_keep_outer::<T, L>(s, sb, s0, lo0, lo, hi, hi0, has_pred, pred);
            range_lt_elem_perm::<T, L>(s, sb, lo, mid, mid);
            elem_le_range_eq_outside::<T, L>(s, sb, lo, mid, hi);
            pdq_step_left::<T, L>(less, s, lo0, lo, mid, hi, hi0);
        } else {
            seq_perm_trans(s, sb, s0);
            seq_eq_outside_widen(s, sb, lo, mid, lo0, hi0);
            seq_eq_outside_trans(s, sb, s0, lo0, hi0);
        }
    }
}

lemma pdq_right_cf<T, L: SortLess<T>>(
    less: L,
    s: Seq<T>,
    sb: Seq<T>,
    s0: Seq<T>,
    lo0: int,
    lo: int,
    mid: int,
    hi: int,
    hi0: int,
    has_pred: bool,
    pred: int,
)
    requires 0 <= lo0 && lo0 <= lo && lo <= mid && mid < hi && hi <= hi0 && hi0 <= s0.len()
    requires has_pred ==> 0 <= pred && pred < lo
    requires cell_free::<T>() ==> seq_perm(s, sb) && seq_perm(sb, s0)
    requires cell_free::<T>() ==> seq_eq_outside(s, sb, mid + 1, hi) && seq_eq_outside(sb, s0, lo0, hi0)
    requires cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(sb, lo0, lo) && seq_sorted_range::<T, L>(
        s,
        mid + 1,
        hi,
    ) && seq_sorted_range::<T, L>(sb, hi, hi0)
    requires cell_free::<T>() && L::ordered() ==> range_le::<T, L>(sb, lo0, lo, lo, hi0) && range_le::<T, L>(
        sb,
        lo0,
        hi,
        hi,
        hi0,
    )
    requires cell_free::<T>() && L::ordered() ==> range_lt_elem::<T, L>(sb, lo, mid, mid) && elem_le_range::<T, L>(
        sb,
        mid,
        mid + 1,
        hi,
    )
    requires cell_free::<T>() && L::ordered() && has_pred ==> elem_le_range::<T, L>(sb, pred, lo, hi)
    ensures cell_free::<T>() ==> seq_perm(s, s0) && seq_eq_outside(s, s0, lo0, hi0)
    ensures cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(s, lo0, lo) && seq_sorted_range::<T, L>(
        s,
        mid,
        hi0,
    )
    ensures cell_free::<T>() && L::ordered() ==> range_le::<T, L>(s, lo0, lo, lo, hi0) && range_le::<T, L>(
        s,
        lo0,
        mid,
        mid,
        hi0,
    )
    ensures cell_free::<T>() && L::ordered() && has_pred ==> elem_le_range::<T, L>(s, pred, lo, mid)
{
    if cell_free::<T>() {
        seq_eq_outside_widen(s, sb, mid + 1, hi, lo, hi);
        if L::ordered() {
            pdq_keep_outer::<T, L>(s, sb, s0, lo0, lo, hi, hi0, has_pred, pred);
            elem_le_range_perm::<T, L>(s, sb, mid, mid + 1, hi);
            range_lt_elem_eq_outside::<T, L>(s, sb, lo, mid, hi);
            pdq_step_right::<T, L>(less, s, lo0, lo, mid, hi, hi0);
            if has_pred {
                assert elem_le_range::<T, L>(s, pred, lo, mid) by {};
            }
        } else {
            seq_perm_trans(s, sb, s0);
            seq_eq_outside_widen(s, sb, mid + 1, hi, lo0, hi0);
            seq_eq_outside_trans(s, sb, s0, lo0, hi0);
        }
    }
}

lemma elem_le_sub_cf<T, L: SortLess<T>>(s: Seq<T>, pred: int, lo: int, mid: int, hi: int)
    requires 0 <= pred && pred < lo && lo <= mid && mid <= hi && hi <= s.len()
    requires cell_free::<T>() && L::ordered() ==> elem_le_range::<T, L>(s, pred, lo, hi)
    ensures cell_free::<T>() && L::ordered() ==> elem_le_range::<T, L>(s, pred, lo, mid)
{}

@noinline
fn pdq_fallback<T, L: SortLess<T>>(v: []mut T, lo: usize, hi: usize, less: L)
    requires lo <= hi && hi <= v.len()
    ensures v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    ensures cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), lo as int, hi as int)
    panics if true
{
    if hi > isize::MAX as usize {
        pdq_heapsort(v, lo, hi, less);
        return;
    }
    if sizeof(T) == 0 {
        stable_powersort(v, lo, hi, less, unsafe SliceMut::<T> { ptr: null, len: 0 });
        return;
    }
    let mut stack: [u64; 512] = [0; 512];
    let buf_ptr = ((&mut stack[0]) as *mut u64) as *mut T;
    let room: usize = if alignof(T) <= 8 {
        STABLE_STACK_BYTES / sizeof(T)
    } else {
        0
    };
    let buf = unsafe SliceMut::<T> { ptr: buf_ptr, len: room };
    stable_powersort(v, lo, hi, less, buf);
}

// Pattern-defeating quicksort (`pdqsort`) on `v[lo0..hi0]` with bad-partition budget `limit0`.
// Detects already-sorted / reverse runs, uses equal-element left partitioning when `has_pred0`
// bounds `v[lo0..hi0]` from below by `v[pred0]`, and falls back to heapsort when `limit0 == 0`.
fn sort_pdq<T, L: SortLess<T>>(v: []mut T, lo0: usize, hi0: usize, less: L, has_pred0: bool, pred0: usize, limit0: u32)
    requires lo0 <= hi0 && hi0 <= v.len() && (!has_pred0 || pred0 < lo0)
    requires cell_free::<T>() && L::ordered() && has_pred0 ==> elem_le_range::<T, L>(
        v.view(),
        pred0 as int,
        lo0 as int,
        hi0 as int,
    )
    ensures v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> seq_eq_outside(v.view(), old(v.view()), lo0 as int, hi0 as int)
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    ensures cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), lo0 as int, hi0 as int)
    decreases hi0 as int - lo0 as int
    panics if true
{
    ghost let s0 = v.view();
    seq_perm_refl(s0);
    seq_eq_outside_refl(s0, lo0 as int, hi0 as int);
    seq_sorted_range_small::<T, L>(s0, lo0 as int, lo0 as int);
    seq_sorted_range_small::<T, L>(s0, hi0 as int, hi0 as int);
    range_le_empty::<T, L>(s0, lo0 as int, lo0 as int, lo0 as int, hi0 as int);
    range_le_empty::<T, L>(s0, lo0 as int, hi0 as int, hi0 as int, hi0 as int);
    let mut lo = lo0;
    let mut hi = hi0;
    let mut has_pred = has_pred0;
    let mut pred = pred0;
    let mut limit = limit0;
    let mut was_balanced = true;
    let mut was_partitioned = true;
    while lo < hi
        invariant lo0 <= lo && lo <= hi && hi <= hi0 && hi0 <= v.len()
        invariant !has_pred || pred < lo
        invariant v.view().len() == s0.len()
        invariant cell_free::<T>() ==> seq_eq_outside(v.view(), s0, lo0 as int, hi0 as int)
        invariant cell_free::<T>() ==> seq_perm(v.view(), s0)
        invariant cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), lo0 as int, lo as int)
        invariant cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), hi as int, hi0 as int)
        invariant cell_free::<T>() && L::ordered() ==> range_le::<T, L>(
            v.view(),
            lo0 as int,
            lo as int,
            lo as int,
            hi0 as int,
        )
        invariant cell_free::<T>() && L::ordered() ==> range_le::<T, L>(
            v.view(),
            lo0 as int,
            hi as int,
            hi as int,
            hi0 as int,
        )
        invariant cell_free::<T>() && L::ordered() && has_pred ==> elem_le_range::<T, L>(
            v.view(),
            pred as int,
            lo as int,
            hi as int,
        )
        decreases hi as int - lo as int
    {
        let n = hi - lo;
        if n <= SORT_INSERTION_MAX {
            ghost let sb = v.view();
            sort_insertion(v, lo, hi, less);
            pdq_keep_cf::<T, L>(v.view(), sb, s0, lo0 as int, lo as int, hi as int, hi0 as int, has_pred, pred as int);
            pdq_finish_cf::<T, L>(v.view(), lo0 as int, lo as int, hi as int, hi0 as int);
            return;
        }
        if limit == 0 {
            ghost let sb = v.view();
            pdq_fallback(v, lo, hi, less);
            pdq_keep_cf::<T, L>(v.view(), sb, s0, lo0 as int, lo as int, hi as int, hi0 as int, has_pred, pred as int);
            pdq_finish_cf::<T, L>(v.view(), lo0 as int, lo as int, hi as int, hi0 as int);
            return;
        }
        if !was_balanced {
            ghost let sb = v.view();
            sort_break_patterns(v, lo, hi);
            pdq_keep_cf::<T, L>(v.view(), sb, s0, lo0 as int, lo as int, hi as int, hi0 as int, has_pred, pred as int);
            limit -= 1;
        }
        let (pi0, swaps) = sort_choose_pivot(v, lo, hi, less);
        let mut pi = pi0;
        let mut likely_sorted = swaps == 0;
        if swaps >= SORT_PIVOT_SWAPS_MAX {
            ghost let sb = v.view();
            seq_reverse_slice(v, lo, hi);
            seq_eq_outside_from_take_skip(v.view(), sb, lo as int, hi as int);
            pdq_keep_cf::<T, L>(v.view(), sb, s0, lo0 as int, lo as int, hi as int, hi0 as int, has_pred, pred as int);
            pi = lo + (hi - 1 - pi0);
            likely_sorted = true;
        }
        if was_balanced && was_partitioned && likely_sorted {
            ghost let sb = v.view();
            let done = sort_partial_insertion(v, lo, hi, less);
            pdq_keep_cf::<T, L>(v.view(), sb, s0, lo0 as int, lo as int, hi as int, hi0 as int, has_pred, pred as int);
            if done {
                pdq_finish_cf::<T, L>(v.view(), lo0 as int, lo as int, hi as int, hi0 as int);
                return;
            }
        }
        if has_pred && !less.lt(&unsafe v.ptr[pred], &unsafe v.ptr[pi]) {
            ghost let sb = v.view();
            let k = sort_partition_equal(v, lo, hi, pi, less);
            pdq_eq_step_cf::<T, L>(
                less,
                v.view(),
                sb,
                s0,
                lo0 as int,
                lo as int,
                (lo + k) as int,
                hi as int,
                hi0 as int,
                pred as int,
            );
            lo += k;
            continue;
        }
        ghost let sb_part = v.view();
        let (mid, part) = sort_partition_by(v, lo, hi, pi, less, false);
        pdq_keep_cf::<T, L>(v.view(), sb_part, s0, lo0 as int, lo as int, hi as int, hi0 as int, has_pred, pred as int);
        let left_n = mid - lo;
        let right_n = hi - mid - 1;
        was_balanced = left_n.min(right_n) >= n / 8;
        was_partitioned = part;
        if left_n < right_n {
            ghost let sb_rec = v.view();
            if has_pred {
                elem_le_sub_cf::<T, L>(v.view(), pred as int, lo as int, mid as int, hi as int);
            }
            sort_pdq(v, lo, mid, less, has_pred, pred, limit);
            pdq_left_cf::<T, L>(
                less,
                v.view(),
                sb_rec,
                s0,
                lo0 as int,
                lo as int,
                mid as int,
                hi as int,
                hi0 as int,
                has_pred,
                pred as int,
            );
            has_pred = true;
            pred = mid;
            lo = mid + 1;
        } else {
            ghost let sb_rec = v.view();
            sort_pdq(v, mid + 1, hi, less, true, mid, limit);
            pdq_right_cf::<T, L>(
                less,
                v.view(),
                sb_rec,
                s0,
                lo0 as int,
                lo as int,
                mid as int,
                hi as int,
                hi0 as int,
                has_pred,
                pred as int,
            );
            hi = mid;
        }
    }
    seq_sorted_range_small::<T, L>(v.view(), lo as int, hi as int);
    pdq_finish_cf::<T, L>(v.view(), lo0 as int, lo as int, hi as int, hi0 as int);
}

fn sort_unstable<T, L: SortLess<T>>(v: []mut T, lo: usize, hi: usize, less: L)
    requires lo <= hi && hi <= v.len()
    ensures v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    ensures cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), lo as int, hi as int)
    panics if true
{
    let n = hi - lo;
    if n < 2 {
        seq_perm_refl(v.view());
        seq_eq_outside_refl(v.view(), lo as int, hi as int);
        seq_sorted_range_small::<T, L>(v.view(), lo as int, hi as int);
        return;
    }
    let limit = 64 - (n as u64).leading_zeros() as u32;
    sort_pdq(v, lo, hi, less, false, 0, limit);
}

@opaque
spec fn merge_perm<T>(
    orig_a: Seq<T>,
    orig_b: Seq<T>,
    d: Seq<T>,
    d0: int,
    out_lo: int,
    out_hi: int,
    l: int,
    hl: int,
    r: int,
    hr: int,
) bool
    requires 0 <= d0 && d0 <= out_lo && out_lo <= out_hi && out_hi <= d0 + orig_a.len() + orig_b.len() && d0 + orig_a.len() + orig_b.len() <= d.len()
    requires 0 <= l && l <= hl && hl <= orig_a.len() && 0 <= r && r <= hr && hr <= orig_b.len()
{
    let cur = d.subrange(d0, out_lo).concat(orig_a.subrange(l, hl)).concat(orig_b.subrange(r, hr)).concat(
        d.subrange(out_hi, d0 + orig_a.len() + orig_b.len()),
    );
    return seq_perm(cur, orig_a.concat(orig_b));
}

@opaque
spec fn merge_stable<T, L: SortLess<T>>(
    orig_a: Seq<T>,
    orig_b: Seq<T>,
    d: Seq<T>,
    d0: int,
    out_lo: int,
    out_hi: int,
    l: int,
    hl: int,
    r: int,
    hr: int,
) bool
    requires 0 <= d0 && d0 <= out_lo && out_lo <= out_hi && out_hi <= d0 + orig_a.len() + orig_b.len() && d0 + orig_a.len() + orig_b.len() <= d.len()
    requires 0 <= l && l <= hl && hl <= orig_a.len() && 0 <= r && r <= hr && hr <= orig_b.len()
{
    let cur = d.subrange(d0, out_lo).concat(orig_a.subrange(l, hl)).concat(orig_b.subrange(r, hr)).concat(
        d.subrange(out_hi, d0 + orig_a.len() + orig_b.len()),
    );
    return seq_stable_less::<T, L>(cur, orig_a.concat(orig_b));
}

@opaque
spec fn merge_lo_ok<T, L: SortLess<T>>(
    orig_a: Seq<T>,
    orig_b: Seq<T>,
    d: Seq<T>,
    d0: int,
    out_lo: int,
    l: int,
    hl: int,
    r: int,
    hr: int,
) bool
    requires 0 <= d0 && d0 <= out_lo && out_lo <= d0 + orig_a.len() + orig_b.len() && d0 + orig_a.len() + orig_b.len() <= d.len()
    requires 0 <= l && l <= hl && hl <= orig_a.len() && 0 <= r && r <= hr && hr <= orig_b.len()
{
    if out_lo == d0 {
        return true;
    }
    return (l == hl || !L::lt_spec(&orig_a[l], &d[out_lo - 1])) && (r == hr || !L::lt_spec(&orig_b[r], &d[out_lo - 1]));
}

@opaque
spec fn merge_hi_ok<T, L: SortLess<T>>(
    orig_a: Seq<T>,
    orig_b: Seq<T>,
    d: Seq<T>,
    d0: int,
    out_hi: int,
    l: int,
    hl: int,
    r: int,
    hr: int,
) bool
    requires 0 <= d0 && d0 <= out_hi && out_hi <= d0 + orig_a.len() + orig_b.len() && d0 + orig_a.len() + orig_b.len() <= d.len()
    requires 0 <= l && l <= hl && hl <= orig_a.len() && 0 <= r && r <= hr && hr <= orig_b.len()
{
    if out_hi == d0 + orig_a.len() + orig_b.len() {
        return true;
    }
    return (l == hl || !L::lt_spec(&d[out_hi], &orig_a[hl - 1])) && (r == hr || !L::lt_spec(&d[out_hi], &orig_b[hr - 1]));
}

lemma merge_perm_init<T>(orig_a: Seq<T>, orig_b: Seq<T>, d: Seq<T>, d0: int)
    requires 0 <= d0 && d0 + orig_a.len() + orig_b.len() <= d.len()
    ensures merge_perm(orig_a, orig_b, d, d0, d0, d0 + orig_a.len() + orig_b.len(), 0, orig_a.len(), 0, orig_b.len())
{
    let la = orig_a.len();
    let lb = orig_b.len();
    let orig = orig_a.concat(orig_b);
    let e = Seq::<T>::empty();
    assert d.subrange(d0, d0) == e && d.subrange(d0 + la + lb, d0 + la + lb) == e by {};
    assert orig_a.subrange(0, la) == orig_a && orig_b.subrange(0, lb) == orig_b by {};
    assert e.concat(orig_a).concat(orig_b).concat(e) == orig by {};
    seq_perm_refl(orig);
}

lemma merge_stable_init<T, L: SortLess<T>>(orig_a: Seq<T>, orig_b: Seq<T>, d: Seq<T>, d0: int)
    requires 0 <= d0 && d0 + orig_a.len() + orig_b.len() <= d.len()
    ensures merge_stable::<T, L>(
        orig_a,
        orig_b,
        d,
        d0,
        d0,
        d0 + orig_a.len() + orig_b.len(),
        0,
        orig_a.len(),
        0,
        orig_b.len(),
    )
{
    let la = orig_a.len();
    let lb = orig_b.len();
    let orig = orig_a.concat(orig_b);
    let e = Seq::<T>::empty();
    assert d.subrange(d0, d0) == e && d.subrange(d0 + la + lb, d0 + la + lb) == e by {};
    assert orig_a.subrange(0, la) == orig_a && orig_b.subrange(0, lb) == orig_b by {};
    assert e.concat(orig_a).concat(orig_b).concat(e) == orig by {};
    seq_stable_less_refl::<T, L>(orig);
}

lemma merge_lo_init<T, L: SortLess<T>>(orig_a: Seq<T>, orig_b: Seq<T>, d: Seq<T>, d0: int)
    requires 0 <= d0 && d0 + orig_a.len() + orig_b.len() <= d.len()
    ensures merge_lo_ok::<T, L>(orig_a, orig_b, d, d0, d0, 0, orig_a.len(), 0, orig_b.len())
{}

lemma merge_hi_init<T, L: SortLess<T>>(orig_a: Seq<T>, orig_b: Seq<T>, d: Seq<T>, d0: int)
    requires 0 <= d0 && d0 + orig_a.len() + orig_b.len() <= d.len()
    ensures merge_hi_ok::<T, L>(
        orig_a,
        orig_b,
        d,
        d0,
        d0 + orig_a.len() + orig_b.len(),
        0,
        orig_a.len(),
        0,
        orig_b.len(),
    )
{}

lemma merge_state_init<T, L: SortLess<T>>(orig_a: Seq<T>, orig_b: Seq<T>, d: Seq<T>, d0: int, ordered_ok: bool)
    requires 0 <= d0 && d0 + orig_a.len() + orig_b.len() <= d.len()
    ensures merge_perm(orig_a, orig_b, d, d0, d0, d0 + orig_a.len() + orig_b.len(), 0, orig_a.len(), 0, orig_b.len())
    ensures ordered_ok ==> merge_stable::<T, L>(
        orig_a,
        orig_b,
        d,
        d0,
        d0,
        d0 + orig_a.len() + orig_b.len(),
        0,
        orig_a.len(),
        0,
        orig_b.len(),
    )
    ensures ordered_ok ==> seq_sorted_range::<T, L>(d, d0, d0) && seq_sorted_range::<T, L>(
        d,
        d0 + orig_a.len() + orig_b.len(),
        d0 + orig_a.len() + orig_b.len(),
    )
    ensures ordered_ok ==> merge_lo_ok::<T, L>(orig_a, orig_b, d, d0, d0, 0, orig_a.len(), 0, orig_b.len())
    ensures ordered_ok ==> merge_hi_ok::<T, L>(
        orig_a,
        orig_b,
        d,
        d0,
        d0 + orig_a.len() + orig_b.len(),
        0,
        orig_a.len(),
        0,
        orig_b.len(),
    )
{
    merge_perm_init(orig_a, orig_b, d, d0);
    if ordered_ok {
        let end = d0 + orig_a.len() + orig_b.len();
        merge_stable_init::<T, L>(orig_a, orig_b, d, d0);
        seq_sorted_range_small::<T, L>(d, d0, d0);
        seq_sorted_range_small::<T, L>(d, end, end);
        merge_lo_init::<T, L>(orig_a, orig_b, d, d0);
        merge_hi_init::<T, L>(orig_a, orig_b, d, d0);
    }
}

lemma merge_step_front_perm<T>(f: Seq<T>, ml: Seq<T>, mr: Seq<T>, b: Seq<T>, take_b: bool)
    requires if take_b {
        mr.len() > 0
    } else {
        ml.len() > 0
    }
    ensures !take_b ==> f.push(ml[0]).concat(ml.skip(1)).concat(mr).concat(b) == f.concat(ml).concat(mr).concat(b)
    ensures take_b && ml.len() == 0 ==> f.push(mr[0]).concat(ml).concat(mr.skip(1)).concat(b) == f.concat(ml).concat(mr).concat(
        b,
    )
    ensures take_b ==> seq_perm(
        f.push(mr[0]).concat(ml).concat(mr.skip(1)).concat(b),
        f.concat(ml).concat(mr).concat(b),
    )
{
    if !take_b {
        assert ml == Seq::<T>::empty().push(ml[0]).concat(ml.skip(1)) by {};
        assert f.push(ml[0]).concat(ml.skip(1)) == f.concat(ml) by {};
    } else if ml.len() == 0 {
        assert mr == Seq::<T>::empty().push(mr[0]).concat(mr.skip(1)) by {};
        assert f.push(mr[0]).concat(ml).concat(mr.skip(1)).concat(b) == f.concat(ml).concat(mr).concat(b) by {};
        seq_perm_refl(f.concat(ml).concat(mr).concat(b));
    } else {
        let one = Seq::<T>::empty().push(mr[0]);
        assert mr == one.concat(mr.skip(1)) by {};
        let c1 = f.push(mr[0]).concat(ml).concat(mr.skip(1)).concat(b);
        let c2 = f.concat(ml).concat(mr).concat(b);
        assert c1 == f.concat(one.concat(ml)).concat(mr.skip(1).concat(b)) by {};
        assert c2 == f.concat(ml.concat(one)).concat(mr.skip(1).concat(b)) by {};
        seq_perm_rotate(ml, one);
        seq_perm_sym(ml.concat(one), one.concat(ml));
        seq_perm_refl(f);
        seq_perm_refl(mr.skip(1).concat(b));
        seq_perm_concat(f, one.concat(ml), f, ml.concat(one));
        seq_perm_concat(f.concat(one.concat(ml)), mr.skip(1).concat(b), f.concat(ml.concat(one)), mr.skip(1).concat(b));
    }
}

lemma merge_step_front_stable<T, L: SortLess<T>>(less: L, f: Seq<T>, ml: Seq<T>, mr: Seq<T>, b: Seq<T>)
    requires L::ordered() && ml.len() > 0 && mr.len() > 0
    requires seq_sorted_range::<T, L>(ml, 0, ml.len())
    requires L::lt_spec(&mr[0], &ml[0])
    ensures seq_stable_less::<T, L>(
        f.push(mr[0]).concat(ml).concat(mr.skip(1)).concat(b),
        f.concat(ml).concat(mr).concat(b),
    )
{
    let one = Seq::<T>::empty().push(mr[0]);
    let c1 = f.push(mr[0]).concat(ml).concat(mr.skip(1)).concat(b);
    let c2 = f.concat(ml).concat(mr).concat(b);
    merge_step_front_perm(f, ml, mr, b, true);
    let mut j: int = 0;
    while j < ml.len() as int
        invariant 0 <= j && j <= ml.len()
        invariant forall q in 0..j { L::lt_spec(&mr[0], &ml[q]) }
        decreases ml.len() as int - j
    {
        seq_sorted_range_pair::<T, L>(less, ml, 0, ml.len(), 0, j);
        if !L::lt_spec(&mr[0], &ml[j]) {
            less.lt_neg_trans(&mr[0], &ml[j], &ml[0]);
        }
        j += 1;
    }
    assert c1 == f.concat(one.concat(ml)).concat(mr.skip(1).concat(b)) by {};
    assert c2 == f.concat(ml.concat(one)).concat(mr.skip(1).concat(b)) by {};
    let n = c2.len() as int;
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n
        invariant forall q in 0..i { seq_filter_less::<T, L>(c1, c2[q]) == seq_filter_less::<T, L>(c2, c2[q]) }
        decreases n - i
    {
        seq_filter_less_concat::<T, L>(f.concat(one.concat(ml)), mr.skip(1).concat(b), c2[i]);
        seq_filter_less_concat::<T, L>(f, one.concat(ml), c2[i]);
        seq_filter_less_concat::<T, L>(f.concat(ml.concat(one)), mr.skip(1).concat(b), c2[i]);
        seq_filter_less_concat::<T, L>(f, ml.concat(one), c2[i]);
        seq_filter_less_swap_disjoint_x::<T, L>(less, ml, one, c2[i]);
        i += 1;
    }
}

lemma merge_step_front_sorted<T, L: SortLess<T>>(
    d0_s: Seq<T>,
    d1_s: Seq<T>,
    d0: int,
    out_lo: int,
    out_hi: int,
    end: int,
    picked: T,
)
    requires 0 <= d0 && d0 <= out_lo && out_lo < out_hi && out_hi <= end && end <= d0_s.len()
    requires d1_s == d0_s.update(out_lo, picked)
    requires seq_sorted_range::<T, L>(d0_s, d0, out_lo) && seq_sorted_range::<T, L>(d0_s, out_hi, end)
    requires out_lo > d0 ==> !L::lt_spec(&picked, &d0_s[out_lo - 1])
    ensures seq_sorted_range::<T, L>(d1_s, d0, out_lo + 1) && seq_sorted_range::<T, L>(d1_s, out_hi, end)
{
    assert forall q in d0..out_lo { d1_s[q] == d0_s[q] } by {};
    assert d1_s[out_lo] == picked by {};
    assert forall q in out_hi..end { d1_s[q] == d0_s[q] } by {};
}

lemma merge_step_front_perm_state<T>(
    orig_a: Seq<T>,
    orig_b: Seq<T>,
    d0_s: Seq<T>,
    d1_s: Seq<T>,
    d0: int,
    out_lo: int,
    out_hi: int,
    l: int,
    hl: int,
    r: int,
    hr: int,
    take_b: bool,
)
    requires 0 <= d0 && d0 <= out_lo && out_lo < out_hi && out_hi <= d0 + orig_a.len() + orig_b.len() && d0 + orig_a.len() + orig_b.len() <= d0_s.len()
    requires 0 <= l && l <= hl && hl <= orig_a.len() && 0 <= r && r <= hr && hr <= orig_b.len()
    requires if take_b {
        r < hr
    } else {
        l < hl
    }
    requires merge_perm(orig_a, orig_b, d0_s, d0, out_lo, out_hi, l, hl, r, hr)
    requires d1_s == d0_s.update(
        out_lo,
        if take_b {
            orig_b[r]
        } else {
            orig_a[l]
        },
    )
    ensures merge_perm(
        orig_a,
        orig_b,
        d1_s,
        d0,
        out_lo + 1,
        out_hi,
        if take_b {
            l
        } else {
            l + 1
        },
        hl,
        if take_b {
            r + 1
        } else {
            r
        },
        hr,
    )
{
    let la = orig_a.len();
    let lb = orig_b.len();
    let f = d0_s.subrange(d0, out_lo);
    let ml = orig_a.subrange(l, hl);
    let mr = orig_b.subrange(r, hr);
    let b = d0_s.subrange(out_hi, d0 + la + lb);
    let picked = if take_b {
        orig_b[r]
    } else {
        orig_a[l]
    };
    assert d1_s.subrange(d0, out_lo + 1) == f.push(picked) && d1_s.subrange(out_hi, d0 + la + lb) == b by {};
    if take_b {
        assert mr.skip(1) == orig_b.subrange(r + 1, hr) by {};
    } else {
        assert ml.skip(1) == orig_a.subrange(l + 1, hl) by {};
    }
    merge_step_front_perm(f, ml, mr, b, take_b);
    if take_b && l < hl {
        seq_perm_trans(
            f.push(mr[0]).concat(ml).concat(mr.skip(1)).concat(b),
            f.concat(ml).concat(mr).concat(b),
            orig_a.concat(orig_b),
        );
    }
}

lemma merge_step_front_stable_state<T, L: SortLess<T>>(
    less: L,
    orig_a: Seq<T>,
    orig_b: Seq<T>,
    d0_s: Seq<T>,
    d1_s: Seq<T>,
    d0: int,
    out_lo: int,
    out_hi: int,
    l: int,
    hl: int,
    r: int,
    hr: int,
    take_b: bool,
)
    requires 0 <= d0 && d0 <= out_lo && out_lo < out_hi && out_hi <= d0 + orig_a.len() + orig_b.len() && d0 + orig_a.len() + orig_b.len() <= d0_s.len()
    requires 0 <= l && l <= hl && hl <= orig_a.len() && 0 <= r && r <= hr && hr <= orig_b.len()
    requires if take_b {
        r < hr
    } else {
        l < hl
    }
    requires L::ordered() && seq_sorted_range::<T, L>(orig_a, 0, orig_a.len())
    requires l < hl && r < hr ==> take_b == L::lt_spec(&orig_b[r], &orig_a[l])
    requires merge_stable::<T, L>(orig_a, orig_b, d0_s, d0, out_lo, out_hi, l, hl, r, hr)
    requires d1_s == d0_s.update(
        out_lo,
        if take_b {
            orig_b[r]
        } else {
            orig_a[l]
        },
    )
    ensures merge_stable::<T, L>(
        orig_a,
        orig_b,
        d1_s,
        d0,
        out_lo + 1,
        out_hi,
        if take_b {
            l
        } else {
            l + 1
        },
        hl,
        if take_b {
            r + 1
        } else {
            r
        },
        hr,
    )
{
    let la = orig_a.len();
    let lb = orig_b.len();
    let f = d0_s.subrange(d0, out_lo);
    let ml = orig_a.subrange(l, hl);
    let mr = orig_b.subrange(r, hr);
    let b = d0_s.subrange(out_hi, d0 + la + lb);
    let picked = if take_b {
        orig_b[r]
    } else {
        orig_a[l]
    };
    assert d1_s.subrange(d0, out_lo + 1) == f.push(picked) && d1_s.subrange(out_hi, d0 + la + lb) == b by {};
    if take_b {
        assert mr.skip(1) == orig_b.subrange(r + 1, hr) by {};
    } else {
        assert ml.skip(1) == orig_a.subrange(l + 1, hl) by {};
    }
    merge_step_front_perm(f, ml, mr, b, take_b);
    if take_b && l < hl {
        seq_sorted_subrange_zero::<T, L>(orig_a, l, hl);
        merge_step_front_stable::<T, L>(less, f, ml, mr, b);
        seq_stable_less_trans::<T, L>(
            f.push(mr[0]).concat(ml).concat(mr.skip(1)).concat(b),
            f.concat(ml).concat(mr).concat(b),
            orig_a.concat(orig_b),
        );
    }
}

lemma merge_lo_get<T, L: SortLess<T>>(
    orig_a: Seq<T>,
    orig_b: Seq<T>,
    d: Seq<T>,
    d0: int,
    out_lo: int,
    l: int,
    hl: int,
    r: int,
    hr: int,
)
    requires 0 <= d0 && d0 <= out_lo && out_lo <= d0 + orig_a.len() + orig_b.len() && d0 + orig_a.len() + orig_b.len() <= d.len()
    requires 0 <= l && l <= hl && hl <= orig_a.len() && 0 <= r && r <= hr && hr <= orig_b.len()
    requires merge_lo_ok::<T, L>(orig_a, orig_b, d, d0, out_lo, l, hl, r, hr)
    ensures out_lo > d0 && l < hl ==> !L::lt_spec(&orig_a[l], &d[out_lo - 1])
    ensures out_lo > d0 && r < hr ==> !L::lt_spec(&orig_b[r], &d[out_lo - 1])
{}

lemma merge_hi_get<T, L: SortLess<T>>(
    orig_a: Seq<T>,
    orig_b: Seq<T>,
    d: Seq<T>,
    d0: int,
    out_hi: int,
    l: int,
    hl: int,
    r: int,
    hr: int,
)
    requires 0 <= d0 && d0 <= out_hi && out_hi <= d0 + orig_a.len() + orig_b.len() && d0 + orig_a.len() + orig_b.len() <= d.len()
    requires 0 <= l && l <= hl && hl <= orig_a.len() && 0 <= r && r <= hr && hr <= orig_b.len()
    requires merge_hi_ok::<T, L>(orig_a, orig_b, d, d0, out_hi, l, hl, r, hr)
    ensures out_hi < d0 + orig_a.len() + orig_b.len() && l < hl ==> !L::lt_spec(&d[out_hi], &orig_a[hl - 1])
    ensures out_hi < d0 + orig_a.len() + orig_b.len() && r < hr ==> !L::lt_spec(&d[out_hi], &orig_b[hr - 1])
{}

lemma merge_step_front_lo<T, L: SortLess<T>>(
    less: L,
    orig_a: Seq<T>,
    orig_b: Seq<T>,
    d0_s: Seq<T>,
    d1_s: Seq<T>,
    d0: int,
    out_lo: int,
    out_hi: int,
    l: int,
    hl: int,
    r: int,
    hr: int,
    take_b: bool,
)
    requires 0 <= d0 && d0 <= out_lo && out_lo < out_hi && out_hi <= d0 + orig_a.len() + orig_b.len() && d0 + orig_a.len() + orig_b.len() <= d0_s.len()
    requires 0 <= l && l <= hl && hl <= orig_a.len() && 0 <= r && r <= hr && hr <= orig_b.len()
    requires if take_b {
        r < hr
    } else {
        l < hl
    }
    requires L::ordered() && seq_sorted_range::<T, L>(orig_a, 0, orig_a.len()) && seq_sorted_range::<T, L>(
        orig_b,
        0,
        orig_b.len(),
    )
    requires l < hl && r < hr ==> take_b == L::lt_spec(&orig_b[r], &orig_a[l])
    requires d1_s == d0_s.update(
        out_lo,
        if take_b {
            orig_b[r]
        } else {
            orig_a[l]
        },
    )
    requires out_hi < d0 + orig_a.len() + orig_b.len() && l < hl ==> !L::lt_spec(&d0_s[out_hi], &orig_a[hl - 1])
    requires out_hi < d0 + orig_a.len() + orig_b.len() && r < hr ==> !L::lt_spec(&d0_s[out_hi], &orig_b[hr - 1])
    ensures merge_lo_ok::<T, L>(
        orig_a,
        orig_b,
        d1_s,
        d0,
        out_lo + 1,
        if take_b {
            l
        } else {
            l + 1
        },
        hl,
        if take_b {
            r + 1
        } else {
            r
        },
        hr,
    )
    ensures out_hi < d0 + orig_a.len() + orig_b.len() ==> !L::lt_spec(&d1_s[out_hi], &d1_s[out_lo])
{
    let la = orig_a.len();
    let lb = orig_b.len();
    let end = d0 + la + lb;
    if take_b {
        if l < hl {
            less.lt_irrefl(&orig_b[r]);
            if L::lt_spec(&orig_a[l], &orig_b[r]) {
                less.lt_trans(&orig_b[r], &orig_a[l], &orig_b[r]);
            }
        }
        if r + 1 < hr {
            seq_sorted_range_pair::<T, L>(less, orig_b, 0, lb, r, r + 1);
        }
        if out_hi < end {
            seq_sorted_range_pair::<T, L>(less, orig_b, 0, lb, r, hr - 1);
            less.lt_neg_trans(&d1_s[out_hi], &orig_b[hr - 1], &orig_b[r]);
        }
    } else {
        if l + 1 < hl {
            seq_sorted_range_pair::<T, L>(less, orig_a, 0, la, l, l + 1);
        }
        if out_hi < end {
            seq_sorted_range_pair::<T, L>(less, orig_a, 0, la, l, hl - 1);
            less.lt_neg_trans(&d1_s[out_hi], &orig_a[hl - 1], &orig_a[l]);
        }
    }
}

lemma merge_step_front_hi<T, L: SortLess<T>>(
    orig_a: Seq<T>,
    orig_b: Seq<T>,
    d0_s: Seq<T>,
    d1_s: Seq<T>,
    d0: int,
    out_lo: int,
    out_hi: int,
    l: int,
    hl: int,
    r: int,
    hr: int,
    take_b: bool,
)
    requires 0 <= d0 && d0 <= out_lo && out_lo < out_hi && out_hi <= d0 + orig_a.len() + orig_b.len() && d0 + orig_a.len() + orig_b.len() <= d0_s.len()
    requires 0 <= l && l <= hl && hl <= orig_a.len() && 0 <= r && r <= hr && hr <= orig_b.len()
    requires if take_b {
        r < hr
    } else {
        l < hl
    }
    requires d1_s == d0_s.update(
        out_lo,
        if take_b {
            orig_b[r]
        } else {
            orig_a[l]
        },
    )
    requires merge_hi_ok::<T, L>(orig_a, orig_b, d0_s, d0, out_hi, l, hl, r, hr)
    ensures merge_hi_ok::<T, L>(
        orig_a,
        orig_b,
        d1_s,
        d0,
        out_hi,
        if take_b {
            l
        } else {
            l + 1
        },
        hl,
        if take_b {
            r + 1
        } else {
            r
        },
        hr,
    )
{}

lemma merge_step_back_perm<T>(f: Seq<T>, ml: Seq<T>, mr: Seq<T>, b: Seq<T>, take_a: bool)
    requires if take_a {
        ml.len() > 0
    } else {
        mr.len() > 0
    }
    ensures !take_a ==> f.concat(ml).concat(mr.take(mr.len() - 1)).concat(
        Seq::<T>::empty().push(mr[mr.len() - 1]).concat(b),
    ) == f.concat(ml).concat(mr).concat(b)
    ensures take_a && mr.len() == 0 ==> f.concat(ml.take(ml.len() - 1)).concat(mr).concat(
        Seq::<T>::empty().push(ml[ml.len() - 1]).concat(b),
    ) == f.concat(ml).concat(mr).concat(b)
    ensures take_a ==> seq_perm(
        f.concat(ml.take(ml.len() - 1)).concat(mr).concat(Seq::<T>::empty().push(ml[ml.len() - 1]).concat(b)),
        f.concat(ml).concat(mr).concat(b),
    )
{
    if !take_a {
        assert mr == mr.take(mr.len() - 1).concat(Seq::<T>::empty().push(mr[mr.len() - 1])) by {};
    } else if mr.len() == 0 {
        let one = Seq::<T>::empty().push(ml[ml.len() - 1]);
        assert ml == ml.take(ml.len() - 1).concat(one) by {};
        assert f.concat(ml.take(ml.len() - 1)).concat(mr).concat(one.concat(b)) == f.concat(ml).concat(mr).concat(b) by {};
        seq_perm_refl(f.concat(ml).concat(mr).concat(b));
    } else {
        let one = Seq::<T>::empty().push(ml[ml.len() - 1]);
        let mlp = ml.take(ml.len() - 1);
        assert ml == mlp.concat(one) by {};
        let c1 = f.concat(mlp).concat(mr).concat(one.concat(b));
        let c2 = f.concat(ml).concat(mr).concat(b);
        assert c1 == f.concat(mlp).concat(mr.concat(one)).concat(b) by {};
        assert c2 == f.concat(mlp).concat(one.concat(mr)).concat(b) by {};
        seq_perm_rotate(one, mr);
        seq_perm_sym(one.concat(mr), mr.concat(one));
        seq_perm_refl(f.concat(mlp));
        seq_perm_refl(b);
        seq_perm_concat(f.concat(mlp), mr.concat(one), f.concat(mlp), one.concat(mr));
        seq_perm_concat(f.concat(mlp).concat(mr.concat(one)), b, f.concat(mlp).concat(one.concat(mr)), b);
    }
}

lemma merge_step_back_stable<T, L: SortLess<T>>(less: L, f: Seq<T>, ml: Seq<T>, mr: Seq<T>, b: Seq<T>)
    requires L::ordered() && ml.len() > 0 && mr.len() > 0
    requires seq_sorted_range::<T, L>(mr, 0, mr.len())
    requires L::lt_spec(&mr[mr.len() - 1], &ml[ml.len() - 1])
    ensures seq_stable_less::<T, L>(
        f.concat(ml.take(ml.len() - 1)).concat(mr).concat(Seq::<T>::empty().push(ml[ml.len() - 1]).concat(b)),
        f.concat(ml).concat(mr).concat(b),
    )
{
    let one = Seq::<T>::empty().push(ml[ml.len() - 1]);
    let mlp = ml.take(ml.len() - 1);
    let c1 = f.concat(mlp).concat(mr).concat(one.concat(b));
    let c2 = f.concat(ml).concat(mr).concat(b);
    merge_step_back_perm(f, ml, mr, b, true);
    let mut j: int = 0;
    while j < mr.len() as int
        invariant 0 <= j && j <= mr.len()
        invariant forall q in 0..j { L::lt_spec(&mr[q], &ml[ml.len() - 1]) }
        decreases mr.len() as int - j
    {
        seq_sorted_range_pair::<T, L>(less, mr, 0, mr.len(), j, mr.len() - 1);
        if !L::lt_spec(&mr[j], &ml[ml.len() - 1]) {
            less.lt_neg_trans(&mr[mr.len() - 1], &mr[j], &ml[ml.len() - 1]);
        }
        j += 1;
    }
    assert c1 == f.concat(mlp).concat(mr.concat(one)).concat(b) by {};
    assert c2 == f.concat(mlp).concat(one.concat(mr)).concat(b) by {};
    let n = c2.len() as int;
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n
        invariant forall q in 0..i { seq_filter_less::<T, L>(c1, c2[q]) == seq_filter_less::<T, L>(c2, c2[q]) }
        decreases n - i
    {
        seq_filter_less_concat::<T, L>(f.concat(mlp).concat(mr.concat(one)), b, c2[i]);
        seq_filter_less_concat::<T, L>(f.concat(mlp), mr.concat(one), c2[i]);
        seq_filter_less_concat::<T, L>(f.concat(mlp).concat(one.concat(mr)), b, c2[i]);
        seq_filter_less_concat::<T, L>(f.concat(mlp), one.concat(mr), c2[i]);
        seq_filter_less_swap_disjoint_x::<T, L>(less, one, mr, c2[i]);
        i += 1;
    }
}

lemma merge_step_back_sorted<T, L: SortLess<T>>(
    d0_s: Seq<T>,
    d1_s: Seq<T>,
    d0: int,
    out_lo: int,
    out_hi: int,
    end: int,
    picked: T,
)
    requires 0 <= d0 && d0 <= out_lo && out_lo < out_hi && out_hi <= end && end <= d0_s.len()
    requires d1_s == d0_s.update(out_hi - 1, picked)
    requires seq_sorted_range::<T, L>(d0_s, d0, out_lo) && seq_sorted_range::<T, L>(d0_s, out_hi, end)
    requires out_hi < end ==> !L::lt_spec(&d0_s[out_hi], &picked)
    ensures seq_sorted_range::<T, L>(d1_s, d0, out_lo) && seq_sorted_range::<T, L>(d1_s, out_hi - 1, end)
{
    assert forall q in d0..out_lo { d1_s[q] == d0_s[q] } by {};
    assert d1_s[out_hi - 1] == picked by {};
    assert forall q in out_hi..end { d1_s[q] == d0_s[q] } by {};
}

lemma merge_step_back_perm_state<T>(
    orig_a: Seq<T>,
    orig_b: Seq<T>,
    d0_s: Seq<T>,
    d1_s: Seq<T>,
    d0: int,
    out_lo: int,
    out_hi: int,
    l: int,
    hl: int,
    r: int,
    hr: int,
    take_a: bool,
)
    requires 0 <= d0 && d0 <= out_lo && out_lo < out_hi && out_hi <= d0 + orig_a.len() + orig_b.len() && d0 + orig_a.len() + orig_b.len() <= d0_s.len()
    requires 0 <= l && l <= hl && hl <= orig_a.len() && 0 <= r && r <= hr && hr <= orig_b.len()
    requires if take_a {
        l < hl
    } else {
        r < hr
    }
    requires merge_perm(orig_a, orig_b, d0_s, d0, out_lo, out_hi, l, hl, r, hr)
    requires d1_s == d0_s.update(
        out_hi - 1,
        if take_a {
            orig_a[hl - 1]
        } else {
            orig_b[hr - 1]
        },
    )
    ensures merge_perm(
        orig_a,
        orig_b,
        d1_s,
        d0,
        out_lo,
        out_hi - 1,
        l,
        if take_a {
            hl - 1
        } else {
            hl
        },
        r,
        if take_a {
            hr
        } else {
            hr - 1
        },
    )
{
    let la = orig_a.len();
    let lb = orig_b.len();
    let f = d0_s.subrange(d0, out_lo);
    let ml = orig_a.subrange(l, hl);
    let mr = orig_b.subrange(r, hr);
    let b = d0_s.subrange(out_hi, d0 + la + lb);
    let picked = if take_a {
        orig_a[hl - 1]
    } else {
        orig_b[hr - 1]
    };

    assert d1_s.subrange(d0, out_lo) == f && d1_s.subrange(out_hi - 1, d0 + la + lb) == Seq::<T>::empty().push(picked).concat(
        b,
    ) by {};
    if take_a {
        assert ml.take(ml.len() - 1) == orig_a.subrange(l, hl - 1) by {};
    } else {
        assert mr.take(mr.len() - 1) == orig_b.subrange(r, hr - 1) by {};
    }
    merge_step_back_perm(f, ml, mr, b, take_a);
    if take_a && r < hr {
        seq_perm_trans(
            f.concat(ml.take(ml.len() - 1)).concat(mr).concat(Seq::<T>::empty().push(ml[ml.len() - 1]).concat(b)),
            f.concat(ml).concat(mr).concat(b),
            orig_a.concat(orig_b),
        );
    }
}

lemma merge_step_back_stable_state<T, L: SortLess<T>>(
    less: L,
    orig_a: Seq<T>,
    orig_b: Seq<T>,
    d0_s: Seq<T>,
    d1_s: Seq<T>,
    d0: int,
    out_lo: int,
    out_hi: int,
    l: int,
    hl: int,
    r: int,
    hr: int,
    take_a: bool,
)
    requires 0 <= d0 && d0 <= out_lo && out_lo < out_hi && out_hi <= d0 + orig_a.len() + orig_b.len() && d0 + orig_a.len() + orig_b.len() <= d0_s.len()
    requires 0 <= l && l <= hl && hl <= orig_a.len() && 0 <= r && r <= hr && hr <= orig_b.len()
    requires if take_a {
        l < hl
    } else {
        r < hr
    }
    requires L::ordered() && seq_sorted_range::<T, L>(orig_b, 0, orig_b.len())
    requires l < hl && r < hr ==> take_a == L::lt_spec(&orig_b[hr - 1], &orig_a[hl - 1])
    requires merge_stable::<T, L>(orig_a, orig_b, d0_s, d0, out_lo, out_hi, l, hl, r, hr)
    requires d1_s == d0_s.update(
        out_hi - 1,
        if take_a {
            orig_a[hl - 1]
        } else {
            orig_b[hr - 1]
        },
    )
    ensures merge_stable::<T, L>(
        orig_a,
        orig_b,
        d1_s,
        d0,
        out_lo,
        out_hi - 1,
        l,
        if take_a {
            hl - 1
        } else {
            hl
        },
        r,
        if take_a {
            hr
        } else {
            hr - 1
        },
    )
{
    let la = orig_a.len();
    let lb = orig_b.len();
    let f = d0_s.subrange(d0, out_lo);
    let ml = orig_a.subrange(l, hl);
    let mr = orig_b.subrange(r, hr);
    let b = d0_s.subrange(out_hi, d0 + la + lb);
    let picked = if take_a {
        orig_a[hl - 1]
    } else {
        orig_b[hr - 1]
    };

    assert d1_s.subrange(d0, out_lo) == f && d1_s.subrange(out_hi - 1, d0 + la + lb) == Seq::<T>::empty().push(picked).concat(
        b,
    ) by {};
    if take_a {
        assert ml.take(ml.len() - 1) == orig_a.subrange(l, hl - 1) by {};
    } else {
        assert mr.take(mr.len() - 1) == orig_b.subrange(r, hr - 1) by {};
    }
    merge_step_back_perm(f, ml, mr, b, take_a);
    if take_a && r < hr {
        seq_sorted_subrange_zero::<T, L>(orig_b, r, hr);
        merge_step_back_stable::<T, L>(less, f, ml, mr, b);
        seq_stable_less_trans::<T, L>(
            f.concat(ml.take(ml.len() - 1)).concat(mr).concat(Seq::<T>::empty().push(ml[ml.len() - 1]).concat(b)),
            f.concat(ml).concat(mr).concat(b),
            orig_a.concat(orig_b),
        );
    }
}

lemma merge_step_back_hi<T, L: SortLess<T>>(
    less: L,
    orig_a: Seq<T>,
    orig_b: Seq<T>,
    d0_s: Seq<T>,
    d1_s: Seq<T>,
    d0: int,
    out_lo: int,
    out_hi: int,
    l: int,
    hl: int,
    r: int,
    hr: int,
    take_a: bool,
)
    requires 0 <= d0 && d0 <= out_lo && out_lo < out_hi && out_hi <= d0 + orig_a.len() + orig_b.len() && d0 + orig_a.len() + orig_b.len() <= d0_s.len()
    requires 0 <= l && l <= hl && hl <= orig_a.len() && 0 <= r && r <= hr && hr <= orig_b.len()
    requires if take_a {
        l < hl
    } else {
        r < hr
    }
    requires L::ordered() && seq_sorted_range::<T, L>(orig_a, 0, orig_a.len()) && seq_sorted_range::<T, L>(
        orig_b,
        0,
        orig_b.len(),
    )
    requires l < hl && r < hr ==> take_a == L::lt_spec(&orig_b[hr - 1], &orig_a[hl - 1])
    requires d1_s == d0_s.update(
        out_hi - 1,
        if take_a {
            orig_a[hl - 1]
        } else {
            orig_b[hr - 1]
        },
    )
    ensures merge_hi_ok::<T, L>(
        orig_a,
        orig_b,
        d1_s,
        d0,
        out_hi - 1,
        l,
        if take_a {
            hl - 1
        } else {
            hl
        },
        r,
        if take_a {
            hr
        } else {
            hr - 1
        },
    )
{
    let la = orig_a.len();
    let lb = orig_b.len();
    if take_a {
        if r < hr {
            less.lt_irrefl(&orig_b[hr - 1]);
            if L::lt_spec(&orig_a[hl - 1], &orig_b[hr - 1]) {
                less.lt_trans(&orig_b[hr - 1], &orig_a[hl - 1], &orig_b[hr - 1]);
            }
        }
        if l < hl - 1 {
            seq_sorted_range_pair::<T, L>(less, orig_a, 0, la, hl - 2, hl - 1);
        }
    } else {
        if r < hr - 1 {
            seq_sorted_range_pair::<T, L>(less, orig_b, 0, lb, hr - 2, hr - 1);
        }
    }
}

lemma merge_step_back_lo<T, L: SortLess<T>>(
    less: L,
    orig_a: Seq<T>,
    orig_b: Seq<T>,
    d0_s: Seq<T>,
    d1_s: Seq<T>,
    d0: int,
    out_lo: int,
    out_hi: int,
    l: int,
    hl: int,
    r: int,
    hr: int,
    take_a: bool,
)
    requires 0 <= d0 && d0 <= out_lo && out_lo < out_hi && out_hi <= d0 + orig_a.len() + orig_b.len() && d0 + orig_a.len() + orig_b.len() <= d0_s.len()
    requires 0 <= l && l <= hl && hl <= orig_a.len() && 0 <= r && r <= hr && hr <= orig_b.len()
    requires if take_a {
        l < hl
    } else {
        r < hr
    }
    requires L::ordered() && seq_sorted_range::<T, L>(orig_a, 0, orig_a.len()) && seq_sorted_range::<T, L>(
        orig_b,
        0,
        orig_b.len(),
    )
    requires d1_s == d0_s.update(
        out_hi - 1,
        if take_a {
            orig_a[hl - 1]
        } else {
            orig_b[hr - 1]
        },
    )
    requires merge_lo_ok::<T, L>(orig_a, orig_b, d0_s, d0, out_lo, l, hl, r, hr)
    ensures merge_lo_ok::<T, L>(
        orig_a,
        orig_b,
        d1_s,
        d0,
        out_lo,
        l,
        if take_a {
            hl - 1
        } else {
            hl
        },
        r,
        if take_a {
            hr
        } else {
            hr - 1
        },
    )
    ensures out_lo > d0 ==> !L::lt_spec(&d1_s[out_hi - 1], &d1_s[out_lo - 1])
{
    if out_lo > d0 {
        if take_a {
            seq_sorted_range_pair::<T, L>(less, orig_a, 0, orig_a.len(), l, hl - 1);
            less.lt_neg_trans(&orig_a[hl - 1], &orig_a[l], &d1_s[out_lo - 1]);
        } else {
            seq_sorted_range_pair::<T, L>(less, orig_b, 0, orig_b.len(), r, hr - 1);
            less.lt_neg_trans(&orig_b[hr - 1], &orig_b[r], &d1_s[out_lo - 1]);
        }
    }
}

lemma merge_finish_concat_eq<T>(
    orig_a: Seq<T>,
    orig_b: Seq<T>,
    d_pre: Seq<T>,
    d_fin: Seq<T>,
    d0: int,
    out_lo: int,
    out_hi: int,
    l: int,
    hl: int,
    r: int,
    hr: int,
)
    requires 0 <= d0 && d0 <= out_lo && out_lo <= out_hi && out_hi <= d0 + orig_a.len() + orig_b.len() && d0 + orig_a.len() + orig_b.len() <= d_pre.len()
    requires 0 <= l && l <= hl && hl <= orig_a.len() && 0 <= r && r <= hr && hr <= orig_b.len()
    requires out_lo - d0 == l + r && d0 + orig_a.len() + orig_b.len() - out_hi == orig_a.len() - hl + (orig_b.len() - hr)
    requires d_fin.len() == d_pre.len()
    requires forall k in d0..out_lo { d_fin[k] == d_pre[k] }
    requires forall k in out_lo..out_lo + (hl - l) { d_fin[k] == orig_a[l + (k - out_lo)] }
    requires forall k in out_lo + (hl - l)..out_hi { d_fin[k] == orig_b[r + (k - (out_lo + (hl - l)))] }
    requires forall k in out_hi..d0 + orig_a.len() + orig_b.len() { d_fin[k] == d_pre[k] }
    ensures d_fin.subrange(d0, d0 + orig_a.len() + orig_b.len()) == d_pre.subrange(d0, out_lo).concat(
        orig_a.subrange(l, hl),
    ).concat(orig_b.subrange(r, hr)).concat(d_pre.subrange(out_hi, d0 + orig_a.len() + orig_b.len()))
{
    let la = orig_a.len();
    let lb = orig_b.len();
    let end = d0 + la + lb;
    let f = d_pre.subrange(d0, out_lo);
    let ml = orig_a.subrange(l, hl);
    let mr = orig_b.subrange(r, hr);
    let b = d_pre.subrange(out_hi, end);
    let lhs = d_fin.subrange(d0, end);
    let rhs = f.concat(ml).concat(mr).concat(b);
    let mut q: int = 0;
    while q < la + lb
        invariant 0 <= q && q <= la + lb
        invariant forall k in 0..q { lhs[k] == rhs[k] }
        decreases la + lb - q
    {
        assert lhs[q] == d_fin[d0 + q] by {};
        if d0 + q < out_lo {
            assert rhs[q] == f[q] && f[q] == d_pre[d0 + q] by {};
        } else if d0 + q < out_lo + (hl - l) {
            let off = d0 + q - out_lo;
            assert rhs[q] == ml[off] && ml[off] == orig_a[l + off] by {};
        } else if d0 + q < out_hi {
            let off = d0 + q - (out_lo + (hl - l));
            assert rhs[q] == mr[off] && mr[off] == orig_b[r + off] by {};
        } else {
            let off = d0 + q - out_hi;
            assert rhs[q] == b[off] && b[off] == d_pre[out_hi + off] by {};
        }
        q += 1;
    }
    assert lhs.len() == la + lb && rhs.len() == la + lb by {};
}

lemma merge_finish_sorted<T, L: SortLess<T>>(
    orig_a: Seq<T>,
    orig_b: Seq<T>,
    d_pre: Seq<T>,
    d_fin: Seq<T>,
    d0: int,
    out_lo: int,
    out_hi: int,
    l: int,
    hl: int,
    r: int,
    hr: int,
)
    requires 0 <= d0 && d0 <= out_lo && out_lo <= out_hi && out_hi <= d0 + orig_a.len() + orig_b.len() && d0 + orig_a.len() + orig_b.len() <= d_pre.len()
    requires 0 <= l && l <= hl && hl <= orig_a.len() && 0 <= r && r <= hr && hr <= orig_b.len() && (l == hl || r == hr)
    requires out_lo - d0 == l + r && d0 + orig_a.len() + orig_b.len() - out_hi == orig_a.len() - hl + (orig_b.len() - hr)
    requires d_fin.len() == d_pre.len()
    requires forall k in d0..out_lo { d_fin[k] == d_pre[k] }
    requires forall k in out_lo..out_lo + (hl - l) { d_fin[k] == orig_a[l + (k - out_lo)] }
    requires forall k in out_lo + (hl - l)..out_hi { d_fin[k] == orig_b[r + (k - (out_lo + (hl - l)))] }
    requires forall k in out_hi..d0 + orig_a.len() + orig_b.len() { d_fin[k] == d_pre[k] }
    requires seq_sorted_range::<T, L>(orig_a, 0, orig_a.len()) && seq_sorted_range::<T, L>(orig_b, 0, orig_b.len())
    requires seq_sorted_range::<T, L>(d_pre, d0, out_lo) && seq_sorted_range::<T, L>(
        d_pre,
        out_hi,
        d0 + orig_a.len() + orig_b.len(),
    )
    requires out_lo > d0 && l < hl ==> !L::lt_spec(&orig_a[l], &d_pre[out_lo - 1])
    requires out_lo > d0 && r < hr ==> !L::lt_spec(&orig_b[r], &d_pre[out_lo - 1])
    requires out_lo > d0 && out_hi < d0 + orig_a.len() + orig_b.len() ==> !L::lt_spec(
        &d_pre[out_hi],
        &d_pre[out_lo - 1],
    )
    requires out_hi < d0 + orig_a.len() + orig_b.len() && l < hl ==> !L::lt_spec(&d_pre[out_hi], &orig_a[hl - 1])
    requires out_hi < d0 + orig_a.len() + orig_b.len() && r < hr ==> !L::lt_spec(&d_pre[out_hi], &orig_b[hr - 1])
    ensures seq_sorted_range::<T, L>(d_fin, d0, d0 + orig_a.len() + orig_b.len())
{
    let end = d0 + orig_a.len() + orig_b.len();
    let mut i = d0;
    while i < end - 1
        invariant d0 <= i && (end - 1 < d0 || i <= end - 1)
        invariant forall k in d0..i { !L::lt_spec(&d_fin[k + 1], &d_fin[k]) }
        decreases end - i
    {
        if i + 1 < out_lo {
            assert d_fin[i] == d_pre[i] && d_fin[i + 1] == d_pre[i + 1] by {};
        } else if i >= out_hi {
            assert d_fin[i] == d_pre[i] && d_fin[i + 1] == d_pre[i + 1] by {};
        } else if i + 1 == out_lo {
            assert d_fin[i] == d_pre[out_lo - 1] by {};
            if out_lo < out_hi {
                if l < hl {
                    assert d_fin[out_lo] == orig_a[l] by {};
                } else {
                    assert d_fin[out_lo] == orig_b[r] by {};
                }
            } else {
                assert d_fin[out_hi] == d_pre[out_hi] by {};
            }
        } else if i + 1 == out_hi {
            assert d_fin[out_hi] == d_pre[out_hi] by {};
            if l < hl {
                assert d_fin[i] == orig_a[hl - 1] by {};
            } else {
                assert d_fin[i] == orig_b[hr - 1] by {};
            }
        } else {
            if l < hl {
                assert d_fin[i] == orig_a[l + (i - out_lo)] && d_fin[i + 1] == orig_a[l + (i - out_lo) + 1] by {};
            } else {
                assert l == hl && out_lo + (hl - l) == out_lo && d_fin[i] == orig_b[r + (i - out_lo)] && d_fin[i + 1] == orig_b[r + (i - out_lo) + 1] by {};
            }
        }
        i += 1;
    }
}

lemma merge_finish_perm<T>(
    orig_a: Seq<T>,
    orig_b: Seq<T>,
    d_pre: Seq<T>,
    d_fin: Seq<T>,
    d0: int,
    out_lo: int,
    out_hi: int,
    l: int,
    hl: int,
    r: int,
    hr: int,
)
    requires 0 <= d0 && d0 <= out_lo && out_lo <= out_hi && out_hi <= d0 + orig_a.len() + orig_b.len() && d0 + orig_a.len() + orig_b.len() <= d_pre.len()
    requires 0 <= l && l <= hl && hl <= orig_a.len() && 0 <= r && r <= hr && hr <= orig_b.len()
    requires out_lo - d0 == l + r && d0 + orig_a.len() + orig_b.len() - out_hi == orig_a.len() - hl + (orig_b.len() - hr)
    requires merge_perm(orig_a, orig_b, d_pre, d0, out_lo, out_hi, l, hl, r, hr)
    requires d_fin.len() == d_pre.len()
    requires forall k in d0..out_lo { d_fin[k] == d_pre[k] }
    requires forall k in out_lo..out_lo + (hl - l) { d_fin[k] == orig_a[l + (k - out_lo)] }
    requires forall k in out_lo + (hl - l)..out_hi { d_fin[k] == orig_b[r + (k - (out_lo + (hl - l)))] }
    requires forall k in out_hi..d0 + orig_a.len() + orig_b.len() { d_fin[k] == d_pre[k] }
    ensures seq_perm(d_fin.subrange(d0, d0 + orig_a.len() + orig_b.len()), orig_a.concat(orig_b))
{
    merge_finish_concat_eq(orig_a, orig_b, d_pre, d_fin, d0, out_lo, out_hi, l, hl, r, hr);
}

lemma merge_finish_stable<T, L: SortLess<T>>(
    orig_a: Seq<T>,
    orig_b: Seq<T>,
    d_pre: Seq<T>,
    d_fin: Seq<T>,
    d0: int,
    out_lo: int,
    out_hi: int,
    l: int,
    hl: int,
    r: int,
    hr: int,
)
    requires 0 <= d0 && d0 <= out_lo && out_lo <= out_hi && out_hi <= d0 + orig_a.len() + orig_b.len() && d0 + orig_a.len() + orig_b.len() <= d_pre.len()
    requires 0 <= l && l <= hl && hl <= orig_a.len() && 0 <= r && r <= hr && hr <= orig_b.len()
    requires out_lo - d0 == l + r && d0 + orig_a.len() + orig_b.len() - out_hi == orig_a.len() - hl + (orig_b.len() - hr)
    requires merge_stable::<T, L>(orig_a, orig_b, d_pre, d0, out_lo, out_hi, l, hl, r, hr)
    requires d_fin.len() == d_pre.len()
    requires forall k in d0..out_lo { d_fin[k] == d_pre[k] }
    requires forall k in out_lo..out_lo + (hl - l) { d_fin[k] == orig_a[l + (k - out_lo)] }
    requires forall k in out_lo + (hl - l)..out_hi { d_fin[k] == orig_b[r + (k - (out_lo + (hl - l)))] }
    requires forall k in out_hi..d0 + orig_a.len() + orig_b.len() { d_fin[k] == d_pre[k] }
    ensures seq_stable_less::<T, L>(d_fin.subrange(d0, d0 + orig_a.len() + orig_b.len()), orig_a.concat(orig_b))
{
    merge_finish_concat_eq(orig_a, orig_b, d_pre, d_fin, d0, out_lo, out_hi, l, hl, r, hr);
}

lemma merge_finish_ord<T, L: SortLess<T>>(
    orig_a: Seq<T>,
    orig_b: Seq<T>,
    d_pre: Seq<T>,
    d_fin: Seq<T>,
    d0: int,
    out_lo: int,
    out_hi: int,
    l: int,
    hl: int,
    r: int,
    hr: int,
)
    requires 0 <= d0 && d0 <= out_lo && out_lo <= out_hi && out_hi <= d0 + orig_a.len() + orig_b.len() && d0 + orig_a.len() + orig_b.len() <= d_pre.len()
    requires 0 <= l && l <= hl && hl <= orig_a.len() && 0 <= r && r <= hr && hr <= orig_b.len() && (l == hl || r == hr)
    requires out_lo - d0 == l + r && d0 + orig_a.len() + orig_b.len() - out_hi == orig_a.len() - hl + (orig_b.len() - hr)
    requires seq_sorted_range::<T, L>(d_pre, d0, out_lo) && seq_sorted_range::<T, L>(
        d_pre,
        out_hi,
        d0 + orig_a.len() + orig_b.len(),
    )
    requires merge_lo_ok::<T, L>(orig_a, orig_b, d_pre, d0, out_lo, l, hl, r, hr)
    requires merge_hi_ok::<T, L>(orig_a, orig_b, d_pre, d0, out_hi, l, hl, r, hr)
    requires out_lo > d0 && out_hi < d0 + orig_a.len() + orig_b.len() ==> !L::lt_spec(
        &d_pre[out_hi],
        &d_pre[out_lo - 1],
    )
    requires seq_sorted_range::<T, L>(orig_a, 0, orig_a.len()) && seq_sorted_range::<T, L>(orig_b, 0, orig_b.len())
    requires d_fin.len() == d_pre.len()
    requires forall k in d0..out_lo { d_fin[k] == d_pre[k] }
    requires forall k in out_lo..out_lo + (hl - l) { d_fin[k] == orig_a[l + (k - out_lo)] }
    requires forall k in out_lo + (hl - l)..out_hi { d_fin[k] == orig_b[r + (k - (out_lo + (hl - l)))] }
    requires forall k in out_hi..d0 + orig_a.len() + orig_b.len() { d_fin[k] == d_pre[k] }
    ensures seq_sorted_range::<T, L>(d_fin, d0, d0 + orig_a.len() + orig_b.len())
{
    merge_lo_get::<T, L>(orig_a, orig_b, d_pre, d0, out_lo, l, hl, r, hr);
    merge_hi_get::<T, L>(orig_a, orig_b, d_pre, d0, out_hi, l, hl, r, hr);
    merge_finish_sorted::<T, L>(orig_a, orig_b, d_pre, d_fin, d0, out_lo, out_hi, l, hl, r, hr);
}

lemma merge_step_front_cf<T, L: SortLess<T>>(
    less: L,
    orig_a: Seq<T>,
    orig_b: Seq<T>,
    d0_s: Seq<T>,
    d1_s: Seq<T>,
    d0: int,
    out_lo: int,
    out_hi: int,
    l: int,
    hl: int,
    r: int,
    hr: int,
    take_b: bool,
    ordered_ok: bool,
)
    requires 0 <= l && l <= hl && hl <= orig_a.len() && 0 <= r && r <= hr && hr <= orig_b.len()
    requires if take_b {
        r < hr
    } else {
        l < hl
    }
    requires 0 <= d0 && d0 <= out_lo && out_lo < out_hi && out_hi <= d0 + orig_a.len() + orig_b.len() && d0 + orig_a.len() + orig_b.len() <= d0_s.len()
    requires cell_free::<T>() ==> merge_perm(orig_a, orig_b, d0_s, d0, out_lo, out_hi, l, hl, r, hr)
    requires cell_free::<T>() && ordered_ok ==> merge_stable::<T, L>(
        orig_a,
        orig_b,
        d0_s,
        d0,
        out_lo,
        out_hi,
        l,
        hl,
        r,
        hr,
    ) && seq_sorted_range::<T, L>(d0_s, d0, out_lo) && seq_sorted_range::<T, L>(
        d0_s,
        out_hi,
        d0 + orig_a.len() + orig_b.len(),
    ) && merge_lo_ok::<T, L>(orig_a, orig_b, d0_s, d0, out_lo, l, hl, r, hr) && merge_hi_ok::<T, L>(
        orig_a,
        orig_b,
        d0_s,
        d0,
        out_hi,
        l,
        hl,
        r,
        hr,
    ) && (out_lo > d0 && out_hi < d0 + orig_a.len() + orig_b.len() ==> !L::lt_spec(&d0_s[out_hi], &d0_s[out_lo - 1]))
    requires cell_free::<T>() ==> d1_s == d0_s.update(
        out_lo,
        if take_b {
            orig_b[r]
        } else {
            orig_a[l]
        },
    )
    requires cell_free::<T>() && ordered_ok ==> L::ordered() && seq_sorted_range::<T, L>(orig_a, 0, orig_a.len()) && seq_sorted_range::<
        T,
        L
    >(orig_b, 0, orig_b.len()) && (l < hl && r < hr ==> take_b == L::lt_spec(&orig_b[r], &orig_a[l]))
    ensures cell_free::<T>() ==> merge_perm(
        orig_a,
        orig_b,
        d1_s,
        d0,
        out_lo + 1,
        out_hi,
        if take_b {
            l
        } else {
            l + 1
        },
        hl,
        if take_b {
            r + 1
        } else {
            r
        },
        hr,
    )
    ensures cell_free::<T>() && ordered_ok ==> merge_stable::<T, L>(
        orig_a,
        orig_b,
        d1_s,
        d0,
        out_lo + 1,
        out_hi,
        if take_b {
            l
        } else {
            l + 1
        },
        hl,
        if take_b {
            r + 1
        } else {
            r
        },
        hr,
    ) && seq_sorted_range::<T, L>(d1_s, d0, out_lo + 1) && seq_sorted_range::<T, L>(
        d1_s,
        out_hi,
        d0 + orig_a.len() + orig_b.len(),
    ) && merge_lo_ok::<T, L>(
        orig_a,
        orig_b,
        d1_s,
        d0,
        out_lo + 1,
        if take_b {
            l
        } else {
            l + 1
        },
        hl,
        if take_b {
            r + 1
        } else {
            r
        },
        hr,
    ) && merge_hi_ok::<T, L>(
        orig_a,
        orig_b,
        d1_s,
        d0,
        out_hi,
        if take_b {
            l
        } else {
            l + 1
        },
        hl,
        if take_b {
            r + 1
        } else {
            r
        },
        hr,
    ) && (out_hi < d0 + orig_a.len() + orig_b.len() ==> !L::lt_spec(&d1_s[out_hi], &d1_s[out_lo]))
{
    if cell_free::<T>() {
        merge_step_front_perm_state(orig_a, orig_b, d0_s, d1_s, d0, out_lo, out_hi, l, hl, r, hr, take_b);
        if ordered_ok {
            let picked = if take_b {
                orig_b[r]
            } else {
                orig_a[l]
            };
            merge_step_front_stable_state::<T, L>(
                less,
                orig_a,
                orig_b,
                d0_s,
                d1_s,
                d0,
                out_lo,
                out_hi,
                l,
                hl,
                r,
                hr,
                take_b,
            );
            merge_lo_get::<T, L>(orig_a, orig_b, d0_s, d0, out_lo, l, hl, r, hr);
            merge_hi_get::<T, L>(orig_a, orig_b, d0_s, d0, out_hi, l, hl, r, hr);
            merge_step_front_sorted::<T, L>(d0_s, d1_s, d0, out_lo, out_hi, d0 + orig_a.len() + orig_b.len(), picked);
            merge_step_front_lo::<T, L>(less, orig_a, orig_b, d0_s, d1_s, d0, out_lo, out_hi, l, hl, r, hr, take_b);
            merge_step_front_hi::<T, L>(orig_a, orig_b, d0_s, d1_s, d0, out_lo, out_hi, l, hl, r, hr, take_b);
        }
    }
}

lemma merge_step_back_cf<T, L: SortLess<T>>(
    less: L,
    orig_a: Seq<T>,
    orig_b: Seq<T>,
    d0_s: Seq<T>,
    d1_s: Seq<T>,
    d0: int,
    out_lo: int,
    out_hi: int,
    l: int,
    hl: int,
    r: int,
    hr: int,
    take_a: bool,
    ordered_ok: bool,
)
    requires 0 <= l && l <= hl && hl <= orig_a.len() && 0 <= r && r <= hr && hr <= orig_b.len()
    requires if take_a {
        l < hl
    } else {
        r < hr
    }
    requires 0 <= d0 && d0 <= out_lo && out_lo < out_hi && out_hi <= d0 + orig_a.len() + orig_b.len() && d0 + orig_a.len() + orig_b.len() <= d0_s.len()
    requires cell_free::<T>() ==> merge_perm(orig_a, orig_b, d0_s, d0, out_lo, out_hi, l, hl, r, hr)
    requires cell_free::<T>() && ordered_ok ==> merge_stable::<T, L>(
        orig_a,
        orig_b,
        d0_s,
        d0,
        out_lo,
        out_hi,
        l,
        hl,
        r,
        hr,
    ) && seq_sorted_range::<T, L>(d0_s, d0, out_lo) && seq_sorted_range::<T, L>(
        d0_s,
        out_hi,
        d0 + orig_a.len() + orig_b.len(),
    ) && merge_lo_ok::<T, L>(orig_a, orig_b, d0_s, d0, out_lo, l, hl, r, hr) && merge_hi_ok::<T, L>(
        orig_a,
        orig_b,
        d0_s,
        d0,
        out_hi,
        l,
        hl,
        r,
        hr,
    ) && (out_lo > d0 && out_hi < d0 + orig_a.len() + orig_b.len() ==> !L::lt_spec(&d0_s[out_hi], &d0_s[out_lo - 1]))
    requires cell_free::<T>() ==> d1_s == d0_s.update(
        out_hi - 1,
        if take_a {
            orig_a[hl - 1]
        } else {
            orig_b[hr - 1]
        },
    )
    requires cell_free::<T>() && ordered_ok ==> L::ordered() && seq_sorted_range::<T, L>(orig_a, 0, orig_a.len()) && seq_sorted_range::<
        T,
        L
    >(orig_b, 0, orig_b.len()) && (l < hl && r < hr ==> take_a == L::lt_spec(&orig_b[hr - 1], &orig_a[hl - 1]))
    ensures cell_free::<T>() ==> merge_perm(
        orig_a,
        orig_b,
        d1_s,
        d0,
        out_lo,
        out_hi - 1,
        l,
        if take_a {
            hl - 1
        } else {
            hl
        },
        r,
        if take_a {
            hr
        } else {
            hr - 1
        },
    )
    ensures cell_free::<T>() && ordered_ok ==> merge_stable::<T, L>(
        orig_a,
        orig_b,
        d1_s,
        d0,
        out_lo,
        out_hi - 1,
        l,
        if take_a {
            hl - 1
        } else {
            hl
        },
        r,
        if take_a {
            hr
        } else {
            hr - 1
        },
    ) && seq_sorted_range::<T, L>(d1_s, d0, out_lo) && seq_sorted_range::<T, L>(
        d1_s,
        out_hi - 1,
        d0 + orig_a.len() + orig_b.len(),
    ) && merge_lo_ok::<T, L>(
        orig_a,
        orig_b,
        d1_s,
        d0,
        out_lo,
        l,
        if take_a {
            hl - 1
        } else {
            hl
        },
        r,
        if take_a {
            hr
        } else {
            hr - 1
        },
    ) && merge_hi_ok::<T, L>(
        orig_a,
        orig_b,
        d1_s,
        d0,
        out_hi - 1,
        l,
        if take_a {
            hl - 1
        } else {
            hl
        },
        r,
        if take_a {
            hr
        } else {
            hr - 1
        },
    ) && (out_lo > d0 ==> !L::lt_spec(&d1_s[out_hi - 1], &d1_s[out_lo - 1]))
{
    if cell_free::<T>() {
        merge_step_back_perm_state(orig_a, orig_b, d0_s, d1_s, d0, out_lo, out_hi, l, hl, r, hr, take_a);
        if ordered_ok {
            let picked = if take_a {
                orig_a[hl - 1]
            } else {
                orig_b[hr - 1]
            };
            merge_step_back_stable_state::<T, L>(
                less,
                orig_a,
                orig_b,
                d0_s,
                d1_s,
                d0,
                out_lo,
                out_hi,
                l,
                hl,
                r,
                hr,
                take_a,
            );
            merge_hi_get::<T, L>(orig_a, orig_b, d0_s, d0, out_hi, l, hl, r, hr);
            merge_step_back_sorted::<T, L>(d0_s, d1_s, d0, out_lo, out_hi, d0 + orig_a.len() + orig_b.len(), picked);
            merge_step_back_hi::<T, L>(less, orig_a, orig_b, d0_s, d1_s, d0, out_lo, out_hi, l, hl, r, hr, take_a);
            merge_step_back_lo::<T, L>(less, orig_a, orig_b, d0_s, d1_s, d0, out_lo, out_hi, l, hl, r, hr, take_a);
        }
    }
}

lemma merge_finish_cf<T, L: SortLess<T>>(
    orig_a: Seq<T>,
    orig_b: Seq<T>,
    d_pre: Seq<T>,
    d_fin: Seq<T>,
    d0: int,
    out_lo: int,
    out_hi: int,
    l: int,
    hl: int,
    r: int,
    hr: int,
    ordered_ok: bool,
)
    requires 0 <= d0 && d0 <= out_lo && out_lo <= out_hi && out_hi <= d0 + orig_a.len() + orig_b.len() && d0 + orig_a.len() + orig_b.len() <= d_pre.len()
    requires 0 <= l && l <= hl && hl <= orig_a.len() && 0 <= r && r <= hr && hr <= orig_b.len() && (l == hl || r == hr)
    requires out_lo - d0 == l + r && d0 + orig_a.len() + orig_b.len() - out_hi == orig_a.len() - hl + (orig_b.len() - hr)
    requires cell_free::<T>() ==> merge_perm(orig_a, orig_b, d_pre, d0, out_lo, out_hi, l, hl, r, hr)
    requires cell_free::<T>() && ordered_ok ==> merge_stable::<T, L>(
        orig_a,
        orig_b,
        d_pre,
        d0,
        out_lo,
        out_hi,
        l,
        hl,
        r,
        hr,
    ) && seq_sorted_range::<T, L>(d_pre, d0, out_lo) && seq_sorted_range::<T, L>(
        d_pre,
        out_hi,
        d0 + orig_a.len() + orig_b.len(),
    ) && merge_lo_ok::<T, L>(orig_a, orig_b, d_pre, d0, out_lo, l, hl, r, hr) && merge_hi_ok::<T, L>(
        orig_a,
        orig_b,
        d_pre,
        d0,
        out_hi,
        l,
        hl,
        r,
        hr,
    ) && (out_lo > d0 && out_hi < d0 + orig_a.len() + orig_b.len() ==> !L::lt_spec(&d_pre[out_hi], &d_pre[out_lo - 1]))
    requires cell_free::<T>() ==> d_fin.len() == d_pre.len()
    requires cell_free::<T>() ==> forall k in d0..out_lo { d_fin[k] == d_pre[k] }
    requires cell_free::<T>() ==> forall k in out_lo..out_lo + (hl - l) { d_fin[k] == orig_a[l + (k - out_lo)] }
    requires cell_free::<T>() ==> forall k in out_lo + (hl - l)..out_hi {
        d_fin[k] == orig_b[r + (k - (out_lo + (hl - l)))]
    }
    requires cell_free::<T>() ==> forall k in out_hi..d0 + orig_a.len() + orig_b.len() { d_fin[k] == d_pre[k] }
    requires cell_free::<T>() && ordered_ok ==> seq_sorted_range::<T, L>(orig_a, 0, orig_a.len()) && seq_sorted_range::<
        T,
        L
    >(orig_b, 0, orig_b.len())
    ensures cell_free::<T>() ==> seq_perm(d_fin.subrange(d0, d0 + orig_a.len() + orig_b.len()), orig_a.concat(orig_b))
    ensures cell_free::<T>() && ordered_ok ==> seq_sorted_range::<T, L>(d_fin, d0, d0 + orig_a.len() + orig_b.len())
    ensures cell_free::<T>() && ordered_ok ==> seq_stable_less::<T, L>(
        d_fin.subrange(d0, d0 + orig_a.len() + orig_b.len()),
        orig_a.concat(orig_b),
    )
{
    if cell_free::<T>() {
        merge_finish_perm(orig_a, orig_b, d_pre, d_fin, d0, out_lo, out_hi, l, hl, r, hr);
        if ordered_ok {
            merge_finish_stable::<T, L>(orig_a, orig_b, d_pre, d_fin, d0, out_lo, out_hi, l, hl, r, hr);
            merge_finish_ord::<T, L>(orig_a, orig_b, d_pre, d_fin, d0, out_lo, out_hi, l, hl, r, hr);
        }
    }
}

lemma merge_eq_outside_step_cf<T>(d0_s: Seq<T>, d1_s: Seq<T>, s0: Seq<T>, a: int, b: int, idx: int, val: T)
    requires 0 <= a && a <= idx && idx < b && b <= d0_s.len() && s0.len() == d0_s.len()
    requires cell_free::<T>() ==> seq_eq_outside(d0_s, s0, a, b) && d1_s == d0_s.update(idx, val)
    ensures cell_free::<T>() ==> seq_eq_outside(d1_s, s0, a, b)
{
    if cell_free::<T>() {
        seq_eq_outside_update(d0_s, s0, a, b, idx, val);
    }
}

@always_inline
const fn slice_copy_one<T>(dst: []mut T, di: usize, src: []mut T, si: usize)
    requires di < dst.len() && si < src.len() && sizeof(T) > 0
    ensures dst.view() == old(dst.view()).update(di as int, src.view()[si as int])
    ensures src.view() == old(src.view())
    panics if false
{
    unsafe {
        memcpy(dst.ptr + di, src.ptr + si, sizeof(T));
    }
}

@always_inline
const fn slice_move_one<T>(v: []mut T, di: usize, si: usize)
    requires di < v.len() && si < v.len() && sizeof(T) > 0
    ensures v.view() == old(v.view()).update(di as int, old(v.view())[si as int])
    panics if false
{
    unsafe {
        memmove(v.ptr + di, v.ptr + si, sizeof(T));
    }
}

lemma seq_sorted_subrange_zero<T, L: SortLess<T>>(s: Seq<T>, lo: int, hi: int)
    requires seq_sorted_range::<T, L>(s, lo, hi)
    ensures seq_sorted_range::<T, L>(s.subrange(lo, hi), 0, hi - lo)
{
    let sub = s.subrange(lo, hi);
    let mut i: int = 0;
    while i < hi - lo - 1
        invariant 0 <= i && (hi - lo - 1 < 0 || i <= hi - lo - 1)
        invariant forall q in 0..i { !L::lt_spec(&sub[q + 1], &sub[q]) }
        decreases hi - lo - i
    {
        assert sub[i] == s[lo + i] && sub[i + 1] == s[lo + i + 1] by {};
        i += 1;
    }
}

// Out-of-place linear stable merge of sorted runs `v[a..m]` and `v[m..b]` into scratch `d[0..b - a]`.
// Ties take from the left run first to preserve stability.
fn stable_merge_linear<T, L: SortLess<T>>(v: []mut T, a: usize, m: usize, b: usize, d: []mut T, less: L)
    requires a <= m && m <= b && b <= v.len() && b - a <= d.len() && sizeof(T) > 0
    ensures v.view().len() == old(v.view()).len() && d.view().len() == old(d.view()).len()
    ensures cell_free::<T>() ==> v.view() == old(v.view())
    ensures cell_free::<T>() ==> seq_perm(
        d.view().subrange(0, (b - a) as int),
        old(v.view()).subrange(a as int, b as int),
    )
    ensures cell_free::<T>() && L::ordered() && seq_sorted_range::<T, L>(old(v.view()), a as int, m as int) && seq_sorted_range::<
        T,
        L
    >(old(v.view()), m as int, b as int) ==> seq_sorted_range::<T, L>(d.view(), 0, (b - a) as int) && seq_stable_less::<
        T,
        L
    >(d.view().subrange(0, (b - a) as int), old(v.view()).subrange(a as int, b as int))
    panics if true
{
    ghost let s0 = v.view();
    ghost let orig_a = s0.subrange(a as int, m as int);
    ghost let orig_b = s0.subrange(m as int, b as int);
    ghost let ord_ok = L::ordered() && seq_sorted_range::<T, L>(s0, a as int, m as int) && seq_sorted_range::<T, L>(
        s0,
        m as int,
        b as int,
    );
    assert orig_a.concat(orig_b) == s0.subrange(a as int, b as int) by {};

    assert ord_ok ==> seq_sorted_range::<T, L>(orig_a, 0, orig_a.len()) && seq_sorted_range::<T, L>(
        orig_b,
        0,
        orig_b.len(),
    ) by {
        if ord_ok {
            seq_sorted_subrange_zero::<T, L>(s0, a as int, m as int);
            seq_sorted_subrange_zero::<T, L>(s0, m as int, b as int);
        }
    };
    let la = m - a;
    let lb = b - m;
    merge_state_init::<T, L>(orig_a, orig_b, d.view(), 0, ord_ok);
    let mut l: usize = 0;
    let mut r: usize = 0;
    let mut out: usize = 0;
    while l < la && r < lb
        invariant l <= la && r <= lb && out == l + r
        invariant v.view().len() == s0.len() && d.view().len() == old(d.view()).len()
        invariant cell_free::<T>() ==> v.view() == s0
        invariant cell_free::<T>() ==> merge_perm(
            orig_a,
            orig_b,
            d.view(),
            0,
            out as int,
            (la + lb) as int,
            l as int,
            la as int,
            r as int,
            lb as int,
        )
        invariant cell_free::<T>() && ord_ok ==> merge_stable::<T, L>(
            orig_a,
            orig_b,
            d.view(),
            0,
            out as int,
            (la + lb) as int,
            l as int,
            la as int,
            r as int,
            lb as int,
        ) && seq_sorted_range::<T, L>(d.view(), 0, out as int) && seq_sorted_range::<T, L>(
            d.view(),
            (la + lb) as int,
            (la + lb) as int,
        ) && merge_lo_ok::<T, L>(orig_a, orig_b, d.view(), 0, out as int, l as int, la as int, r as int, lb as int) && merge_hi_ok::<
            T,
            L
        >(orig_a, orig_b, d.view(), 0, (la + lb) as int, l as int, la as int, r as int, lb as int)
        decreases (la - l) as int + (lb - r) as int
    {
        let take_b = less.lt(&unsafe v.ptr[m + r], &unsafe v.ptr[a + l]);
        let src_i = if take_b {
            m + r
        } else {
            a + l
        };
        ghost let d_pre = d.view();
        slice_copy_one(d, out, v, src_i);
        merge_step_front_cf::<T, L>(
            less,
            orig_a,
            orig_b,
            d_pre,
            d.view(),
            0,
            out as int,
            (la + lb) as int,
            l as int,
            la as int,
            r as int,
            lb as int,
            take_b,
            ord_ok,
        );
        r += take_b as usize;
        l += (!take_b) as usize;
        out += 1;
    }
    ghost let d_mid = d.view();
    if l < la {
        slice_copy(d, out, v, a + l, la - l);
    } else {
        slice_copy(d, out, v, m + r, lb - r);
    }
    merge_finish_cf::<T, L>(
        orig_a,
        orig_b,
        d_mid,
        d.view(),
        0,
        out as int,
        (la + lb) as int,
        l as int,
        la as int,
        r as int,
        lb as int,
        ord_ok,
    );
}

// Branchless front step of bidirectional stable merge: compares `v[a + l]` vs `v[m + r]` and writes
// the smaller element to `d[out_lo]`, returning true if taken from the left run (`<=` keeps stability).
@always_inline
fn stable_merge_bidir_front<T, L: SortLess<T>>(
    v: []mut T,
    a: usize,
    m: usize,
    b: usize,
    d: []mut T,
    out_lo: usize,
    out_hi: usize,
    l: usize,
    hl: usize,
    r: usize,
    hr: usize,
    less: L,
) bool
    requires a <= m && m <= b && b <= v.len() && b - a <= d.len() && sizeof(T) > 0
    requires out_lo < out_hi && out_hi <= b - a && l < m - a && hl <= m - a && r < b - m && hr <= b - m
    requires cell_free::<T>() && l <= hl && r <= hr ==> merge_perm(
        v.view().subrange(a as int, m as int),
        v.view().subrange(m as int, b as int),
        d.view(),
        0,
        out_lo as int,
        out_hi as int,
        l as int,
        hl as int,
        r as int,
        hr as int,
    )
    requires cell_free::<T>() && L::ordered() && seq_sorted_range::<T, L>(v.view(), a as int, m as int) && seq_sorted_range::<
        T,
        L
    >(v.view(), m as int, b as int) && l <= hl && r <= hr ==> merge_stable::<T, L>(
        v.view().subrange(a as int, m as int),
        v.view().subrange(m as int, b as int),
        d.view(),
        0,
        out_lo as int,
        out_hi as int,
        l as int,
        hl as int,
        r as int,
        hr as int,
    ) && seq_sorted_range::<T, L>(d.view(), 0, out_lo as int) && seq_sorted_range::<T, L>(
        d.view(),
        out_hi as int,
        (b - a) as int,
    ) && merge_lo_ok::<T, L>(
        v.view().subrange(a as int, m as int),
        v.view().subrange(m as int, b as int),
        d.view(),
        0,
        out_lo as int,
        l as int,
        hl as int,
        r as int,
        hr as int,
    ) && merge_hi_ok::<T, L>(
        v.view().subrange(a as int, m as int),
        v.view().subrange(m as int, b as int),
        d.view(),
        0,
        out_hi as int,
        l as int,
        hl as int,
        r as int,
        hr as int,
    ) && (out_lo > 0 && out_hi < b - a ==> !L::lt_spec(&d.view()[out_hi as int], &d.view()[out_lo as int - 1]))
    ensures |take_b| v.view().len() == old(v.view()).len() && d.view().len() == old(d.view()).len()
    ensures |take_b| cell_free::<T>() ==> v.view() == old(v.view())
    ensures |take_b| cell_free::<T>() && l <= hl && r <= hr && l + (!take_b) as usize <= hl && r + take_b as usize <= hr ==> merge_perm(
        old(v.view()).subrange(a as int, m as int),
        old(v.view()).subrange(m as int, b as int),
        d.view(),
        0,
        out_lo as int + 1,
        out_hi as int,
        (l + (!take_b) as usize) as int,
        hl as int,
        (r + take_b as usize) as int,
        hr as int,
    )
    ensures |take_b| cell_free::<T>() && L::ordered() && seq_sorted_range::<T, L>(old(v.view()), a as int, m as int) && seq_sorted_range::<
        T,
        L
    >(old(v.view()), m as int, b as int) && l <= hl && r <= hr && l + (!take_b) as usize <= hl && r + take_b as usize <= hr ==> merge_stable::<
        T,
        L
    >(
        old(v.view()).subrange(a as int, m as int),
        old(v.view()).subrange(m as int, b as int),
        d.view(),
        0,
        out_lo as int + 1,
        out_hi as int,
        (l + (!take_b) as usize) as int,
        hl as int,
        (r + take_b as usize) as int,
        hr as int,
    ) && seq_sorted_range::<T, L>(d.view(), 0, out_lo as int + 1) && seq_sorted_range::<T, L>(
        d.view(),
        out_hi as int,
        (b - a) as int,
    ) && merge_lo_ok::<T, L>(
        old(v.view()).subrange(a as int, m as int),
        old(v.view()).subrange(m as int, b as int),
        d.view(),
        0,
        out_lo as int + 1,
        (l + (!take_b) as usize) as int,
        hl as int,
        (r + take_b as usize) as int,
        hr as int,
    ) && merge_hi_ok::<T, L>(
        old(v.view()).subrange(a as int, m as int),
        old(v.view()).subrange(m as int, b as int),
        d.view(),
        0,
        out_hi as int,
        (l + (!take_b) as usize) as int,
        hl as int,
        (r + take_b as usize) as int,
        hr as int,
    ) && (out_hi < b - a ==> !L::lt_spec(&d.view()[out_hi as int], &d.view()[out_lo as int]))
    panics if true
{
    ghost let s0 = v.view();
    ghost let orig_a = s0.subrange(a as int, m as int);
    ghost let orig_b = s0.subrange(m as int, b as int);
    ghost let ord_ok = L::ordered() && seq_sorted_range::<T, L>(s0, a as int, m as int) && seq_sorted_range::<T, L>(
        s0,
        m as int,
        b as int,
    );

    assert ord_ok ==> seq_sorted_range::<T, L>(orig_a, 0, orig_a.len()) && seq_sorted_range::<T, L>(
        orig_b,
        0,
        orig_b.len(),
    ) by {
        if ord_ok {
            seq_sorted_subrange_zero::<T, L>(s0, a as int, m as int);
            seq_sorted_subrange_zero::<T, L>(s0, m as int, b as int);
        }
    };
    let take_b = less.lt(&unsafe v.ptr[m + r], &unsafe v.ptr[a + l]);
    let src_lo = if take_b {
        m + r
    } else {
        a + l
    };
    ghost let d_pre = d.view();
    slice_copy_one(d, out_lo, v, src_lo);
    if l <= hl && r <= hr && l + (!take_b) as usize <= hl && r + take_b as usize <= hr {
        merge_step_front_cf::<T, L>(
            less,
            orig_a,
            orig_b,
            d_pre,
            d.view(),
            0,
            out_lo as int,
            out_hi as int,
            l as int,
            hl as int,
            r as int,
            hr as int,
            take_b,
            ord_ok,
        );
    }
    return take_b;
}

// Branchless back step of bidirectional stable merge: compares `v[a + hl - 1]` vs `v[m + hr - 1]`
// and writes the larger element to `d[out_hi - 1]`, returning true if taken from the right run (`>=` keeps stability).
@always_inline
fn stable_merge_bidir_back<T, L: SortLess<T>>(
    v: []mut T,
    a: usize,
    m: usize,
    b: usize,
    d: []mut T,
    out_lo: usize,
    out_hi: usize,
    l: usize,
    hl: usize,
    r: usize,
    hr: usize,
    less: L,
) bool
    requires a <= m && m <= b && b <= v.len() && b - a <= d.len() && sizeof(T) > 0
    requires out_lo < out_hi && out_hi <= b - a && l <= m - a && hl > 0 && hl <= m - a && r <= b - m && hr > 0 && hr <= b - m
    requires cell_free::<T>() && l <= hl && r <= hr ==> merge_perm(
        v.view().subrange(a as int, m as int),
        v.view().subrange(m as int, b as int),
        d.view(),
        0,
        out_lo as int,
        out_hi as int,
        l as int,
        hl as int,
        r as int,
        hr as int,
    )
    requires cell_free::<T>() && L::ordered() && seq_sorted_range::<T, L>(v.view(), a as int, m as int) && seq_sorted_range::<
        T,
        L
    >(v.view(), m as int, b as int) && l <= hl && r <= hr ==> merge_stable::<T, L>(
        v.view().subrange(a as int, m as int),
        v.view().subrange(m as int, b as int),
        d.view(),
        0,
        out_lo as int,
        out_hi as int,
        l as int,
        hl as int,
        r as int,
        hr as int,
    ) && seq_sorted_range::<T, L>(d.view(), 0, out_lo as int) && seq_sorted_range::<T, L>(
        d.view(),
        out_hi as int,
        (b - a) as int,
    ) && merge_lo_ok::<T, L>(
        v.view().subrange(a as int, m as int),
        v.view().subrange(m as int, b as int),
        d.view(),
        0,
        out_lo as int,
        l as int,
        hl as int,
        r as int,
        hr as int,
    ) && merge_hi_ok::<T, L>(
        v.view().subrange(a as int, m as int),
        v.view().subrange(m as int, b as int),
        d.view(),
        0,
        out_hi as int,
        l as int,
        hl as int,
        r as int,
        hr as int,
    ) && (out_lo > 0 && out_hi < b - a ==> !L::lt_spec(&d.view()[out_hi as int], &d.view()[out_lo as int - 1]))
    ensures |take_a| v.view().len() == old(v.view()).len() && d.view().len() == old(d.view()).len()
    ensures |take_a| cell_free::<T>() ==> v.view() == old(v.view())
    ensures |take_a| cell_free::<T>() && l <= hl && r <= hr && l <= hl - take_a as usize && r <= hr - (!take_a) as usize ==> merge_perm(
        old(v.view()).subrange(a as int, m as int),
        old(v.view()).subrange(m as int, b as int),
        d.view(),
        0,
        out_lo as int,
        out_hi as int - 1,
        l as int,
        (hl - take_a as usize) as int,
        r as int,
        (hr - (!take_a) as usize) as int,
    )
    ensures |take_a| cell_free::<T>() && L::ordered() && seq_sorted_range::<T, L>(old(v.view()), a as int, m as int) && seq_sorted_range::<
        T,
        L
    >(old(v.view()), m as int, b as int) && l <= hl && r <= hr && l <= hl - take_a as usize && r <= hr - (!take_a) as usize ==> merge_stable::<
        T,
        L
    >(
        old(v.view()).subrange(a as int, m as int),
        old(v.view()).subrange(m as int, b as int),
        d.view(),
        0,
        out_lo as int,
        out_hi as int - 1,
        l as int,
        (hl - take_a as usize) as int,
        r as int,
        (hr - (!take_a) as usize) as int,
    ) && seq_sorted_range::<T, L>(d.view(), 0, out_lo as int) && seq_sorted_range::<T, L>(
        d.view(),
        out_hi as int - 1,
        (b - a) as int,
    ) && merge_lo_ok::<T, L>(
        old(v.view()).subrange(a as int, m as int),
        old(v.view()).subrange(m as int, b as int),
        d.view(),
        0,
        out_lo as int,
        l as int,
        (hl - take_a as usize) as int,
        r as int,
        (hr - (!take_a) as usize) as int,
    ) && merge_hi_ok::<T, L>(
        old(v.view()).subrange(a as int, m as int),
        old(v.view()).subrange(m as int, b as int),
        d.view(),
        0,
        out_hi as int - 1,
        l as int,
        (hl - take_a as usize) as int,
        r as int,
        (hr - (!take_a) as usize) as int,
    ) && (out_lo > 0 ==> !L::lt_spec(&d.view()[out_hi as int - 1], &d.view()[out_lo as int - 1]))
    panics if true
{
    ghost let s0 = v.view();
    ghost let orig_a = s0.subrange(a as int, m as int);
    ghost let orig_b = s0.subrange(m as int, b as int);
    ghost let ord_ok = L::ordered() && seq_sorted_range::<T, L>(s0, a as int, m as int) && seq_sorted_range::<T, L>(
        s0,
        m as int,
        b as int,
    );

    assert ord_ok ==> seq_sorted_range::<T, L>(orig_a, 0, orig_a.len()) && seq_sorted_range::<T, L>(
        orig_b,
        0,
        orig_b.len(),
    ) by {
        if ord_ok {
            seq_sorted_subrange_zero::<T, L>(s0, a as int, m as int);
            seq_sorted_subrange_zero::<T, L>(s0, m as int, b as int);
        }
    };
    let take_a = less.lt(&unsafe v.ptr[m + hr - 1], &unsafe v.ptr[a + hl - 1]);
    let src_hi = if take_a {
        a + hl - 1
    } else {
        m + hr - 1
    };
    ghost let d_pre = d.view();
    slice_copy_one(d, out_hi - 1, v, src_hi);
    if l <= hl && r <= hr && l <= hl - take_a as usize && r <= hr - (!take_a) as usize {
        merge_step_back_cf::<T, L>(
            less,
            orig_a,
            orig_b,
            d_pre,
            d.view(),
            0,
            out_lo as int,
            out_hi as int,
            l as int,
            hl as int,
            r as int,
            hr as int,
            take_a,
            ord_ok,
        );
    }
    return take_a;
}

// Finish the remaining middle window `[out_lo0, out_hi)` of a bidirectional merge once the front
// and back cursors stop advancing in pairs, draining whichever run tail remains.
@always_inline
fn stable_merge_bidir_tail<T, L: SortLess<T>>(
    v: []mut T,
    a: usize,
    m: usize,
    b: usize,
    d: []mut T,
    out_lo0: usize,
    out_hi: usize,
    l0: usize,
    hl: usize,
    r0: usize,
    hr: usize,
    less: L,
)
    requires a <= m && m <= b && b <= v.len() && b - a <= d.len() && sizeof(T) > 0
    requires l0 <= hl && hl <= m - a && r0 <= hr && hr <= b - m
    requires out_lo0 == l0 + r0 && out_lo0 <= out_hi && out_hi <= b - a && b - a - out_hi == m - a - hl + (b - m - hr)
    requires cell_free::<T>() ==> merge_perm(
        v.view().subrange(a as int, m as int),
        v.view().subrange(m as int, b as int),
        d.view(),
        0,
        out_lo0 as int,
        out_hi as int,
        l0 as int,
        hl as int,
        r0 as int,
        hr as int,
    )
    requires cell_free::<T>() && L::ordered() && seq_sorted_range::<T, L>(v.view(), a as int, m as int) && seq_sorted_range::<
        T,
        L
    >(v.view(), m as int, b as int) ==> merge_stable::<T, L>(
        v.view().subrange(a as int, m as int),
        v.view().subrange(m as int, b as int),
        d.view(),
        0,
        out_lo0 as int,
        out_hi as int,
        l0 as int,
        hl as int,
        r0 as int,
        hr as int,
    ) && seq_sorted_range::<T, L>(d.view(), 0, out_lo0 as int) && seq_sorted_range::<T, L>(
        d.view(),
        out_hi as int,
        (b - a) as int,
    ) && merge_lo_ok::<T, L>(
        v.view().subrange(a as int, m as int),
        v.view().subrange(m as int, b as int),
        d.view(),
        0,
        out_lo0 as int,
        l0 as int,
        hl as int,
        r0 as int,
        hr as int,
    ) && merge_hi_ok::<T, L>(
        v.view().subrange(a as int, m as int),
        v.view().subrange(m as int, b as int),
        d.view(),
        0,
        out_hi as int,
        l0 as int,
        hl as int,
        r0 as int,
        hr as int,
    ) && (out_lo0 > 0 && out_hi < b - a ==> !L::lt_spec(&d.view()[out_hi as int], &d.view()[out_lo0 as int - 1]))
    ensures v.view().len() == old(v.view()).len() && d.view().len() == old(d.view()).len()
    ensures cell_free::<T>() ==> v.view() == old(v.view())
    ensures cell_free::<T>() ==> seq_perm(
        d.view().subrange(0, (b - a) as int),
        old(v.view()).subrange(a as int, b as int),
    )
    ensures cell_free::<T>() && L::ordered() && seq_sorted_range::<T, L>(old(v.view()), a as int, m as int) && seq_sorted_range::<
        T,
        L
    >(old(v.view()), m as int, b as int) ==> seq_sorted_range::<T, L>(d.view(), 0, (b - a) as int) && seq_stable_less::<
        T,
        L
    >(d.view().subrange(0, (b - a) as int), old(v.view()).subrange(a as int, b as int))
    panics if true
{
    ghost let s0 = v.view();
    ghost let orig_a = s0.subrange(a as int, m as int);
    ghost let orig_b = s0.subrange(m as int, b as int);
    ghost let ord_ok = L::ordered() && seq_sorted_range::<T, L>(s0, a as int, m as int) && seq_sorted_range::<T, L>(
        s0,
        m as int,
        b as int,
    );
    assert orig_a.concat(orig_b) == s0.subrange(a as int, b as int) by {};

    assert ord_ok ==> seq_sorted_range::<T, L>(orig_a, 0, orig_a.len()) && seq_sorted_range::<T, L>(
        orig_b,
        0,
        orig_b.len(),
    ) by {
        if ord_ok {
            seq_sorted_subrange_zero::<T, L>(s0, a as int, m as int);
            seq_sorted_subrange_zero::<T, L>(s0, m as int, b as int);
        }
    };
    let la = m - a;
    let lb = b - m;
    let mut l = l0;
    let mut r = r0;
    let mut out_lo = out_lo0;
    while l < hl && r < hr
        invariant l <= hl && hl <= la && r <= hr && hr <= lb
        invariant out_lo == l + r && out_lo <= out_hi && out_hi <= la + lb && la + lb - out_hi == la - hl + (lb - hr)
        invariant v.view().len() == s0.len() && d.view().len() == old(d.view()).len()
        invariant cell_free::<T>() ==> v.view() == s0
        invariant cell_free::<T>() ==> merge_perm(
            orig_a,
            orig_b,
            d.view(),
            0,
            out_lo as int,
            out_hi as int,
            l as int,
            hl as int,
            r as int,
            hr as int,
        )
        invariant cell_free::<T>() && ord_ok ==> merge_stable::<T, L>(
            orig_a,
            orig_b,
            d.view(),
            0,
            out_lo as int,
            out_hi as int,
            l as int,
            hl as int,
            r as int,
            hr as int,
        ) && seq_sorted_range::<T, L>(d.view(), 0, out_lo as int) && seq_sorted_range::<T, L>(
            d.view(),
            out_hi as int,
            (la + lb) as int,
        ) && merge_lo_ok::<T, L>(orig_a, orig_b, d.view(), 0, out_lo as int, l as int, hl as int, r as int, hr as int) && merge_hi_ok::<
            T,
            L
        >(orig_a, orig_b, d.view(), 0, out_hi as int, l as int, hl as int, r as int, hr as int) && (out_lo > 0 && out_hi < la + lb ==> !L::lt_spec(
            &d.view()[out_hi as int],
            &d.view()[out_lo as int - 1],
        ))
        decreases (hl - l) as int + (hr - r) as int
    {
        let take_b = stable_merge_bidir_front(v, a, m, b, d, out_lo, out_hi, l, hl, r, hr, less);
        r += take_b as usize;
        l += (!take_b) as usize;
        out_lo += 1;
    }
    ghost let d_mid = d.view();
    if l < hl {
        slice_copy(d, out_lo, v, a + l, hl - l);
        merge_finish_cf::<T, L>(
            orig_a,
            orig_b,
            d_mid,
            d.view(),
            0,
            out_lo as int,
            out_hi as int,
            l as int,
            hl as int,
            r as int,
            hr as int,
            ord_ok,
        );
    } else {
        slice_copy(d, out_lo, v, m + r, hr - r);
        merge_finish_cf::<T, L>(
            orig_a,
            orig_b,
            d_mid,
            d.view(),
            0,
            out_lo as int,
            out_hi as int,
            l as int,
            hl as int,
            r as int,
            hr as int,
            ord_ok,
        );
    }
}

fn stable_merge_bidir<T, L: SortLess<T>>(v: []mut T, a: usize, m: usize, b: usize, d: []mut T, less: L)
    requires a <= m && m <= b && b <= v.len() && b - a <= d.len() && sizeof(T) > 0
    ensures v.view().len() == old(v.view()).len() && d.view().len() == old(d.view()).len()
    ensures cell_free::<T>() ==> v.view() == old(v.view())
    ensures cell_free::<T>() ==> seq_perm(
        d.view().subrange(0, (b - a) as int),
        old(v.view()).subrange(a as int, b as int),
    )
    ensures cell_free::<T>() && L::ordered() && seq_sorted_range::<T, L>(old(v.view()), a as int, m as int) && seq_sorted_range::<
        T,
        L
    >(old(v.view()), m as int, b as int) ==> seq_sorted_range::<T, L>(d.view(), 0, (b - a) as int) && seq_stable_less::<
        T,
        L
    >(d.view().subrange(0, (b - a) as int), old(v.view()).subrange(a as int, b as int))
    panics if true
{
    ghost let s0 = v.view();
    ghost let orig_a = s0.subrange(a as int, m as int);
    ghost let orig_b = s0.subrange(m as int, b as int);
    ghost let ord_ok = L::ordered() && seq_sorted_range::<T, L>(s0, a as int, m as int) && seq_sorted_range::<T, L>(
        s0,
        m as int,
        b as int,
    );
    let la = m - a;
    let lb = b - m;
    let k = la.min(lb);
    merge_state_init::<T, L>(orig_a, orig_b, d.view(), 0, ord_ok);
    let mut l: usize = 0;
    let mut r: usize = 0;
    let mut out_lo: usize = 0;
    let mut hl = la;
    let mut hr = lb;
    let mut out_hi = la + lb;
    let mut step: usize = 0;
    while step < k
        invariant step <= k && k <= la && k <= lb
        invariant l <= step && r <= step && out_lo == step && l + r == step
        invariant hl <= la && hr <= lb && la - hl <= step && lb - hr <= step && out_hi == la + lb - step && la - hl + (lb - hr) == step
        invariant v.view().len() == s0.len() && d.view().len() == old(d.view()).len()
        invariant cell_free::<T>() ==> v.view() == s0
        invariant cell_free::<T>() && l <= hl && r <= hr ==> merge_perm(
            orig_a,
            orig_b,
            d.view(),
            0,
            out_lo as int,
            out_hi as int,
            l as int,
            hl as int,
            r as int,
            hr as int,
        )
        invariant cell_free::<T>() && ord_ok && l <= hl && r <= hr ==> merge_stable::<T, L>(
            orig_a,
            orig_b,
            d.view(),
            0,
            out_lo as int,
            out_hi as int,
            l as int,
            hl as int,
            r as int,
            hr as int,
        ) && seq_sorted_range::<T, L>(d.view(), 0, out_lo as int) && seq_sorted_range::<T, L>(
            d.view(),
            out_hi as int,
            (la + lb) as int,
        ) && merge_lo_ok::<T, L>(orig_a, orig_b, d.view(), 0, out_lo as int, l as int, hl as int, r as int, hr as int) && merge_hi_ok::<
            T,
            L
        >(orig_a, orig_b, d.view(), 0, out_hi as int, l as int, hl as int, r as int, hr as int) && (out_lo > 0 && out_hi < la + lb ==> !L::lt_spec(
            &d.view()[out_hi as int],
            &d.view()[out_lo as int - 1],
        ))
        decreases k as int - step as int
    {
        let take_b = stable_merge_bidir_front(v, a, m, b, d, out_lo, out_hi, l, hl, r, hr, less);
        l += (!take_b) as usize;
        r += take_b as usize;
        out_lo += 1;
        let take_a = stable_merge_bidir_back(v, a, m, b, d, out_lo, out_hi, l, hl, r, hr, less);
        out_hi -= 1;
        hl -= take_a as usize;
        hr -= (!take_a) as usize;
        step += 1;
    }
    if l > hl || r > hr {
        stable_merge_linear(v, a, m, b, d, less);
        return;
    }
    stable_merge_bidir_tail(v, a, m, b, d, out_lo, out_hi, l, hl, r, hr, less);
}

// Stable merge of `v[a..m]` and `v[m..b]` when the left run fits in `buf` (`m - a <= b - m`):
// copies `v[a..m]` into `buf`, then merges forward into `v[a..b]` without overwriting unread elements.
fn stable_merge_slice_left<T, L: SortLess<T>>(v: []mut T, a: usize, m: usize, b: usize, buf: []mut T, less: L)
    requires a <= m && m <= b && b <= v.len() && m - a <= b - m && m - a <= buf.len() && sizeof(T) > 0
    ensures v.view().len() == old(v.view()).len() && buf.view().len() == old(buf.view()).len()
    ensures cell_free::<T>() ==> seq_eq_outside(v.view(), old(v.view()), a as int, b as int)
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    ensures cell_free::<T>() && L::ordered() && seq_sorted_range::<T, L>(old(v.view()), a as int, m as int) && seq_sorted_range::<
        T,
        L
    >(old(v.view()), m as int, b as int) ==> seq_sorted_range::<T, L>(v.view(), a as int, b as int) && seq_stable_less::<
        T,
        L
    >(v.view(), old(v.view()))
    panics if true
{
    ghost let s0 = v.view();
    ghost let orig_a = s0.subrange(a as int, m as int);
    ghost let orig_b = s0.subrange(m as int, b as int);
    ghost let ord_ok = L::ordered() && seq_sorted_range::<T, L>(s0, a as int, m as int) && seq_sorted_range::<T, L>(
        s0,
        m as int,
        b as int,
    );
    assert orig_a.concat(orig_b) == s0.subrange(a as int, b as int) by {};

    assert ord_ok ==> seq_sorted_range::<T, L>(orig_a, 0, orig_a.len()) && seq_sorted_range::<T, L>(
        orig_b,
        0,
        orig_b.len(),
    ) by {
        if ord_ok {
            seq_sorted_subrange_zero::<T, L>(s0, a as int, m as int);
            seq_sorted_subrange_zero::<T, L>(s0, m as int, b as int);
        }
    };
    let la = m - a;
    let lb = b - m;
    merge_state_init::<T, L>(orig_a, orig_b, s0, a as int, ord_ok);
    seq_eq_outside_refl(s0, a as int, b as int);
    slice_copy(buf, 0, v, a, la);
    ghost let b0 = buf.view();
    let mut out = a;
    let mut l: usize = 0;
    let mut r: usize = 0;
    while l < la && r < lb
        invariant l <= la && r <= lb && out == a + l + r && out <= m + r
        invariant v.view().len() == s0.len() && buf.view().len() == b0.len()
        invariant cell_free::<T>() ==> buf.view() == b0
        invariant cell_free::<T>() ==> seq_eq_outside(v.view(), s0, a as int, b as int)
        invariant cell_free::<T>() ==> forall q in (m + r) as int..b as int { v.view()[q] == s0[q] }
        invariant cell_free::<T>() ==> merge_perm(
            orig_a,
            orig_b,
            v.view(),
            a as int,
            out as int,
            b as int,
            l as int,
            la as int,
            r as int,
            lb as int,
        )
        invariant cell_free::<T>() && ord_ok ==> merge_stable::<T, L>(
            orig_a,
            orig_b,
            v.view(),
            a as int,
            out as int,
            b as int,
            l as int,
            la as int,
            r as int,
            lb as int,
        ) && seq_sorted_range::<T, L>(v.view(), a as int, out as int) && seq_sorted_range::<T, L>(
            v.view(),
            b as int,
            b as int,
        ) && merge_lo_ok::<T, L>(
            orig_a,
            orig_b,
            v.view(),
            a as int,
            out as int,
            l as int,
            la as int,
            r as int,
            lb as int,
        ) && merge_hi_ok::<T, L>(orig_a, orig_b, v.view(), a as int, b as int, l as int, la as int, r as int, lb as int)
        decreases (la - l) as int + (lb - r) as int
    {
        let take_r = less.lt(&unsafe v.ptr[m + r], &unsafe buf.ptr[l]);
        ghost let v_pre = v.view();
        if take_r {
            slice_move_one(v, out, m + r);
            merge_eq_outside_step_cf(v_pre, v.view(), s0, a as int, b as int, out as int, orig_b[r as int]);
            merge_step_front_cf::<T, L>(
                less,
                orig_a,
                orig_b,
                v_pre,
                v.view(),
                a as int,
                out as int,
                b as int,
                l as int,
                la as int,
                r as int,
                lb as int,
                true,
                ord_ok,
            );
            r += 1;
        } else {
            slice_copy_one(v, out, buf, l);
            merge_eq_outside_step_cf(v_pre, v.view(), s0, a as int, b as int, out as int, orig_a[l as int]);
            merge_step_front_cf::<T, L>(
                less,
                orig_a,
                orig_b,
                v_pre,
                v.view(),
                a as int,
                out as int,
                b as int,
                l as int,
                la as int,
                r as int,
                lb as int,
                false,
                ord_ok,
            );
            l += 1;
        }
        out += 1;
    }
    ghost let v_mid = v.view();
    slice_copy(v, out, buf, l, la - l);
    merge_slice_finish_cf::<T, L>(
        less,
        s0,
        orig_a,
        orig_b,
        v_mid,
        v.view(),
        a as int,
        b as int,
        out as int,
        b as int,
        l as int,
        la as int,
        r as int,
        lb as int,
        ord_ok,
    );
}

// Stable merge of `v[a..m]` and `v[m..b]` when the right run fits in `buf` (`b - m < m - a`):
// copies `v[m..b]` into `buf`, then merges backward from `b` down to `a` so unread left elements stay intact.
fn stable_merge_slice_right<T, L: SortLess<T>>(v: []mut T, a: usize, m: usize, b: usize, buf: []mut T, less: L)
    requires a <= m && m <= b && b <= v.len() && b - m < m - a && b - m <= buf.len() && sizeof(T) > 0
    ensures v.view().len() == old(v.view()).len() && buf.view().len() == old(buf.view()).len()
    ensures cell_free::<T>() ==> seq_eq_outside(v.view(), old(v.view()), a as int, b as int)
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    ensures cell_free::<T>() && L::ordered() && seq_sorted_range::<T, L>(old(v.view()), a as int, m as int) && seq_sorted_range::<
        T,
        L
    >(old(v.view()), m as int, b as int) ==> seq_sorted_range::<T, L>(v.view(), a as int, b as int) && seq_stable_less::<
        T,
        L
    >(v.view(), old(v.view()))
    panics if true
{
    ghost let s0 = v.view();
    ghost let orig_a = s0.subrange(a as int, m as int);
    ghost let orig_b = s0.subrange(m as int, b as int);
    ghost let ord_ok = L::ordered() && seq_sorted_range::<T, L>(s0, a as int, m as int) && seq_sorted_range::<T, L>(
        s0,
        m as int,
        b as int,
    );
    assert orig_a.concat(orig_b) == s0.subrange(a as int, b as int) by {};

    assert ord_ok ==> seq_sorted_range::<T, L>(orig_a, 0, orig_a.len()) && seq_sorted_range::<T, L>(
        orig_b,
        0,
        orig_b.len(),
    ) by {
        if ord_ok {
            seq_sorted_subrange_zero::<T, L>(s0, a as int, m as int);
            seq_sorted_subrange_zero::<T, L>(s0, m as int, b as int);
        }
    };
    let la = m - a;
    let lb = b - m;
    merge_state_init::<T, L>(orig_a, orig_b, s0, a as int, ord_ok);
    seq_eq_outside_refl(s0, a as int, b as int);
    slice_copy(buf, 0, v, m, lb);
    ghost let b0 = buf.view();
    let mut out = b;
    let mut hl = la;
    let mut hr = lb;
    while hl > 0 && hr > 0
        invariant hl <= la && hr <= lb && out == a + hl + hr && a + hl <= out
        invariant v.view().len() == s0.len() && buf.view().len() == b0.len()
        invariant cell_free::<T>() ==> buf.view() == b0
        invariant cell_free::<T>() ==> seq_eq_outside(v.view(), s0, a as int, b as int)
        invariant cell_free::<T>() ==> forall q in a as int..(a + hl) as int { v.view()[q] == s0[q] }
        invariant cell_free::<T>() ==> merge_perm(
            orig_a,
            orig_b,
            v.view(),
            a as int,
            a as int,
            out as int,
            0,
            hl as int,
            0,
            hr as int,
        )
        invariant cell_free::<T>() && ord_ok ==> merge_stable::<T, L>(
            orig_a,
            orig_b,
            v.view(),
            a as int,
            a as int,
            out as int,
            0,
            hl as int,
            0,
            hr as int,
        ) && seq_sorted_range::<T, L>(v.view(), a as int, a as int) && seq_sorted_range::<T, L>(
            v.view(),
            out as int,
            b as int,
        ) && merge_lo_ok::<T, L>(orig_a, orig_b, v.view(), a as int, a as int, 0, hl as int, 0, hr as int) && merge_hi_ok::<
            T,
            L
        >(orig_a, orig_b, v.view(), a as int, out as int, 0, hl as int, 0, hr as int)
        decreases hl as int + hr as int
    {
        let take_l = less.lt(&unsafe buf.ptr[hr - 1], &unsafe v.ptr[a + hl - 1]);
        out -= 1;
        ghost let v_pre = v.view();
        if take_l {
            slice_move_one(v, out, a + hl - 1);
            merge_eq_outside_step_cf(v_pre, v.view(), s0, a as int, b as int, out as int, orig_a[hl as int - 1]);
            merge_step_back_cf::<T, L>(
                less,
                orig_a,
                orig_b,
                v_pre,
                v.view(),
                a as int,
                a as int,
                out as int + 1,
                0,
                hl as int,
                0,
                hr as int,
                true,
                ord_ok,
            );
            hl -= 1;
        } else {
            slice_copy_one(v, out, buf, hr - 1);
            merge_eq_outside_step_cf(v_pre, v.view(), s0, a as int, b as int, out as int, orig_b[hr as int - 1]);
            merge_step_back_cf::<T, L>(
                less,
                orig_a,
                orig_b,
                v_pre,
                v.view(),
                a as int,
                a as int,
                out as int + 1,
                0,
                hl as int,
                0,
                hr as int,
                false,
                ord_ok,
            );
            hr -= 1;
        }
    }
    ghost let v_mid = v.view();
    slice_copy(v, a + hl, buf, 0, hr);
    merge_slice_finish_cf::<T, L>(
        less,
        s0,
        orig_a,
        orig_b,
        v_mid,
        v.view(),
        a as int,
        b as int,
        a as int,
        out as int,
        0,
        hl as int,
        0,
        hr as int,
        ord_ok,
    );
}

fn stable_merge_slice<T, L: SortLess<T>>(v: []mut T, a: usize, m: usize, b: usize, buf: []mut T, less: L)
    requires a <= m && m <= b && b <= v.len() && (m - a).min(b - m) <= buf.len() && sizeof(T) > 0
    ensures v.view().len() == old(v.view()).len() && buf.view().len() == old(buf.view()).len()
    ensures cell_free::<T>() ==> seq_eq_outside(v.view(), old(v.view()), a as int, b as int)
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    ensures cell_free::<T>() && L::ordered() && seq_sorted_range::<T, L>(old(v.view()), a as int, m as int) && seq_sorted_range::<
        T,
        L
    >(old(v.view()), m as int, b as int) ==> seq_sorted_range::<T, L>(v.view(), a as int, b as int) && seq_stable_less::<
        T,
        L
    >(v.view(), old(v.view()))
    panics if true
{
    if m - a <= b - m {
        stable_merge_slice_left(v, a, m, b, buf, less);
    } else {
        stable_merge_slice_right(v, a, m, b, buf, less);
    }
}

lemma merge_slice_finish_cf<T, L: SortLess<T>>(
    less: L,
    s0: Seq<T>,
    orig_a: Seq<T>,
    orig_b: Seq<T>,
    v_mid: Seq<T>,
    v_fin: Seq<T>,
    a: int,
    b: int,
    out_lo: int,
    out_hi: int,
    l: int,
    hl: int,
    r: int,
    hr: int,
    ordered_ok: bool,
)
    requires 0 <= a && a <= out_lo && out_lo <= out_hi && out_hi <= b && b <= s0.len() && b - a == orig_a.len() + orig_b.len()
    requires 0 <= l && l <= hl && hl <= orig_a.len() && 0 <= r && r <= hr && hr <= orig_b.len() && (l == hl || r == hr)
    requires out_lo - a == l + r && b - out_hi == orig_a.len() - hl + (orig_b.len() - hr)
    requires cell_free::<T>() ==> orig_a.concat(orig_b) == s0.subrange(a, b)
    requires cell_free::<T>() ==> seq_eq_outside(v_mid, s0, a, b)
    requires cell_free::<T>() ==> merge_perm(orig_a, orig_b, v_mid, a, out_lo, out_hi, l, hl, r, hr)
    requires cell_free::<T>() && ordered_ok ==> merge_stable::<T, L>(
        orig_a,
        orig_b,
        v_mid,
        a,
        out_lo,
        out_hi,
        l,
        hl,
        r,
        hr,
    ) && seq_sorted_range::<T, L>(v_mid, a, out_lo) && seq_sorted_range::<T, L>(v_mid, out_hi, b) && merge_lo_ok::<T, L>(
        orig_a,
        orig_b,
        v_mid,
        a,
        out_lo,
        l,
        hl,
        r,
        hr,
    ) && merge_hi_ok::<T, L>(orig_a, orig_b, v_mid, a, out_hi, l, hl, r, hr) && (out_lo > a && out_hi < b ==> !L::lt_spec(
        &v_mid[out_hi],
        &v_mid[out_lo - 1],
    ))
    requires cell_free::<T>() ==> v_fin.len() == v_mid.len()
    requires cell_free::<T>() ==> forall k in 0..a { v_fin[k] == v_mid[k] } && forall k in b..s0.len() as int {
        v_fin[k] == v_mid[k]
    }
    requires cell_free::<T>() ==> forall k in a..out_lo { v_fin[k] == v_mid[k] }
    requires cell_free::<T>() ==> forall k in out_lo..out_lo + (hl - l) { v_fin[k] == orig_a[l + (k - out_lo)] }
    requires cell_free::<T>() ==> forall k in out_lo + (hl - l)..out_hi {
        v_fin[k] == orig_b[r + (k - (out_lo + (hl - l)))]
    }
    requires cell_free::<T>() ==> forall k in out_hi..b { v_fin[k] == v_mid[k] }
    requires cell_free::<T>() && ordered_ok ==> L::ordered() && seq_sorted_range::<T, L>(orig_a, 0, orig_a.len()) && seq_sorted_range::<
        T,
        L
    >(orig_b, 0, orig_b.len())
    ensures cell_free::<T>() ==> seq_eq_outside(v_fin, s0, a, b) && seq_perm(v_fin, s0)
    ensures cell_free::<T>() && ordered_ok ==> seq_sorted_range::<T, L>(v_fin, a, b) && seq_stable_less::<T, L>(
        v_fin,
        s0,
    )
{
    if cell_free::<T>() {
        assert seq_eq_outside(v_fin, v_mid, a, b) by {};
        seq_eq_outside_trans(v_fin, v_mid, s0, a, b);
        merge_finish_perm(orig_a, orig_b, v_mid, v_fin, a, out_lo, out_hi, l, hl, r, hr);
        if ordered_ok {
            merge_finish_stable::<T, L>(orig_a, orig_b, v_mid, v_fin, a, out_lo, out_hi, l, hl, r, hr);
            merge_finish_ord::<T, L>(orig_a, orig_b, v_mid, v_fin, a, out_lo, out_hi, l, hl, r, hr);
        }
        assert forall q in 0..a { v_fin.take(a)[q] == s0.take(a)[q] } by {};
        assert v_fin.take(a) == s0.take(a) by {};
        assert forall k in 0..s0.len() - b { v_fin.skip(b)[k] == s0.skip(b)[k] } by {};
        assert v_fin.skip(b) == s0.skip(b) by {};
        seq_perm_sub(v_fin, s0, a, b);
        if ordered_ok {
            seq_stable_less_sub::<T, L>(less, v_fin, s0, a, b);
        }
    }
}

lemma seq_sorted_range_concat<T, L: SortLess<T>>(s: Seq<T>, a: int, m: int, b: int)
    requires 0 <= a && a < m && m < b && b <= s.len()
    requires seq_sorted_range::<T, L>(s, a, m) && seq_sorted_range::<T, L>(s, m, b)
    requires !L::lt_spec(&s[m], &s[m - 1])
    ensures seq_sorted_range::<T, L>(s, a, b)
{}

lemma merge_copy_back_cf<T, L: SortLess<T>>(less: L, s0: Seq<T>, buf: Seq<T>, v1: Seq<T>, a: int, m: int, b: int)
    requires 0 <= a && a <= m && m <= b && b <= s0.len() && b - a <= buf.len() && v1.len() == s0.len()
    requires cell_free::<T>() ==> seq_perm(buf.subrange(0, b - a), s0.subrange(a, b))
    requires cell_free::<T>() ==> forall k in 0..a { v1[k] == s0[k] } && forall k in a..b { v1[k] == buf[k - a] } && forall k in b..s0.len() as int {
        v1[k] == s0[k]
    }
    requires cell_free::<T>() && L::ordered() && seq_sorted_range::<T, L>(s0, a, m) && seq_sorted_range::<T, L>(
        s0,
        m,
        b,
    ) ==> seq_sorted_range::<T, L>(buf, 0, b - a) && seq_stable_less::<T, L>(buf.subrange(0, b - a), s0.subrange(a, b))
    ensures cell_free::<T>() ==> seq_eq_outside(v1, s0, a, b) && seq_perm(v1, s0)
    ensures cell_free::<T>() && L::ordered() && seq_sorted_range::<T, L>(s0, a, m) && seq_sorted_range::<T, L>(s0, m, b) ==> seq_sorted_range::<
        T,
        L
    >(v1, a, b) && seq_stable_less::<T, L>(v1, s0)
{
    if cell_free::<T>() {
        assert v1.take(a) == s0.take(a) && v1.skip(b) == s0.skip(b) && v1.subrange(a, b) == buf.subrange(0, b - a) by {};
        seq_perm_sub(v1, s0, a, b);
        if L::ordered() && seq_sorted_range::<T, L>(s0, a, m) && seq_sorted_range::<T, L>(s0, m, b) {
            seq_stable_less_sub::<T, L>(less, v1, s0, a, b);
            let mut i = a;
            while i < b - 1
                invariant a <= i && (b - 1 < a || i <= b - 1)
                invariant forall q in a..i { !L::lt_spec(&v1[q + 1], &v1[q]) }
                decreases b - i
            {
                assert v1[i] == buf[i - a] && v1[i + 1] == buf[i - a + 1] by {};
                i += 1;
            }
        }
    }
}

lemma symmerge_bsearch_lt_prefix<T, L: SortLess<T>>(less: L, s: Seq<T>, slo: int, shi: int, p: int, h: int)
    requires L::ordered() && seq_sorted_range::<T, L>(s, slo, shi)
    requires 0 <= p && p < s.len() && slo <= h && h < shi && L::lt_spec(&s[h], &s[p])
    ensures forall q in slo..h + 1 { L::lt_spec(&s[q], &s[p]) }
{
    let mut i = slo;
    while i < h + 1
        invariant slo <= i && i <= h + 1
        invariant forall q in slo..i { L::lt_spec(&s[q], &s[p]) }
        decreases h + 1 - i
    {
        seq_sorted_range_pair::<T, L>(less, s, slo, shi, i, h);
        if !L::lt_spec(&s[i], &s[p]) {
            less.lt_neg_trans(&s[h], &s[i], &s[p]);
        }
        i += 1;
    }
}

lemma symmerge_bsearch_ge_suffix<T, L: SortLess<T>>(less: L, s: Seq<T>, slo: int, shi: int, p: int, h: int)
    requires L::ordered() && seq_sorted_range::<T, L>(s, slo, shi)
    requires 0 <= p && p < s.len() && slo <= h && h < shi && !L::lt_spec(&s[h], &s[p])
    ensures forall q in h..shi { !L::lt_spec(&s[q], &s[p]) }
{
    let mut i = h;
    while i < shi
        invariant h <= i && i <= shi
        invariant forall q in h..i { !L::lt_spec(&s[q], &s[p]) }
        decreases shi - i
    {
        seq_sorted_range_pair::<T, L>(less, s, slo, shi, h, i);
        less.lt_neg_trans(&s[i], &s[h], &s[p]);
        i += 1;
    }
}

lemma symmerge_bsearch_le_prefix<T, L: SortLess<T>>(less: L, s: Seq<T>, slo: int, shi: int, p: int, h: int)
    requires L::ordered() && seq_sorted_range::<T, L>(s, slo, shi)
    requires 0 <= p && p < s.len() && slo <= h && h < shi && !L::lt_spec(&s[p], &s[h])
    ensures forall q in slo..h + 1 { !L::lt_spec(&s[p], &s[q]) }
{
    let mut i = slo;
    while i < h + 1
        invariant slo <= i && i <= h + 1
        invariant forall q in slo..i { !L::lt_spec(&s[p], &s[q]) }
        decreases h + 1 - i
    {
        seq_sorted_range_pair::<T, L>(less, s, slo, shi, i, h);
        less.lt_neg_trans(&s[p], &s[h], &s[i]);
        i += 1;
    }
}

lemma symmerge_bsearch_gt_suffix<T, L: SortLess<T>>(less: L, s: Seq<T>, slo: int, shi: int, p: int, h: int)
    requires L::ordered() && seq_sorted_range::<T, L>(s, slo, shi)
    requires 0 <= p && p < s.len() && slo <= h && h < shi && L::lt_spec(&s[p], &s[h])
    ensures forall q in h..shi { L::lt_spec(&s[p], &s[q]) }
{
    let mut i = h;
    while i < shi
        invariant h <= i && i <= shi
        invariant forall q in h..i { L::lt_spec(&s[p], &s[q]) }
        decreases shi - i
    {
        seq_sorted_range_pair::<T, L>(less, s, slo, shi, h, i);
        if !L::lt_spec(&s[p], &s[i]) {
            less.lt_neg_trans(&s[p], &s[i], &s[h]);
        }
        i += 1;
    }
}

lemma symmerge_one_left_sorted<T, L: SortLess<T>>(less: L, s0: Seq<T>, s1: Seq<T>, a: int, b: int, lo: int)
    requires L::ordered() && 0 <= a && a + 1 <= lo && lo <= b && b <= s0.len() && s1.len() == s0.len()
    requires seq_sorted_range::<T, L>(s0, a + 1, b)
    requires forall q in a + 1..lo { L::lt_spec(&s0[q], &s0[a]) }
    requires lo < b ==> !L::lt_spec(&s0[lo], &s0[a])
    requires forall q in a..lo - 1 { s1[q] == s0[q + 1] }
    requires s1[lo - 1] == s0[a]
    requires forall q in lo..b { s1[q] == s0[q] }
    ensures seq_sorted_range::<T, L>(s1, a, b)
{
    let mut i = a;
    while i < b - 1
        invariant a <= i && i <= b - 1
        invariant forall q in a..i { !L::lt_spec(&s1[q + 1], &s1[q]) }
        decreases b - 1 - i
    {
        if i + 1 == lo - 1 {
            less.lt_irrefl(&s0[a]);
            if L::lt_spec(&s0[a], &s0[lo - 1]) {
                less.lt_trans(&s0[lo - 1], &s0[a], &s0[lo - 1]);
            }
        }
        i += 1;
    }
}

lemma symmerge_one_left_map<T>(s0: Seq<T>, s1: Seq<T>, a: int, b: int, lo: int)
    requires 0 <= a && a + 1 <= lo && lo <= b && b <= s0.len() && s1.len() == s0.len()
    requires s1.take(a) == s0.take(a) && s1.skip(lo) == s0.skip(lo)
    requires s1.subrange(a, lo) == s0.subrange(a, lo).skip(1).concat(s0.subrange(a, lo).take(1))
    ensures forall q in a..lo - 1 { s1[q] == s0[q + 1] }
    ensures s1[lo - 1] == s0[a]
    ensures forall q in lo..b { s1[q] == s0[q] }
{
    assert forall q in a..lo - 1 {
        s1[q] == s1.subrange(a, lo)[q - a] && s0.subrange(a, lo).skip(1)[q - a] == s0[q + 1]
    } by {};
    assert s1[lo - 1] == s1.subrange(a, lo)[lo - 1 - a] && s1[lo - 1] == s0[a] by {};
    assert forall q in lo..b { s1[q] == s1.skip(lo)[q - lo] && s0[q] == s0.skip(lo)[q - lo] } by {};
}

lemma symmerge_one_left_cf<T, L: SortLess<T>>(less: L, s0: Seq<T>, s1: Seq<T>, a: int, b: int, lo: int, ord_ok: bool)
    requires 0 <= a && a + 1 <= lo && lo <= b && b <= s0.len() && s1.len() == s0.len()
    requires cell_free::<T>() ==> s1.take(a) == s0.take(a) && s1.skip(lo) == s0.skip(lo) && seq_perm(s1, s0)
    requires cell_free::<T>() ==> s1.subrange(a, lo) == s0.subrange(a, lo).skip(1).concat(s0.subrange(a, lo).take(1))
    requires cell_free::<T>() && ord_ok ==> L::ordered() && seq_sorted_range::<T, L>(s0, a + 1, b)
    requires cell_free::<T>() && ord_ok ==> forall q in a + 1..lo { L::lt_spec(&s0[q], &s0[a]) } && (lo < b ==> !L::lt_spec(
        &s0[lo],
        &s0[a],
    ))
    ensures cell_free::<T>() ==> seq_eq_outside(s1, s0, a, b) && seq_perm(s1, s0)
    ensures cell_free::<T>() && ord_ok ==> seq_sorted_range::<T, L>(s1, a, b) && seq_stable_less::<T, L>(s1, s0)
{
    if cell_free::<T>() {
        seq_eq_outside_from_take_skip(s1, s0, a, lo);
        seq_eq_outside_widen(s1, s0, a, lo, a, b);
        if ord_ok {
            assert s0.subrange(a, lo).skip(1) == s0.subrange(a + 1, lo) && s0.subrange(a, lo).take(1) == s0.subrange(
                a,
                a + 1,
            ) by {};
            seq_stable_less_swap_disjoint::<T, L>(less, s0, s1, a, a + 1, lo);
            symmerge_one_left_map(s0, s1, a, b, lo);
            symmerge_one_left_sorted::<T, L>(less, s0, s1, a, b, lo);
        }
    }
}

lemma symmerge_one_right_sorted<T, L: SortLess<T>>(less: L, s0: Seq<T>, s1: Seq<T>, a: int, m: int, lo: int)
    requires L::ordered() && 0 <= a && a <= lo && lo <= m && m + 1 <= s0.len() && s1.len() == s0.len()
    requires seq_sorted_range::<T, L>(s0, a, m)
    requires lo > a ==> !L::lt_spec(&s0[m], &s0[lo - 1])
    requires forall q in lo..m { L::lt_spec(&s0[m], &s0[q]) }
    requires forall q in a..lo { s1[q] == s0[q] }
    requires s1[lo] == s0[m]
    requires forall q in lo + 1..m + 1 { s1[q] == s0[q - 1] }
    ensures seq_sorted_range::<T, L>(s1, a, m + 1)
{
    let mut i = a;
    while i < m
        invariant a <= i && i <= m
        invariant forall q in a..i { !L::lt_spec(&s1[q + 1], &s1[q]) }
        decreases m - i
    {
        if i + 1 < lo {
            assert s1[i] == s0[i] && s1[i + 1] == s0[i + 1] by {};
        } else if i + 1 == lo {
            assert s1[i] == s0[lo - 1] && s1[i + 1] == s0[m] by {};
        } else if i == lo {
            assert s1[i] == s0[m] && s1[i + 1] == s0[lo] by {};
            less.lt_irrefl(&s0[m]);
            if L::lt_spec(&s0[lo], &s0[m]) {
                less.lt_trans(&s0[m], &s0[lo], &s0[m]);
            }
        } else {
            assert s1[i] == s0[i - 1] && s1[i + 1] == s0[i] by {};
        }
        i += 1;
    }
}

lemma symmerge_one_right_map<T>(s0: Seq<T>, s1: Seq<T>, a: int, m: int, lo: int)
    requires 0 <= a && a <= lo && lo <= m && m + 1 <= s0.len() && s1.len() == s0.len()
    requires s1.take(lo) == s0.take(lo) && s1.skip(m + 1) == s0.skip(m + 1)
    requires s1.subrange(lo, m + 1) == s0.subrange(lo, m + 1).skip(m - lo).concat(s0.subrange(lo, m + 1).take(m - lo))
    ensures forall q in a..lo { s1[q] == s0[q] }
    ensures s1[lo] == s0[m]
    ensures forall q in lo + 1..m + 1 { s1[q] == s0[q - 1] }
{
    assert forall q in a..lo { s1[q] == s1.take(lo)[q] && s0[q] == s0.take(lo)[q] } by {};
    assert s1[lo] == s1.subrange(lo, m + 1)[0] && s1[lo] == s0[m] by {};

    assert forall q in lo + 1..m + 1 {
        s1[q] == s1.subrange(lo, m + 1)[q - lo] && s0.subrange(lo, m + 1).take(m - lo)[q - lo - 1] == s0[q - 1]
    } by {};
}

lemma symmerge_one_right_cf<T, L: SortLess<T>>(less: L, s0: Seq<T>, s1: Seq<T>, a: int, m: int, lo: int, ord_ok: bool)
    requires 0 <= a && a <= lo && lo <= m && m + 1 <= s0.len() && s1.len() == s0.len()
    requires cell_free::<T>() ==> s1.take(lo) == s0.take(lo) && s1.skip(m + 1) == s0.skip(m + 1) && seq_perm(s1, s0)
    requires cell_free::<T>() ==> s1.subrange(lo, m + 1) == s0.subrange(lo, m + 1).skip(m - lo).concat(
        s0.subrange(lo, m + 1).take(m - lo),
    )
    requires cell_free::<T>() && ord_ok ==> L::ordered() && seq_sorted_range::<T, L>(s0, a, m)
    requires cell_free::<T>() && ord_ok ==> (lo > a ==> !L::lt_spec(&s0[m], &s0[lo - 1])) && forall q in lo..m {
        L::lt_spec(&s0[m], &s0[q])
    }
    ensures cell_free::<T>() ==> seq_eq_outside(s1, s0, a, m + 1) && seq_perm(s1, s0)
    ensures cell_free::<T>() && ord_ok ==> seq_sorted_range::<T, L>(s1, a, m + 1) && seq_stable_less::<T, L>(s1, s0)
{
    if cell_free::<T>() {
        seq_eq_outside_from_take_skip(s1, s0, lo, m + 1);
        seq_eq_outside_widen(s1, s0, lo, m + 1, a, m + 1);
        if ord_ok {
            assert s0.subrange(lo, m + 1).skip(m - lo) == s0.subrange(m, m + 1) && s0.subrange(lo, m + 1).take(m - lo) == s0.subrange(
                lo,
                m,
            ) by {};
            seq_stable_less_swap_disjoint::<T, L>(less, s0, s1, lo, m, m + 1);
            symmerge_one_right_map(s0, s1, a, m, lo);
            symmerge_one_right_sorted::<T, L>(less, s0, s1, a, m, lo);
        }
    }
}

lemma symmerge_split_index_map<T>(s0: Seq<T>, s1: Seq<T>, a: int, start: int, m: int, mid: int, end: int, b: int)
    requires 0 <= a && a <= start && start <= m && m <= end && end <= b && b <= s0.len() && s1.len() == s0.len()
    requires a < mid && mid < b && start + end == mid + m && start <= mid && mid <= end
    requires start < m && m < end ==> s1.take(start) == s0.take(start) && s1.skip(end) == s0.skip(end) && s1.subrange(
        start,
        end,
    ) == s0.subrange(start, end).skip(m - start).concat(s0.subrange(start, end).take(m - start))
    requires !(start < m && m < end) ==> s1 == s0
    ensures forall i in a..start { s1[i] == s0[i] }
    ensures forall i in start..mid { s1[i] == s0[m + (i - start)] }
    ensures forall i in mid..end { s1[i] == s0[start + (i - mid)] }
    ensures forall i in end..b { s1[i] == s0[i] }
{
    if start < m && m < end {
        assert forall q in a..start { s1[q] == s1.take(start)[q] && s0[q] == s0.take(start)[q] } by {};

        assert forall q in start..mid {
            s1[q] == s1.subrange(start, end)[q - start] && s0.subrange(start, end).skip(m - start)[q - start] == s0[m + (q - start)]
        } by {};

        assert forall q in mid..end {
            s1[q] == s1.subrange(start, end)[q - start] && s0.subrange(start, end).take(m - start)[q - mid] == s0[start + (q - mid)]
        } by {};
        assert forall q in end..b { s1[q] == s1.skip(end)[q - end] && s0[q] == s0.skip(end)[q - end] } by {};
    }
}

lemma seq_sorted_range_shift<T, L: SortLess<T>>(s0: Seq<T>, s1: Seq<T>, src_lo: int, dst_lo: int, len: int)
    requires 0 <= src_lo && 0 <= dst_lo && 0 <= len && src_lo + len <= s0.len() && dst_lo + len <= s1.len()
    requires seq_sorted_range::<T, L>(s0, src_lo, src_lo + len)
    requires forall i in dst_lo..dst_lo + len { s1[i] == s0[src_lo + (i - dst_lo)] }
    ensures seq_sorted_range::<T, L>(s1, dst_lo, dst_lo + len)
{
    assert forall q in dst_lo..dst_lo + len - 1 {
        s1[q] == s0[src_lo + (q - dst_lo)] && s1[q + 1] == s0[src_lo + (q - dst_lo) + 1] && !L::lt_spec(
            &s0[src_lo + (q - dst_lo) + 1],
            &s0[src_lo + (q - dst_lo)],
        )
    } by {};
}

lemma symmerge_split_sub_sorted<T, L: SortLess<T>>(
    s0: Seq<T>,
    s1: Seq<T>,
    a: int,
    start: int,
    m: int,
    mid: int,
    end: int,
    b: int,
)
    requires 0 <= a && a <= start && start <= m && m <= end && end <= b && b <= s0.len() && s1.len() == s0.len()
    requires a < mid && mid < b && start + end == mid + m && start <= mid && mid <= end
    requires seq_sorted_range::<T, L>(s0, a, m) && seq_sorted_range::<T, L>(s0, m, b)
    requires forall i in a..start { s1[i] == s0[i] }
    requires forall i in start..mid { s1[i] == s0[m + (i - start)] }
    requires forall i in mid..end { s1[i] == s0[start + (i - mid)] }
    requires forall i in end..b { s1[i] == s0[i] }
    ensures seq_sorted_range::<T, L>(s1, a, start) && seq_sorted_range::<T, L>(s1, start, mid) && seq_sorted_range::<
        T,
        L
    >(s1, mid, end) && seq_sorted_range::<T, L>(s1, end, b)
{
    seq_sorted_range_sub::<T, L>(s0, a, m, a, start);
    seq_sorted_range_sub::<T, L>(s0, m, b, m, end);
    seq_sorted_range_sub::<T, L>(s0, a, m, start, m);
    seq_sorted_range_sub::<T, L>(s0, m, b, end, b);
    seq_sorted_range_shift::<T, L>(s0, s1, a, a, start - a);
    seq_sorted_range_shift::<T, L>(s0, s1, m, start, mid - start);
    seq_sorted_range_shift::<T, L>(s0, s1, start, mid, end - mid);
    seq_sorted_range_shift::<T, L>(s0, s1, end, end, b - end);
}

lemma symmerge_split_lt_cross<T, L: SortLess<T>>(less: L, s0: Seq<T>, a: int, start: int, m: int, end: int, b: int)
    requires L::ordered() && 0 <= a && a <= start && start < m && m < end && end <= b && b <= s0.len()
    requires seq_sorted_range::<T, L>(s0, a, m) && seq_sorted_range::<T, L>(s0, m, b)
    requires L::lt_spec(&s0[end - 1], &s0[start])
    ensures forall x in start..m { forall y in m..end { L::lt_spec(&s0[y], &s0[x]) } }
{
    let mut x = start;
    while x < m
        invariant start <= x && x <= m
        invariant forall p in start..x { forall y in m..end { L::lt_spec(&s0[y], &s0[p]) } }
        decreases m - x
    {
        seq_sorted_range_pair::<T, L>(less, s0, a, m, start, x);
        let mut y = m;
        while y < end
            invariant m <= y && y <= end
            invariant forall q in m..y { L::lt_spec(&s0[q], &s0[x]) }
            decreases end - y
        {
            seq_sorted_range_pair::<T, L>(less, s0, m, b, y, end - 1);
            if !L::lt_spec(&s0[y], &s0[start]) {
                less.lt_neg_trans(&s0[end - 1], &s0[y], &s0[start]);
            }
            if !L::lt_spec(&s0[y], &s0[x]) {
                less.lt_neg_trans(&s0[y], &s0[x], &s0[start]);
            }
            y += 1;
        }
        x += 1;
    }
}

lemma symmerge_split_pair<T, L: SortLess<T>>(
    less: L,
    s0: Seq<T>,
    s1: Seq<T>,
    a: int,
    start: int,
    m: int,
    mid: int,
    end: int,
    b: int,
    x: int,
    y: int,
)
    requires L::ordered() && 0 <= a && a <= start && start <= m && m <= end && end <= b && b <= s0.len() && s1.len() == s0.len()
    requires a < mid && mid < b && start + end == mid + m && start <= mid && mid <= end
    requires a <= x && x < mid && mid <= y && y < b
    requires seq_sorted_range::<T, L>(s0, a, m) && seq_sorted_range::<T, L>(s0, m, b)
    requires a < start && end < b ==> !L::lt_spec(&s0[end], &s0[start - 1])
    requires start < m && m < end ==> forall p in start..m { forall q in m..end { L::lt_spec(&s0[q], &s0[p]) } }
    requires forall i in a..start { s1[i] == s0[i] }
    requires forall i in start..mid { s1[i] == s0[m + (i - start)] }
    requires forall i in mid..end { s1[i] == s0[start + (i - mid)] }
    requires forall i in end..b { s1[i] == s0[i] }
    ensures !L::lt_spec(&s1[y], &s1[x])
{
    if x < start && y < end {
        seq_sorted_range_pair::<T, L>(less, s0, a, m, x, start + (y - mid));
    } else if x < start && y >= end {
        seq_sorted_range_pair::<T, L>(less, s0, a, m, x, start - 1);
        seq_sorted_range_pair::<T, L>(less, s0, m, b, end, y);
        less.lt_neg_trans(&s0[y], &s0[end], &s0[start - 1]);
        less.lt_neg_trans(&s0[y], &s0[start - 1], &s0[x]);
    } else if x >= start && y < end {
        let lx = m + (x - start);
        let ly = start + (y - mid);
        assert s1[x] == s0[lx] && s1[y] == s0[ly] && L::lt_spec(&s0[lx], &s0[ly]) by {};
        less.lt_irrefl(&s0[lx]);
        if L::lt_spec(&s0[ly], &s0[lx]) {
            less.lt_trans(&s0[lx], &s0[ly], &s0[lx]);
        }
    } else {
        seq_sorted_range_pair::<T, L>(less, s0, m, b, m + (x - start), y);
    }
}

lemma symmerge_split_range_le<T, L: SortLess<T>>(
    less: L,
    s0: Seq<T>,
    s1: Seq<T>,
    a: int,
    start: int,
    m: int,
    mid: int,
    end: int,
    b: int,
)
    requires L::ordered() && 0 <= a && a <= start && start <= m && m <= end && end <= b && b <= s0.len() && s1.len() == s0.len()
    requires a < mid && mid < b && start + end == mid + m && start <= mid && mid <= end
    requires seq_sorted_range::<T, L>(s0, a, m) && seq_sorted_range::<T, L>(s0, m, b)
    requires a < start && end < b ==> !L::lt_spec(&s0[end], &s0[start - 1])
    requires start < m && m < end ==> forall x in start..m { forall y in m..end { L::lt_spec(&s0[y], &s0[x]) } }
    requires forall i in a..start { s1[i] == s0[i] }
    requires forall i in start..mid { s1[i] == s0[m + (i - start)] }
    requires forall i in mid..end { s1[i] == s0[start + (i - mid)] }
    requires forall i in end..b { s1[i] == s0[i] }
    ensures range_le::<T, L>(s1, a, mid, mid, b)
{
    let mut x = a;
    while x < mid
        invariant a <= x && x <= mid
        invariant forall p in a..x { forall q in mid..b { !L::lt_spec(&s1[q], &s1[p]) } }
        decreases mid - x
    {
        let mut y = mid;
        while y < b
            invariant mid <= y && y <= b
            invariant forall q in mid..y { !L::lt_spec(&s1[q], &s1[x]) }
            decreases b - y
        {
            symmerge_split_pair::<T, L>(less, s0, s1, a, start, m, mid, end, b, x, y);
            y += 1;
        }
        x += 1;
    }
}

lemma symmerge_split_cf<T, L: SortLess<T>>(
    less: L,
    s0: Seq<T>,
    s1: Seq<T>,
    a: int,
    start: int,
    m: int,
    mid: int,
    end: int,
    b: int,
    ord_ok: bool,
)
    requires 0 <= a && a <= start && start <= m && m <= end && end <= b && b <= s0.len() && s1.len() == s0.len()
    requires a < mid && mid < b && start + end == mid + m && start <= mid && mid <= end
    requires cell_free::<T>() ==> seq_perm(s1, s0)
    requires cell_free::<T>() && start < m && m < end ==> s1.take(start) == s0.take(start) && s1.skip(end) == s0.skip(
        end,
    ) && s1.subrange(start, end) == s0.subrange(start, end).skip(m - start).concat(
        s0.subrange(start, end).take(m - start),
    )
    requires cell_free::<T>() && !(start < m && m < end) ==> s1 == s0
    requires cell_free::<T>() && ord_ok ==> L::ordered() && seq_sorted_range::<T, L>(s0, a, m) && seq_sorted_range::<
        T,
        L
    >(s0, m, b)
    requires cell_free::<T>() && ord_ok ==> (a < start && end < b ==> !L::lt_spec(&s0[end], &s0[start - 1])) && (start < m && m < end ==> L::lt_spec(
        &s0[end - 1],
        &s0[start],
    ))
    ensures cell_free::<T>() ==> seq_eq_outside(s1, s0, a, b) && seq_perm(s1, s0)
    ensures cell_free::<T>() && ord_ok ==> seq_stable_less::<T, L>(s1, s0) && seq_sorted_range::<T, L>(s1, a, start) && seq_sorted_range::<
        T,
        L
    >(s1, start, mid) && seq_sorted_range::<T, L>(s1, mid, end) && seq_sorted_range::<T, L>(s1, end, b) && range_le::<
        T,
        L
    >(s1, a, mid, mid, b)
{
    if cell_free::<T>() {
        if start < m && m < end {
            seq_eq_outside_from_take_skip(s1, s0, start, end);
            seq_eq_outside_widen(s1, s0, start, end, a, b);
        } else {
            seq_eq_outside_refl(s0, a, b);
        }
        if ord_ok {
            if start < m && m < end {
                assert s0.subrange(start, end).skip(m - start) == s0.subrange(m, end) && s0.subrange(start, end).take(
                    m - start,
                ) == s0.subrange(start, m) by {};
                symmerge_split_lt_cross::<T, L>(less, s0, a, start, m, end, b);
                seq_stable_less_swap_disjoint::<T, L>(less, s0, s1, start, m, end);
            } else {
                seq_stable_less_refl::<T, L>(s0);
            }
            symmerge_split_index_map(s0, s1, a, start, m, mid, end, b);
            symmerge_split_sub_sorted::<T, L>(s0, s1, a, start, m, mid, end, b);
            symmerge_split_range_le::<T, L>(less, s0, s1, a, start, m, mid, end, b);
        }
    }
}

lemma symmerge_join_cf<T, L: SortLess<T>>(
    s0: Seq<T>,
    s1: Seq<T>,
    s2: Seq<T>,
    s3: Seq<T>,
    a: int,
    mid: int,
    b: int,
    ord_ok: bool,
)
    requires 0 <= a && a < mid && mid < b && b <= s0.len() && s1.len() == s0.len() && s2.len() == s0.len() && s3.len() == s0.len()
    requires cell_free::<T>() ==> seq_eq_outside(s1, s0, a, b) && seq_perm(s1, s0)
    requires cell_free::<T>() ==> seq_eq_outside(s2, s1, a, mid) && seq_perm(s2, s1)
    requires cell_free::<T>() ==> seq_eq_outside(s3, s2, mid, b) && seq_perm(s3, s2)
    requires cell_free::<T>() && ord_ok ==> L::ordered() && seq_stable_less::<T, L>(s1, s0) && seq_stable_less::<T, L>(
        s2,
        s1,
    ) && seq_stable_less::<T, L>(s3, s2)
    requires cell_free::<T>() && ord_ok ==> range_le::<T, L>(s1, a, mid, mid, b) && seq_sorted_range::<T, L>(s2, a, mid) && seq_sorted_range::<
        T,
        L
    >(s3, mid, b)
    ensures cell_free::<T>() ==> seq_eq_outside(s3, s0, a, b) && seq_perm(s3, s0)
    ensures cell_free::<T>() && ord_ok ==> seq_sorted_range::<T, L>(s3, a, b) && seq_stable_less::<T, L>(s3, s0)
{
    if cell_free::<T>() {
        seq_perm_trans(s2, s1, s0);
        seq_perm_trans(s3, s2, s0);
        seq_eq_outside_widen(s2, s1, a, mid, a, b);
        seq_eq_outside_widen(s3, s2, mid, b, a, b);
        seq_eq_outside_trans(s2, s1, s0, a, b);
        seq_eq_outside_trans(s3, s2, s0, a, b);
        if ord_ok {
            seq_stable_less_trans::<T, L>(s2, s1, s0);
            seq_stable_less_trans::<T, L>(s3, s2, s0);
            seq_sorted_range_disjoint::<T, L>(s3, s2, mid, b, a, mid);
            range_le_perm_left::<T, L>(s2, s1, a, mid, a, mid, mid, b);
            range_le_perm_right::<T, L>(s3, s2, mid, b, a, mid, mid, b);
            seq_sorted_range_join_le::<T, L>(s3, a, mid, b);
        }
    }
}

// Zero-allocation divide-and-conquer stable merge (SymMerge) of `v[a..m]` and `v[m..b]`.
// Splits at the median via binary search, rotates the middle block, and recurses; switches to
// buffered merge whenever the smaller run fits inside `buf`.
fn stable_symmerge<T, L: SortLess<T>>(v: []mut T, a: usize, m: usize, b: usize, less: L, buf: []mut T)
    requires a < m && m < b && b <= v.len() && b <= isize::MAX as usize && (buf.len() == 0 || sizeof(T) > 0)
    ensures v.view().len() == old(v.view()).len() && buf.view().len() == old(buf.view()).len()
    ensures cell_free::<T>() ==> seq_eq_outside(v.view(), old(v.view()), a as int, b as int) && seq_perm(
        v.view(),
        old(v.view()),
    )
    ensures cell_free::<T>() && L::ordered() && seq_sorted_range::<T, L>(old(v.view()), a as int, m as int) && seq_sorted_range::<
        T,
        L
    >(old(v.view()), m as int, b as int) ==> seq_sorted_range::<T, L>(v.view(), a as int, b as int) && seq_stable_less::<
        T,
        L
    >(v.view(), old(v.view()))
    decreases b as int - a as int
    panics if true
{
    ghost let s0 = v.view();
    ghost let ord_ok = L::ordered() && seq_sorted_range::<T, L>(s0, a as int, m as int) && seq_sorted_range::<T, L>(
        s0,
        m as int,
        b as int,
    );
    if sizeof(T) > 0 && (m - a).min(b - m) <= buf.len() {
        stable_merge_slice(v, a, m, b, buf, less);
        return;
    }
    if m - a == 1 {
        let mut lo = m;
        let mut hi = b;
        while lo < hi
            invariant m <= lo && lo <= hi && hi <= b && v.view().len() == s0.len()
            invariant cell_free::<T>() ==> v.view() == s0
            invariant cell_free::<T>() && ord_ok ==> forall q in m as int..lo as int {
                L::lt_spec(&s0[q], &s0[a as int])
            } && forall q in hi as int..b as int { !L::lt_spec(&s0[q], &s0[a as int]) }
            decreases hi as int - lo as int
        {
            let h = lo + (hi - lo) / 2;
            if less.lt(&unsafe v.ptr[h], &unsafe v.ptr[a]) {
                assert cell_free::<T>() && ord_ok ==> forall q in m as int..h as int + 1 {
                    L::lt_spec(&s0[q], &s0[a as int])
                } by {
                    if cell_free::<T>() && ord_ok {
                        symmerge_bsearch_lt_prefix::<T, L>(less, s0, m as int, b as int, a as int, h as int);
                    }
                };
                lo = h + 1;
            } else {
                assert cell_free::<T>() && ord_ok ==> forall q in h as int..b as int {
                    !L::lt_spec(&s0[q], &s0[a as int])
                } by {
                    if cell_free::<T>() && ord_ok {
                        symmerge_bsearch_ge_suffix::<T, L>(less, s0, m as int, b as int, a as int, h as int);
                    }
                };
                hi = h;
            }
        }
        stable_rotate_slice(v, a, lo, 1, buf);
        symmerge_one_left_cf::<T, L>(less, s0, v.view(), a as int, b as int, lo as int, ord_ok);
        return;
    }
    if b - m == 1 {
        let mut lo = a;
        let mut hi = m;
        while lo < hi
            invariant a <= lo && lo <= hi && hi <= m && v.view().len() == s0.len()
            invariant cell_free::<T>() ==> v.view() == s0
            invariant cell_free::<T>() && ord_ok ==> forall q in a as int..lo as int {
                !L::lt_spec(&s0[m as int], &s0[q])
            } && forall q in hi as int..m as int { L::lt_spec(&s0[m as int], &s0[q]) }
            decreases hi as int - lo as int
        {
            let h = lo + (hi - lo) / 2;
            if !less.lt(&unsafe v.ptr[m], &unsafe v.ptr[h]) {
                assert cell_free::<T>() && ord_ok ==> forall q in a as int..h as int + 1 {
                    !L::lt_spec(&s0[m as int], &s0[q])
                } by {
                    if cell_free::<T>() && ord_ok {
                        symmerge_bsearch_le_prefix::<T, L>(less, s0, a as int, m as int, m as int, h as int);
                    }
                };
                lo = h + 1;
            } else {
                assert cell_free::<T>() && ord_ok ==> forall q in h as int..m as int {
                    L::lt_spec(&s0[m as int], &s0[q])
                } by {
                    if cell_free::<T>() && ord_ok {
                        symmerge_bsearch_gt_suffix::<T, L>(less, s0, a as int, m as int, m as int, h as int);
                    }
                };
                hi = h;
            }
        }
        stable_rotate_slice(v, lo, m + 1, m - lo, buf);
        symmerge_one_right_cf::<T, L>(less, s0, v.view(), a as int, m as int, lo as int, ord_ok);
        return;
    }
    let mid = a + (b - a) / 2;
    let n = mid + m;
    let start0: usize = if m > mid {
        n - b
    } else {
        a
    };
    let r0: usize = if m > mid {
        mid
    } else {
        m
    };
    let mut start = start0;
    let mut r = r0;
    let p = n - 1;
    while start < r
        invariant start0 <= start && start <= r && r <= r0 && v.view().len() == s0.len()
        invariant cell_free::<T>() ==> v.view() == s0
        invariant cell_free::<T>() && ord_ok ==> (start > start0 ==> !L::lt_spec(
            &s0[p as int - (start as int - 1)],
            &s0[start as int - 1],
        )) && (r < r0 ==> L::lt_spec(&s0[p as int - r as int], &s0[r as int]))
        decreases r as int - start as int
    {
        let c = start + (r - start) / 2;
        if !less.lt(&unsafe v.ptr[p - c], &unsafe v.ptr[c]) {
            start = c + 1;
        } else {
            r = c;
        }
    }
    let end = n - start;
    if start < m && m < end {
        stable_rotate_slice(v, start, end, m - start, buf);
    } else {
        seq_perm_refl(s0);
    }
    ghost let s1 = v.view();
    symmerge_split_cf::<T, L>(less, s0, s1, a as int, start as int, m as int, mid as int, end as int, b as int, ord_ok);
    if a < start && start < mid {
        stable_symmerge(v, a, start, mid, less, buf);
    } else {
        seq_eq_outside_refl(s1, a as int, mid as int);
        seq_perm_refl(s1);
        seq_stable_less_refl::<T, L>(s1);
    }
    ghost let s2 = v.view();

    assert cell_free::<T>() && ord_ok ==> seq_sorted_range::<T, L>(s2, mid as int, end as int) && seq_sorted_range::<
        T,
        L
    >(s2, end as int, b as int) by {
        if cell_free::<T>() && ord_ok {
            seq_sorted_range_disjoint::<T, L>(s2, s1, a as int, mid as int, mid as int, end as int);
            seq_sorted_range_disjoint::<T, L>(s2, s1, a as int, mid as int, end as int, b as int);
        }
    };
    if mid < end && end < b {
        stable_symmerge(v, mid, end, b, less, buf);
    } else {
        seq_eq_outside_refl(s2, mid as int, b as int);
        seq_perm_refl(s2);
        seq_stable_less_refl::<T, L>(s2);
    }
    symmerge_join_cf::<T, L>(s0, s1, s2, v.view(), a as int, mid as int, b as int, ord_ok);
}

const fn powersort_power(n: usize, s1: usize, e1: usize, e2: usize) u32
    requires n > 0 && n <= isize::MAX as usize && s1 < e1 && e1 < e2 && e2 <= n
    ensures |r| r >= 1 && r <= 64
{
    let n64 = n as u64;
    let mut a = s1 as u64 + e1 as u64;
    let mut b = e1 as u64 + e2 as u64;
    let mut p: u32 = 0;
    while p < 64
        invariant p <= 64 && a < b && b < 2 * n64
    {
        p += 1;
        if a >= n64 {
            a -= n64;
            b -= n64;
        } else if b >= n64 {
            break;
        }
        a = a << 1;
        b = b << 1;
    }
    return p;
}

// Identify the next natural run starting at `v[start..hi]`: reverses a strictly descending run
// in place (preserving stability by requiring strict `<`), then extends short runs via insertion sort.
fn stable_next_run<T, L: SortLess<T>>(v: []mut T, lo: usize, hi: usize, start: usize, less: L) usize
    requires lo <= start && start < hi && hi <= v.len()
    ensures |r| start < r && r <= hi && v.view().len() == old(v.view()).len()
    ensures |r| cell_free::<T>() ==> seq_eq_outside(v.view(), old(v.view()), start as int, r as int) && seq_perm(
        v.view(),
        old(v.view()),
    )
    ensures |r| cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), start as int, r as int) && seq_stable_less::<
        T,
        L
    >(v.view(), old(v.view()))
    panics if true
{
    ghost let s0 = v.view();
    let mut end = start + 1;
    if end >= hi {
        seq_eq_outside_refl(s0, start as int, hi as int);
        seq_perm_refl(s0);
        seq_sorted_range_small::<T, L>(s0, start as int, hi as int);
        seq_stable_less_refl::<T, L>(s0);
        return hi;
    }
    if less.lt(&unsafe v.ptr[end], &unsafe v.ptr[start]) {
        end += 1;
        while end < hi && less.lt(&unsafe v.ptr[end], &unsafe v.ptr[end - 1])
            invariant start + 2 <= end && end <= hi && v.view().len() == s0.len()
            invariant cell_free::<T>() ==> v.view() == s0
            invariant cell_free::<T>() && L::ordered() ==> forall k in start as int..end as int - 1 {
                L::lt_spec(&s0[k + 1], &s0[k])
            }
            decreases hi as int - end as int
        {
            end += 1;
        }
        seq_reverse_slice(v, start, end);
        assert cell_free::<T>() ==> seq_eq_outside(v.view(), s0, start as int, end as int) by {
            if cell_free::<T>() {
                seq_eq_outside_from_take_skip(v.view(), s0, start as int, end as int);
            }
        };

        assert cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), start as int, end as int) && seq_stable_less::<
            T,
            L
        >(v.view(), s0) by {
            if cell_free::<T>() && L::ordered() {
                seq_stable_less_strict_desc_rev::<T, L>(less, s0, v.view(), start as int, end as int);
            }
        };
    } else {
        end += 1;
        while end < hi && !less.lt(&unsafe v.ptr[end], &unsafe v.ptr[end - 1])
            invariant start + 2 <= end && end <= hi && v.view().len() == s0.len()
            invariant cell_free::<T>() ==> v.view() == s0
            invariant cell_free::<T>() && L::ordered() ==> forall k in start as int..end as int - 1 {
                !L::lt_spec(&s0[k + 1], &s0[k])
            }
            decreases hi as int - end as int
        {
            end += 1;
        }
        seq_eq_outside_refl(s0, start as int, end as int);
        seq_perm_refl(s0);
        seq_stable_less_refl::<T, L>(s0);
        assert cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(s0, start as int, end as int) by {
            if cell_free::<T>() && L::ordered() {
                seq_sorted_range_from_less::<T, L>(s0, start as int, end as int);
            }
        };
    }
    let min_end = if hi - start <= STABLE_BLOCK {
        hi
    } else {
        start + STABLE_BLOCK
    };
    if end < min_end {
        assert cell_free::<T>() ==> seq_eq_outside(v.view(), s0, start as int, min_end as int) by {
            if cell_free::<T>() {
                seq_eq_outside_widen(v.view(), s0, start as int, end as int, start as int, min_end as int);
            }
        };
        let mut i = end;
        while i < min_end
            invariant start < i && i <= min_end && min_end <= hi && v.view().len() == s0.len()
            invariant cell_free::<T>() ==> seq_eq_outside(v.view(), s0, start as int, min_end as int) && seq_perm(
                v.view(),
                s0,
            )
            invariant cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), start as int, i as int) && seq_stable_less::<
                T,
                L
            >(v.view(), s0)
            decreases min_end as int - i as int
        {
            ghost let sb = v.view();
            sort_insert_tail(v, start, i, less);

            assert cell_free::<T>() ==> seq_eq_outside(v.view(), s0, start as int, min_end as int) && seq_perm(
                v.view(),
                s0,
            ) by {
                if cell_free::<T>() {
                    seq_perm_trans(v.view(), sb, s0);
                    seq_eq_outside_widen(v.view(), sb, start as int, i as int + 1, start as int, min_end as int);
                    seq_eq_outside_trans(v.view(), sb, s0, start as int, min_end as int);
                }
            };
            seq_stable_less_trans_cf::<T, L>(v.view(), sb, s0);
            i += 1;
        }
        end = min_end;
    }
    return end;
}

fn stable_merge_runs<T, L: SortLess<T>>(v: []mut T, a: usize, m: usize, b: usize, less: L, buf: []mut T)
    requires a < m && m < b && b <= v.len() && b <= isize::MAX as usize && (buf.len() == 0 || sizeof(T) > 0)
    ensures v.view().len() == old(v.view()).len() && buf.view().len() == old(buf.view()).len()
    ensures cell_free::<T>() ==> seq_eq_outside(v.view(), old(v.view()), a as int, b as int) && seq_perm(
        v.view(),
        old(v.view()),
    )
    ensures cell_free::<T>() && L::ordered() && seq_sorted_range::<T, L>(old(v.view()), a as int, m as int) && seq_sorted_range::<
        T,
        L
    >(old(v.view()), m as int, b as int) ==> seq_sorted_range::<T, L>(v.view(), a as int, b as int) && seq_stable_less::<
        T,
        L
    >(v.view(), old(v.view()))
    panics if true
{
    ghost let s0 = v.view();
    if !less.lt(&unsafe v.ptr[m], &unsafe v.ptr[m - 1]) {
        seq_eq_outside_refl(s0, a as int, b as int);
        seq_perm_refl(s0);
        seq_stable_less_refl::<T, L>(s0);

        assert cell_free::<T>() && L::ordered() && seq_sorted_range::<T, L>(s0, a as int, m as int) && seq_sorted_range::<
            T,
            L
        >(s0, m as int, b as int) ==> seq_sorted_range::<T, L>(s0, a as int, b as int) by {
            if cell_free::<T>() && L::ordered() && seq_sorted_range::<T, L>(s0, a as int, m as int) && seq_sorted_range::<
                T,
                L
            >(s0, m as int, b as int) {
                seq_sorted_range_concat::<T, L>(s0, a as int, m as int, b as int);
            }
        };
        return;
    }
    let la = m - a;
    let lb = b - m;
    let room = buf.len();
    if sizeof(T) > 0 && la + lb <= room {
        stable_merge_bidir(v, a, m, b, buf, less);
        ghost let b_merged = buf.view();
        slice_copy(v, a, buf, 0, la + lb);
        merge_copy_back_cf::<T, L>(less, s0, b_merged, v.view(), a as int, m as int, b as int);
    } else if sizeof(T) > 0 && la.min(lb) <= room {
        stable_merge_slice(v, a, m, b, buf, less);
    } else {
        stable_symmerge(v, a, m, b, less, buf);
    }
}

lemma powersort_step_cf<T, L: SortLess<T>>(s0: Seq<T>, sb: Seq<T>, s1: Seq<T>, lo: int, hi: int, mlo: int, mhi: int)
    requires 0 <= lo && lo <= mlo && mlo <= mhi && mhi <= hi && hi <= s0.len() && sb.len() == s0.len() && s1.len() == s0.len()
    requires cell_free::<T>() ==> seq_eq_outside(sb, s0, lo, hi) && seq_perm(sb, s0)
    requires cell_free::<T>() ==> seq_eq_outside(s1, sb, mlo, mhi) && seq_perm(s1, sb)
    requires cell_free::<T>() && L::ordered() ==> seq_stable_less::<T, L>(sb, s0) && seq_stable_less::<T, L>(s1, sb)
    ensures cell_free::<T>() ==> seq_eq_outside(s1, s0, lo, hi) && seq_perm(s1, s0)
    ensures cell_free::<T>() && L::ordered() ==> seq_stable_less::<T, L>(s1, s0)
{
    if cell_free::<T>() {
        seq_perm_trans(s1, sb, s0);
        seq_eq_outside_widen(s1, sb, mlo, mhi, lo, hi);
        seq_eq_outside_trans(s1, sb, s0, lo, hi);
        if L::ordered() {
            seq_stable_less_trans::<T, L>(s1, sb, s0);
        }
    }
}

@opaque
spec fn powersort_stack_inv(starts: [usize; 65], powers: [u32; 65], top: int, lo: int, cur_s: int) bool
    requires 0 <= top && top <= 64
{
    return (top == 0 ==> cur_s == lo) && (top > 0 ==> starts[0] as int == lo && starts[top - 1] as int < cur_s && powers[top - 1] as int >= top && powers[top - 1] <= 64) && forall k in 0..top {
        lo <= starts[k] as int && starts[k] as int < cur_s && powers[k] as int >= k + 1 && powers[k] <= 64
    } && forall k in 0..top - 1 { starts[k] < starts[k + 1] && powers[k] < powers[k + 1] };
}

@opaque
spec fn powersort_stack_ok<T, L: SortLess<T>>(s: Seq<T>, starts: [usize; 65], top: int, cur_s: int) bool
    requires 0 <= top && top <= 64
{
    return forall k in 0..top {
        seq_sorted_range::<T, L>(
            s,
            starts[k] as int,
            if k + 1 < top {
                starts[k + 1] as int
            } else {
                cur_s
            },
        )
    };
}

lemma powersort_inv_empty(starts: [usize; 65], powers: [u32; 65], lo: int)
    ensures powersort_stack_inv(starts, powers, 0, lo, lo)
{}

lemma powersort_inv_top(starts: [usize; 65], powers: [u32; 65], top: int, lo: int, cur_s: int)
    requires 0 <= top && top <= 64 && powersort_stack_inv(starts, powers, top, lo, cur_s)
    ensures top == 0 ==> cur_s == lo
    ensures top > 0 ==> lo <= starts[top - 1] as int && starts[top - 1] as int < cur_s && powers[top - 1] as int >= top && powers[top - 1] <= 64
{}

lemma powersort_inv_pop(starts: [usize; 65], powers: [u32; 65], top: int, lo: int, cur_s: int)
    requires 0 < top && top <= 64 && powersort_stack_inv(starts, powers, top, lo, cur_s)
    ensures lo <= starts[top - 1] as int && starts[top - 1] as int < cur_s
    ensures powersort_stack_inv(starts, powers, top - 1, lo, starts[top - 1] as int)
{
    let t = top - 1;
    let mut k = t;
    while k > 0
        invariant 0 <= k && k <= t && forall q in k..t { starts[q] < starts[t] }
        decreases k
    {
        k -= 1;
    }
}

lemma powersort_inv_push(
    starts0: [usize; 65],
    powers0: [u32; 65],
    starts1: [usize; 65],
    powers1: [u32; 65],
    top: int,
    lo: int,
    cur_s: int,
    next_s: int,
    p: u32,
)
    requires 0 <= top && top <= 64 && lo <= cur_s && cur_s < next_s && p >= 1 && p <= 64
    requires powersort_stack_inv(starts0, powers0, top, lo, cur_s)
    requires top > 0 ==> powers0[top - 1] < p
    requires top < 64 ==> forall k in 0..top { starts1[k] == starts0[k] && powers1[k] == powers0[k] } && starts1[top] as int == cur_s && powers1[top] == p
    ensures top < 64
    ensures powersort_stack_inv(starts1, powers1, top + 1, lo, next_s)
{
    if top > 0 {
        assert top <= powers0[top - 1] as int && powers0[top - 1] < p && p <= 64 by {};
        assert starts1[0] == starts0[0] && starts1[top - 1] == starts0[top - 1] && powers1[top - 1] == powers0[top - 1] by {};
    } else {
        assert starts1[0] as int == cur_s && cur_s == lo by {};
    }

    assert forall q in 0..top + 1 {
        lo <= starts1[q] as int && starts1[q] as int < next_s && powers1[q] as int >= q + 1 && powers1[q] <= 64
    } by {};
    assert forall q in 0..top { starts1[q] < starts1[q + 1] && powers1[q] < powers1[q + 1] } by {};
}

lemma powersort_stack_empty<T, L: SortLess<T>>(s: Seq<T>, starts: [usize; 65], cur_s: int)
    ensures powersort_stack_ok::<T, L>(s, starts, 0, cur_s)
{}

lemma powersort_stack_push_cf<T, L: SortLess<T>>(
    s: Seq<T>,
    starts0: [usize; 65],
    starts1: [usize; 65],
    top: int,
    cur_s: int,
    cur_e: int,
)
    requires 0 <= top && top < 64
    requires forall k in 0..top { starts1[k] == starts0[k] }
    requires starts1[top] as int == cur_s
    requires cell_free::<T>() && L::ordered() ==> powersort_stack_ok::<T, L>(s, starts0, top, cur_s) && seq_sorted_range::<
        T,
        L
    >(s, cur_s, cur_e)
    ensures cell_free::<T>() && L::ordered() ==> powersort_stack_ok::<T, L>(s, starts1, top + 1, cur_e)
{
    if cell_free::<T>() && L::ordered() {
        assert forall q in 0..top {
            seq_sorted_range::<T, L>(
                s,
                starts1[q] as int,
                if q + 1 < top + 1 {
                    starts1[q + 1] as int
                } else {
                    cur_e
                },
            )
        } by {};
    }
}

lemma powersort_stack_pop_cf<T, L: SortLess<T>>(s: Seq<T>, starts: [usize; 65], top: int, cur_s: int)
    requires 0 <= top && top < 64
    requires cell_free::<T>() && L::ordered() ==> powersort_stack_ok::<T, L>(s, starts, top + 1, cur_s)
    ensures cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(s, starts[top] as int, cur_s) && powersort_stack_ok::<
        T,
        L
    >(s, starts, top, starts[top] as int)
{}

lemma powersort_inv_bounds(starts: [usize; 65], powers: [u32; 65], top: int, lo: int, cur_s: int)
    requires 0 <= top && top <= 64 && powersort_stack_inv(starts, powers, top, lo, cur_s)
    ensures forall k in 0..top { starts[k] as int < cur_s }
{}

lemma powersort_keep_stack_cf<T, L: SortLess<T>>(
    sb: Seq<T>,
    s1: Seq<T>,
    starts: [usize; 65],
    powers: [u32; 65],
    top: int,
    lo: int,
    cur_s: int,
    mlo: int,
    mhi: int,
)
    requires 0 <= top && top <= 64 && 0 <= mlo && mlo <= mhi && mhi <= sb.len() && s1.len() == sb.len() && cur_s <= mlo
    requires powersort_stack_inv(starts, powers, top, lo, cur_s)
    requires cell_free::<T>() ==> seq_eq_outside(s1, sb, mlo, mhi)
    requires cell_free::<T>() && L::ordered() ==> powersort_stack_ok::<T, L>(sb, starts, top, cur_s)
    ensures cell_free::<T>() && L::ordered() ==> powersort_stack_ok::<T, L>(s1, starts, top, cur_s)
{
    if cell_free::<T>() && L::ordered() {
        powersort_inv_bounds(starts, powers, top, lo, cur_s);
        let mut k: int = 0;
        while k < top
            invariant 0 <= k && k <= top
            invariant forall q in 0..k {
                seq_sorted_range::<T, L>(
                    s1,
                    starts[q] as int,
                    if q + 1 < top {
                        starts[q + 1] as int
                    } else {
                        cur_s
                    },
                )
            }
            decreases top - k
        {
            let e = if k + 1 < top {
                starts[k + 1] as int
            } else {
                cur_s
            };
            seq_sorted_range_disjoint::<T, L>(s1, sb, mlo, mhi, starts[k] as int, e);
            k += 1;
        }
    }
}

@always_inline
fn stable_powersort_flush<T, L: SortLess<T>>(
    v: []mut T,
    lo: usize,
    hi: usize,
    starts: [usize; 65],
    powers: [u32; 65],
    top0: usize,
    cur_s0: usize,
    less: L,
    buf: []mut T,
)
    requires lo <= cur_s0 && cur_s0 < hi && hi <= v.len() && hi <= isize::MAX as usize && top0 <= 64 && (buf.len() == 0 || sizeof(T) > 0)
    requires powersort_stack_inv(starts, powers, top0 as int, lo as int, cur_s0 as int)
    requires cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), cur_s0 as int, hi as int) && powersort_stack_ok::<
        T,
        L
    >(v.view(), starts, top0 as int, cur_s0 as int)
    ensures v.view().len() == old(v.view()).len() && buf.view().len() == old(buf.view()).len()
    ensures cell_free::<T>() ==> seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int) && seq_perm(
        v.view(),
        old(v.view()),
    )
    ensures cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), lo as int, hi as int) && seq_stable_less::<
        T,
        L
    >(v.view(), old(v.view()))
    panics if true
{
    ghost let s0 = v.view();
    seq_eq_outside_refl(s0, lo as int, hi as int);
    seq_perm_refl(s0);
    seq_stable_less_refl::<T, L>(s0);
    let mut top = top0;
    let mut cur_s = cur_s0;
    while top > 0
        invariant top <= 64 && lo <= cur_s && cur_s < hi
        invariant powersort_stack_inv(starts, powers, top as int, lo as int, cur_s as int)
        invariant v.view().len() == s0.len() && buf.view().len() == old(buf.view()).len()
        invariant cell_free::<T>() ==> seq_eq_outside(v.view(), s0, lo as int, hi as int) && seq_perm(v.view(), s0)
        invariant cell_free::<T>() && L::ordered() ==> seq_stable_less::<T, L>(v.view(), s0) && seq_sorted_range::<T, L>(
            v.view(),
            cur_s as int,
            hi as int,
        ) && powersort_stack_ok::<T, L>(v.view(), starts, top as int, cur_s as int)
        decreases top as int
    {
        powersort_inv_pop(starts, powers, top as int, lo as int, cur_s as int);
        top -= 1;
        let s = starts[top];
        ghost let sb_f = v.view();
        powersort_stack_pop_cf::<T, L>(sb_f, starts, top as int, cur_s as int);
        stable_merge_runs(v, s, cur_s, hi, less, buf);
        powersort_step_cf::<T, L>(s0, sb_f, v.view(), lo as int, hi as int, s as int, hi as int);
        powersort_keep_stack_cf::<T, L>(
            sb_f,
            v.view(),
            starts,
            powers,
            top as int,
            lo as int,
            s as int,
            s as int,
            hi as int,
        );
        cur_s = s;
    }
    powersort_inv_top(starts, powers, 0, lo as int, cur_s as int);
}

// Adaptive stable Powersort on `v[lo..hi]` using optional scratch buffer `buf`.
// Discovers natural runs via `stable_next_run`, computes Munro-Wild node powers to maintain a
// nearly optimal merge tree on a fixed stack, and merges via buffered merge or SymMerge fallback.
fn stable_powersort<T, L: SortLess<T>>(v: []mut T, lo: usize, hi: usize, less: L, buf: []mut T)
    requires lo <= hi && hi <= v.len() && hi <= isize::MAX as usize && (buf.len() == 0 || sizeof(T) > 0)
    ensures v.view().len() == old(v.view()).len() && buf.view().len() == old(buf.view()).len()
    ensures cell_free::<T>() ==> seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int) && seq_perm(
        v.view(),
        old(v.view()),
    )
    ensures cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), lo as int, hi as int) && seq_stable_less::<
        T,
        L
    >(v.view(), old(v.view()))
    panics if true
{
    ghost let s0 = v.view();
    let n = hi - lo;
    if n < 2 {
        seq_eq_outside_refl(s0, lo as int, hi as int);
        seq_perm_refl(s0);
        seq_sorted_range_small::<T, L>(s0, lo as int, hi as int);
        seq_stable_less_refl::<T, L>(s0);
        return;
    }
    let mut starts: [usize; 65] = [0; 65];
    let mut powers: [u32; 65] = [0; 65];
    let mut top: usize = 0;
    let mut cur_s = lo;
    let mut cur_e = stable_next_run(v, lo, hi, lo, less);
    powersort_inv_empty(starts, powers, lo as int);
    powersort_stack_empty::<T, L>(v.view(), starts, cur_s as int);
    assert cell_free::<T>() ==> seq_eq_outside(v.view(), s0, lo as int, hi as int) by {
        if cell_free::<T>() {
            seq_eq_outside_widen(v.view(), s0, lo as int, cur_e as int, lo as int, hi as int);
        }
    };
    while cur_e < hi
        invariant lo <= cur_s && cur_s < cur_e && cur_e <= hi && top <= 64
        invariant powersort_stack_inv(starts, powers, top as int, lo as int, cur_s as int)
        invariant v.view().len() == s0.len() && buf.view().len() == old(buf.view()).len()
        invariant cell_free::<T>() ==> seq_eq_outside(v.view(), s0, lo as int, hi as int) && seq_perm(v.view(), s0)
        invariant cell_free::<T>() && L::ordered() ==> seq_stable_less::<T, L>(v.view(), s0) && seq_sorted_range::<T, L>(
            v.view(),
            cur_s as int,
            cur_e as int,
        ) && powersort_stack_ok::<T, L>(v.view(), starts, top as int, cur_s as int)
        decreases hi as int - cur_e as int
    {
        let next_s = cur_e;
        ghost let sb_run = v.view();
        let next_e = stable_next_run(v, lo, hi, next_s, less);
        powersort_step_cf::<T, L>(s0, sb_run, v.view(), lo as int, hi as int, next_s as int, next_e as int);
        powersort_keep_stack_cf::<T, L>(
            sb_run,
            v.view(),
            starts,
            powers,
            top as int,
            lo as int,
            cur_s as int,
            next_s as int,
            next_e as int,
        );
        assert cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), cur_s as int, cur_e as int) by {
            if cell_free::<T>() && L::ordered() {
                seq_sorted_range_disjoint::<T, L>(
                    v.view(),
                    sb_run,
                    next_s as int,
                    next_e as int,
                    cur_s as int,
                    cur_e as int,
                );
            }
        };
        let p = powersort_power(n, cur_s - lo, cur_e - lo, next_e - lo);
        while top > 0 && powers[top - 1] >= p
            invariant lo <= cur_s && cur_s < cur_e && cur_e == next_s && next_s < next_e && next_e <= hi && top <= 64
            invariant powersort_stack_inv(starts, powers, top as int, lo as int, cur_s as int)
            invariant v.view().len() == s0.len() && buf.view().len() == old(buf.view()).len()
            invariant cell_free::<T>() ==> seq_eq_outside(v.view(), s0, lo as int, hi as int) && seq_perm(v.view(), s0)
            invariant cell_free::<T>() && L::ordered() ==> seq_stable_less::<T, L>(v.view(), s0) && seq_sorted_range::<
                T,
                L
            >(v.view(), cur_s as int, cur_e as int) && seq_sorted_range::<T, L>(v.view(), next_s as int, next_e as int) && powersort_stack_ok::<
                T,
                L
            >(v.view(), starts, top as int, cur_s as int)
            decreases top as int
        {
            powersort_inv_pop(starts, powers, top as int, lo as int, cur_s as int);
            top -= 1;
            let s = starts[top];
            ghost let sb_m = v.view();
            powersort_stack_pop_cf::<T, L>(sb_m, starts, top as int, cur_s as int);
            stable_merge_runs(v, s, cur_s, cur_e, less, buf);
            powersort_step_cf::<T, L>(s0, sb_m, v.view(), lo as int, hi as int, s as int, cur_e as int);
            powersort_keep_stack_cf::<T, L>(
                sb_m,
                v.view(),
                starts,
                powers,
                top as int,
                lo as int,
                s as int,
                s as int,
                cur_e as int,
            );
            assert cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), next_s as int, next_e as int) by {
                if cell_free::<T>() && L::ordered() {
                    seq_sorted_range_disjoint::<T, L>(
                        v.view(),
                        sb_m,
                        s as int,
                        cur_e as int,
                        next_s as int,
                        next_e as int,
                    );
                }
            };
            cur_s = s;
        }
        powersort_inv_top(starts, powers, top as int, lo as int, cur_s as int);
        ghost let starts0 = starts;
        ghost let powers0 = powers;
        starts[top] = cur_s;
        powers[top] = p;
        powersort_inv_push(starts0, powers0, starts, powers, top as int, lo as int, cur_s as int, next_s as int, p);
        powersort_stack_push_cf::<T, L>(v.view(), starts0, starts, top as int, cur_s as int, cur_e as int);
        top += 1;
        cur_s = next_s;
        cur_e = next_e;
    }
    ghost let sb_fl = v.view();
    stable_powersort_flush(v, lo, hi, starts, powers, top, cur_s, less, buf);
    powersort_step_cf::<T, L>(s0, sb_fl, v.view(), lo as int, hi as int, lo as int, hi as int);
}

fn has_natural_runs<T, L: SortLess<T>>(v: []mut T, n: usize, asc: usize, desc: usize, less: L) bool
    requires n <= v.len()
    ensures v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> v.view() == old(v.view())
    panics if true
{
    if asc >= 16 || desc >= 16 {
        return true;
    }
    if n < 128 {
        return false;
    }
    ghost let s0 = v.view();
    let mut mono: usize = 0;
    let stride = (n - 2) / 32;
    arith::div_mod((n - 2) as int, 32);
    for s in 0..32usize
        invariant v.view().len() == s0.len()
        invariant cell_free::<T>() ==> v.view() == s0
    {
        arith::mul_le(s as int, 31, stride as int);
        let p = s * stride;
        let d0 = less.lt(&unsafe v.ptr[p + 1], &unsafe v.ptr[p]);
        let d1 = less.lt(&unsafe v.ptr[p + 2], &unsafe v.ptr[p + 1]);
        mono += (d0 == d1) as usize;
    }
    return mono >= 22;
}

fn sort_stable_impl<T, A: Allocator, L: SortLess<T>>(v: []mut T, alloc0: A, less: L)
    requires sizeof(T) == 0 || v.len() as int <= isize::MAX as int / sizeof(T) as int
    ensures v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    ensures cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), 0, v.view().len()) && seq_stable_less::<
        T,
        L
    >(v.view(), old(v.view()))
    panics if true
{
    ghost let s0 = v.view();
    let n = v.len();
    if n < 2 {
        seq_perm_refl(s0);
        seq_sorted_range_small::<T, L>(s0, 0, n as int);
        seq_stable_less_refl::<T, L>(s0);
        return;
    }
    if n <= SORT_INSERTION_MAX {
        sort_insertion(v, 0, n, less);
        return;
    }
    let mut asc: usize = 1;
    while asc < n && !less.lt(&v[asc], &v[asc - 1])
        invariant 1 <= asc && asc <= n && v.view().len() == s0.len()
        invariant cell_free::<T>() ==> v.view() == s0
        invariant cell_free::<T>() && L::ordered() ==> forall k in 0..asc as int - 1 { !L::lt_spec(&s0[k + 1], &s0[k]) }
        decreases n as int - asc as int
    {
        asc += 1;
    }
    if asc == n {
        seq_perm_refl(s0);
        seq_stable_less_refl::<T, L>(s0);
        assert cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(s0, 0, n as int) by {
            if cell_free::<T>() && L::ordered() {
                seq_sorted_range_from_less::<T, L>(s0, 0, n as int);
            }
        };
        return;
    }
    let mut desc: usize = 0;
    if asc == 1 {
        desc = 1;
        while desc < n && less.lt(&v[desc], &v[desc - 1])
            invariant 1 <= desc && desc <= n && v.view().len() == s0.len()
            invariant cell_free::<T>() ==> v.view() == s0
            invariant cell_free::<T>() && L::ordered() ==> forall k in 0..desc as int - 1 {
                L::lt_spec(&s0[k + 1], &s0[k])
            }
            decreases n as int - desc as int
        {
            desc += 1;
        }
        if desc == n {
            seq_reverse_slice(v, 0, n);

            assert cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), 0, n as int) && seq_stable_less::<
                T,
                L
            >(v.view(), s0) by {
                if cell_free::<T>() && L::ordered() {
                    seq_eq_outside_from_take_skip(v.view(), s0, 0, n as int);
                    seq_stable_less_strict_desc_rev::<T, L>(less, s0, v.view(), 0, n as int);
                }
            };
            return;
        }
    }
    if sizeof(T) == 0 {
        if n <= isize::MAX as usize {
            stable_powersort(v, 0, n, less, unsafe SliceMut::<T> { ptr: null, len: 0 });
        } else {
            sort_insertion(v, 0, n, less);
        }
        return;
    }
    arith::mul_le(n as int, isize::MAX as int / sizeof(T) as int, sizeof(T) as int);
    arith::div_mod(isize::MAX as int, sizeof(T) as int);
    let mut alloc = alloc0;
    let buf_ptr = (unsafe alloc.alloc(n * sizeof(T), alignof(T))) as *mut T;
    let buf = unsafe SliceMut::<T> { ptr: buf_ptr, len: n };
    if sizeof(T) <= 64 && alignof(T) <= 8 && n > STABLE_QUICK_MIN && !has_natural_runs(v, n, asc, desc, less) {
        let depth = 2 * (64 - (n as u64).leading_zeros() as u32);
        stable_quick(v, 0, n, buf, less, depth);
    } else {
        stable_powersort(v, 0, n, less, buf);
    }
    unsafe alloc.dealloc(buf_ptr, n * sizeof(T), alignof(T));
}

@always_inline
const fn slice_copy<T>(dst: []mut T, di: usize, src: []mut T, si: usize, count: usize)
    requires di <= dst.len() && count <= dst.len() - di && si <= src.len() && count <= src.len() - si
    requires count == 0 || sizeof(T) > 0
    ensures dst.view().len() == old(dst.view()).len()
    ensures forall k in 0..di as int { dst.view()[k] == old(dst.view())[k] }
    ensures forall k in di as int..di as int + count as int { dst.view()[k] == src.view()[si as int + (k - di as int)] }
    ensures forall k in di as int + count as int..old(dst.view()).len() as int { dst.view()[k] == old(dst.view())[k] }
    ensures src.view() == old(src.view())
    panics if false
{
    if count == 0 {
        return;
    }
    unsafe {
        memcpy(dst.ptr + di, src.ptr + si, count * sizeof(T));
    }
}

@always_inline
const fn slice_move<T>(v: []mut T, di: usize, si: usize, count: usize)
    requires di <= v.len() && count <= v.len() - di && si <= v.len() && count <= v.len() - si
    requires count == 0 || sizeof(T) > 0
    ensures v.view().len() == old(v.view()).len()
    ensures forall k in 0..di as int { v.view()[k] == old(v.view())[k] }
    ensures forall k in di as int..di as int + count as int {
        v.view()[k] == old(v.view())[si as int + (k - di as int)]
    }
    ensures forall k in di as int + count as int..old(v.view()).len() as int { v.view()[k] == old(v.view())[k] }
    panics if false
{
    if count == 0 {
        return;
    }
    unsafe {
        memmove(v.ptr + di, v.ptr + si, count * sizeof(T));
    }
}

@opaque
spec fn rot_at<T>(s: Seq<T>, lo: int, hi: int, left: int, k: int) T
    requires 0 <= lo && lo <= hi && hi <= s.len() && 0 <= left && left <= hi - lo && 0 <= k && k < hi - lo
{
    let right = hi - lo - left;
    return if k < right {
        s[lo + left + k]
    } else {
        s[lo + k - right]
    };
}

lemma rot_at_lo<T>(s: Seq<T>, lo: int, hi: int, left: int, k: int)
    requires 0 <= lo && lo <= hi && hi <= s.len() && 0 <= left && left <= hi - lo && 0 <= k && k < hi - lo - left
    ensures rot_at(s, lo, hi, left, k) == s[lo + left + k]
{}

lemma rot_at_hi<T>(s: Seq<T>, lo: int, hi: int, left: int, k: int)
    requires 0 <= lo && lo <= hi && hi <= s.len() && 0 <= left && left <= hi - lo && hi - lo - left <= k && k < hi - lo
    ensures rot_at(s, lo, hi, left, k) == s[lo + k - (hi - lo - left)]
{}

lemma rot_finish_seq<T>(s0: Seq<T>, s1: Seq<T>, lo: int, hi: int, left: int)
    requires s0.len() == s1.len() && 0 <= lo && lo <= hi && hi <= s0.len() && 0 <= left && left <= hi - lo
    requires s1.take(lo) == s0.take(lo) && s1.skip(hi) == s0.skip(hi)
    requires s1.subrange(lo, hi) == s0.subrange(lo, hi).skip(left).concat(s0.subrange(lo, hi).take(left))
    ensures seq_perm(s1, s0)
{
    let sub0 = s0.subrange(lo, hi);
    let a = sub0.take(left);
    let b = sub0.skip(left);
    assert sub0 == a.concat(b) by {};
    seq_perm_rotate(a, b);
    seq_perm_sym(a.concat(b), b.concat(a));
    seq_perm_sub(s1, s0, lo, hi);
}

lemma rot_finish_split<T>(s0: Seq<T>, s1: Seq<T>, lo: int, hi: int, left: int)
    requires s0.len() == s1.len() && 0 <= lo && lo <= hi && hi <= s0.len() && 0 <= left && left <= hi - lo
    requires forall k in 0..lo { s1[k] == s0[k] }
    requires forall k in hi..s0.len() as int { s1[k] == s0[k] }
    requires forall k in lo..hi - left { s1[k] == s0[k + left] }
    requires forall k in hi - left..hi { s1[k] == s0[k - (hi - lo - left)] }
    ensures s1.take(lo) == s0.take(lo) && s1.skip(hi) == s0.skip(hi)
    ensures s1.subrange(lo, hi) == s0.subrange(lo, hi).skip(left).concat(s0.subrange(lo, hi).take(left))
    ensures seq_perm(s1, s0)
{
    rot_finish_seq(s0, s1, lo, hi, left);
}

lemma rot_finish<T>(s0: Seq<T>, s1: Seq<T>, lo: int, hi: int, left: int)
    requires s0.len() == s1.len() && 0 <= lo && lo <= hi && hi <= s0.len() && 0 <= left && left <= hi - lo
    requires forall k in 0..lo { s1[k] == s0[k] }
    requires forall k in hi..s0.len() as int { s1[k] == s0[k] }
    requires forall k in lo..hi { s1[k] == rot_at(s0, lo, hi, left, k - lo) }
    ensures s1.take(lo) == s0.take(lo) && s1.skip(hi) == s0.skip(hi)
    ensures s1.subrange(lo, hi) == s0.subrange(lo, hi).skip(left).concat(s0.subrange(lo, hi).take(left))
    ensures seq_perm(s1, s0)
{
    rot_finish_seq(s0, s1, lo, hi, left);
}

lemma rot_trinity_after_rev<T>(s0: Seq<T>, sb: Seq<T>, s1: Seq<T>, lo: int, hi: int, left: int, a: int, d: int)
    requires s0.len() == sb.len() && sb.len() == s1.len() && 0 <= lo && lo <= hi && hi <= s0.len() && 0 <= left && left <= hi - lo
    requires 0 <= a && a <= d && d <= hi - lo && a + d == hi - lo
    requires forall k in 0..lo { sb[k] == s0[k] }
    requires forall k in hi..s0.len() as int { sb[k] == s0[k] }
    requires forall k in lo..lo + a { sb[k] == rot_at(s0, lo, hi, left, k - lo) }
    requires forall k in lo + d..hi { sb[k] == rot_at(s0, lo, hi, left, k - lo) }
    requires forall k in lo + a..lo + d { sb[k] == rot_at(s0, lo, hi, left, hi - 1 - k) }
    requires s1.take(lo + a) == sb.take(lo + a) && s1.skip(lo + d) == sb.skip(lo + d)
    requires forall k in lo + a..lo + d { s1[k] == sb[2 * lo + a + d - 1 - k] }
    ensures s1.take(lo) == s0.take(lo) && s1.skip(hi) == s0.skip(hi)
    ensures s1.subrange(lo, hi) == s0.subrange(lo, hi).skip(left).concat(s0.subrange(lo, hi).take(left))
    ensures seq_perm(s1, s0)
{
    let mut k: int = 0;
    while k < lo
        invariant 0 <= k && k <= lo
        invariant forall q in 0..k { s1[q] == s0[q] }
        decreases lo - k
    {
        assert s1[k] == s1.take(lo + a)[k] && sb[k] == sb.take(lo + a)[k] by {};
        k += 1;
    }
    let mut r: int = hi;
    while r < s0.len() as int
        invariant hi <= r && r <= s0.len() as int
        invariant forall q in hi..r { s1[q] == s0[q] }
        decreases s0.len() as int - r
    {
        assert s1[r] == s1.skip(lo + d)[r - (lo + d)] && sb[r] == sb.skip(lo + d)[r - (lo + d)] by {};
        r += 1;
    }
    let mut j: int = lo;
    while j < hi
        invariant lo <= j && j <= hi
        invariant forall q in lo..j { s1[q] == rot_at(s0, lo, hi, left, q - lo) }
        decreases hi - j
    {
        if j < lo + a {
            assert s1[j] == s1.take(lo + a)[j] && sb[j] == sb.take(lo + a)[j] by {};
        } else if j >= lo + d {
            assert s1[j] == s1.skip(lo + d)[j - (lo + d)] && sb[j] == sb.skip(lo + d)[j - (lo + d)] by {};
        } else {
            let m = 2 * lo + a + d - 1 - j;
            assert m == lo + hi - 1 - j && hi - 1 - m == j - lo by {};
        }
        j += 1;
    }
    rot_finish(s0, s1, lo, hi, left);
}

lemma rot_buf_join<T>(s0: Seq<T>, b1: Seq<T>, v1: Seq<T>, v2: Seq<T>, lo: int, hi: int, left: int, left_shorter: bool)
    requires s0.len() == v1.len() && v1.len() == v2.len() && 0 <= lo && lo <= hi && hi <= s0.len() && 0 <= left && left <= hi - lo
    requires left_shorter ==> left <= b1.len() && forall k in 0..left { b1[k] == s0[lo + k] } && forall k in 0..lo {
        v1[k] == s0[k]
    } && forall k in lo..hi - left { v1[k] == s0[k + left] } && forall k in hi - left..s0.len() as int {
        v1[k] == s0[k]
    } && forall k in 0..hi - left { v2[k] == v1[k] } && forall k in hi - left..hi { v2[k] == b1[k - (hi - left)] } && forall k in hi..s0.len() as int {
        v2[k] == v1[k]
    }
    requires !left_shorter ==> hi - lo - left <= b1.len() && forall k in 0..hi - lo - left {
        b1[k] == s0[lo + left + k]
    } && forall k in 0..hi - left { v1[k] == s0[k] } && forall k in hi - left..hi { v1[k] == s0[k - (hi - lo - left)] } && forall k in hi..s0.len() as int {
        v1[k] == s0[k]
    } && forall k in 0..lo { v2[k] == v1[k] } && forall k in lo..hi - left { v2[k] == b1[k - lo] } && forall k in hi - left..s0.len() as int {
        v2[k] == v1[k]
    }
    ensures v2.take(lo) == s0.take(lo) && v2.skip(hi) == s0.skip(hi)
    ensures v2.subrange(lo, hi) == s0.subrange(lo, hi).skip(left).concat(s0.subrange(lo, hi).take(left))
    ensures seq_perm(v2, s0)
{
    let right = hi - lo - left;
    let mut k: int = lo;
    while k < hi - left
        invariant lo <= k && k <= hi - left
        invariant forall q in lo..k { v2[q] == s0[q + left] }
        decreases hi - left - k
    {
        if !left_shorter {
            assert b1[k - lo] == s0[lo + left + (k - lo)] by {};
        }
        k += 1;
    }
    let mut j: int = hi - left;
    while j < hi
        invariant hi - left <= j && j <= hi
        invariant forall q in hi - left..j { v2[q] == s0[q - right] }
        decreases hi - j
    {
        if left_shorter {
            assert b1[j - (hi - left)] == s0[lo + (j - (hi - left))] by {};
        }
        j += 1;
    }
    rot_finish_split(s0, v2, lo, hi, left);
}

lemma rot_bridge_r_join<T>(s0: Seq<T>, b0: Seq<T>, v1: Seq<T>, v2: Seq<T>, lo: int, hi: int, left: int)
    requires s0.len() == v1.len() && v1.len() == v2.len() && 0 <= lo && lo <= hi && hi <= s0.len() && 0 <= left && left < hi - lo - left
    requires hi - lo - 2 * left <= b0.len()
    requires forall k in 0..hi - lo - 2 * left { b0[k] == s0[lo + left + k] }
    requires forall k in 0..lo { v1[k] == s0[k] }
    requires forall k in hi..s0.len() as int { v1[k] == s0[k] }
    requires forall k in hi - 2 * left..hi - left { v1[k] == s0[k + left] }
    requires forall k in hi - left..hi { v1[k] == s0[k - (hi - lo - left)] }
    requires forall k in 0..lo { v2[k] == v1[k] }
    requires forall k in lo..hi - 2 * left { v2[k] == b0[k - lo] }
    requires forall k in hi - 2 * left..s0.len() as int { v2[k] == v1[k] }
    ensures v2.take(lo) == s0.take(lo) && v2.skip(hi) == s0.skip(hi)
    ensures v2.subrange(lo, hi) == s0.subrange(lo, hi).skip(left).concat(s0.subrange(lo, hi).take(left))
    ensures seq_perm(v2, s0)
{
    let mut k: int = lo;
    while k < hi - left
        invariant lo <= k && k <= hi - left
        invariant forall q in lo..k { v2[q] == s0[q + left] }
        decreases hi - left - k
    {
        if k < hi - 2 * left {
            assert b0[k - lo] == s0[lo + left + (k - lo)] by {};
        }
        k += 1;
    }
    rot_finish_split(s0, v2, lo, hi, left);
}

lemma rot_bridge_l_join<T>(s0: Seq<T>, b0: Seq<T>, v1: Seq<T>, v2: Seq<T>, lo: int, hi: int, left: int)
    requires s0.len() == v1.len() && v1.len() == v2.len() && 0 <= lo && lo <= hi && hi <= s0.len() && hi - lo - left < left && left <= hi - lo
    requires 2 * left - (hi - lo) <= b0.len()
    requires forall k in 0..2 * left - (hi - lo) { b0[k] == s0[hi - left + k] }
    requires forall k in 0..lo { v1[k] == s0[k] }
    requires forall k in hi..s0.len() as int { v1[k] == s0[k] }
    requires forall k in lo..hi - left { v1[k] == s0[k + left] }
    requires forall k in hi - left..lo + 2 * (hi - lo - left) { v1[k] == s0[k - (hi - lo - left)] }
    requires forall k in 0..lo + 2 * (hi - lo - left) { v2[k] == v1[k] }
    requires forall k in lo + 2 * (hi - lo - left)..hi { v2[k] == b0[k - (lo + 2 * (hi - lo - left))] }
    requires forall k in hi..s0.len() as int { v2[k] == v1[k] }
    ensures v2.take(lo) == s0.take(lo) && v2.skip(hi) == s0.skip(hi)
    ensures v2.subrange(lo, hi) == s0.subrange(lo, hi).skip(left).concat(s0.subrange(lo, hi).take(left))
    ensures seq_perm(v2, s0)
{
    let right = hi - lo - left;
    let mid = lo + 2 * right;
    let mut k: int = hi - left;
    while k < hi
        invariant hi - left <= k && k <= hi
        invariant forall q in hi - left..k { v2[q] == s0[q - right] }
        decreases hi - k
    {
        if k >= mid {
            assert b0[k - mid] == s0[hi - left + (k - mid)] && hi - left + (k - mid) == k - right by {};
        }
        k += 1;
    }
    rot_finish_split(s0, v2, lo, hi, left);
}

lemma rot_trinity_mid_l<T>(s0: Seq<T>, s: Seq<T>, lo: int, hi: int, left: int, a: int, c: int, d: int)
    requires s0.len() == s.len() && 0 <= lo && lo <= hi && hi <= s0.len() && 0 <= left && left <= hi - lo
    requires 0 <= a && a <= c && c <= d && d <= hi - lo && a + d == hi - lo && c == a + left && d - c <= 1
    requires forall k in lo + a..lo + c { s[k] == rot_at(s0, lo, hi, left, hi - 1 - k) }
    requires forall k in lo + c..lo + d { s[k] == s0[k] }
    ensures forall k in lo + a..lo + d { s[k] == rot_at(s0, lo, hi, left, hi - 1 - k) }
{
    if c < d {
        assert c + 1 == d && hi - 1 - (lo + c) == c - left && c - left < hi - lo - left by {};
        assert rot_at(s0, lo, hi, left, hi - 1 - (lo + c)) == s0[lo + c] by {};
    }
}

lemma rot_trinity_mid_r<T>(s0: Seq<T>, s: Seq<T>, lo: int, hi: int, left: int, a: int, b: int, d: int)
    requires s0.len() == s.len() && 0 <= lo && lo <= hi && hi <= s0.len() && 0 <= left && left <= hi - lo
    requires 0 <= a && a <= b && b <= d && d <= hi - lo && a + d == hi - lo && d == b + (hi - lo - left) && b - a <= 1
    requires forall k in lo + a..lo + b { s[k] == s0[k] }
    requires forall k in lo + b..lo + d { s[k] == rot_at(s0, lo, hi, left, hi - 1 - k) }
    ensures forall k in lo + a..lo + d { s[k] == rot_at(s0, lo, hi, left, hi - 1 - k) }
{
    if a < b {
        let right = hi - lo - left;
        assert a + 1 == b && hi - 1 - (lo + a) == right + a && rot_at(s0, lo, hi, left, hi - 1 - (lo + a)) == s0[lo + a] by {};
    }
}

// In-place Trinity rotation (`v[lo..hi]` rotated left by `left`) when `left < right`:
// interleaves 4-pointer bridge swaps with a final reversal of the remaining suffix.
const fn stable_rotate_trinity_l<T>(v: []mut T, lo: usize, hi: usize, left: usize)
    requires lo <= hi && hi <= v.len() && left <= hi - lo && left < hi - lo - left
    ensures v.view().len() == old(v.view()).len()
    ensures v.view().take(lo as int) == old(v.view()).take(lo as int)
    ensures v.view().skip(hi as int) == old(v.view()).skip(hi as int)
    ensures v.view().subrange(lo as int, hi as int) == old(v.view()).subrange(lo as int, hi as int).skip(left as int).concat(
        old(v.view()).subrange(lo as int, hi as int).take(left as int),
    )
    ensures seq_perm(v.view(), old(v.view()))
    panics if false
{
    ghost let s0 = v.view();
    let n = hi - lo;
    let right = n - left;
    let mut a: usize = 0;
    let mut b = left;
    let mut c = left;
    let mut d = n;
    let m1 = left / 2;
    for step in 0..m1
        invariant a == step && b == left - step && c == left + step && d == n - step
        invariant v.view().len() == s0.len()
        invariant forall k in 0..lo as int { v.view()[k] == s0[k] }
        invariant forall k in hi as int..s0.len() as int { v.view()[k] == s0[k] }
        invariant forall k in lo as int..lo as int + a as int {
            v.view()[k] == rot_at(s0, lo as int, hi as int, left as int, k - lo as int)
        }
        invariant forall k in lo as int + d as int..hi as int {
            v.view()[k] == rot_at(s0, lo as int, hi as int, left as int, k - lo as int)
        }
        invariant forall k in lo as int + a as int..lo as int + b as int { v.view()[k] == s0[k] }
        invariant forall k in lo as int + b as int..lo as int + c as int {
            v.view()[k] == rot_at(s0, lo as int, hi as int, left as int, hi as int - 1 - k)
        }
        invariant forall k in lo as int + c as int..lo as int + d as int { v.view()[k] == s0[k] }
    {
        b -= 1;
        d -= 1;
        rot_at_lo(s0, lo as int, hi as int, left as int, a as int);
        rot_at_hi(s0, lo as int, hi as int, left as int, d as int);
        rot_at_hi(s0, lo as int, hi as int, left as int, hi as int - 1 - (lo as int + b as int));
        rot_at_lo(s0, lo as int, hi as int, left as int, hi as int - 1 - (lo as int + c as int));
        unsafe {
            let t = v.ptr[lo + b];
            v.ptr[lo + b] = v.ptr[lo + a];
            v.ptr[lo + a] = v.ptr[lo + c];
            v.ptr[lo + c] = v.ptr[lo + d];
            v.ptr[lo + d] = t;
        }
        a += 1;
        c += 1;
    }

    assert forall k in lo as int + a as int..lo as int + c as int {
        v.view()[k] == rot_at(s0, lo as int, hi as int, left as int, hi as int - 1 - k)
    } by {
        if a < b {
            assert b as int == a as int + 1 && hi as int - 1 - (lo as int + a as int) == right as int + a as int by {};
            rot_at_hi(s0, lo as int, hi as int, left as int, hi as int - 1 - (lo as int + a as int));
        }
    };
    let m2 = (d - c) / 2;
    ghost let a0 = a;
    ghost let c0 = c;
    ghost let d0 = d;
    for step in 0..m2
        invariant a == a0 + step && c == c0 + step && d == d0 - step
        invariant a as int + d as int == n as int && c as int == a as int + left as int && c <= d
        invariant v.view().len() == s0.len()
        invariant forall k in 0..lo as int { v.view()[k] == s0[k] }
        invariant forall k in hi as int..s0.len() as int { v.view()[k] == s0[k] }
        invariant forall k in lo as int..lo as int + a as int {
            v.view()[k] == rot_at(s0, lo as int, hi as int, left as int, k - lo as int)
        }
        invariant forall k in lo as int + d as int..hi as int {
            v.view()[k] == rot_at(s0, lo as int, hi as int, left as int, k - lo as int)
        }
        invariant forall k in lo as int + a as int..lo as int + c as int {
            v.view()[k] == rot_at(s0, lo as int, hi as int, left as int, hi as int - 1 - k)
        }
        invariant forall k in lo as int + c as int..lo as int + d as int { v.view()[k] == s0[k] }
    {
        d -= 1;
        rot_at_lo(s0, lo as int, hi as int, left as int, a as int);
        rot_at_lo(s0, lo as int, hi as int, left as int, hi as int - 1 - (lo as int + c as int));
        assert hi as int - 1 - (lo as int + a as int) == d as int by {};
        unsafe {
            let t = v.ptr[lo + c];
            v.ptr[lo + c] = v.ptr[lo + d];
            v.ptr[lo + d] = v.ptr[lo + a];
            v.ptr[lo + a] = t;
        }
        a += 1;
        c += 1;
    }
    ghost let sb = v.view();
    rot_trinity_mid_l(s0, sb, lo as int, hi as int, left as int, a as int, c as int, d as int);
    seq_reverse_slice(v, lo + a, lo + d);
    rot_trinity_after_rev(s0, sb, v.view(), lo as int, hi as int, left as int, a as int, d as int);
}

// In-place Trinity rotation (`v[lo..hi]` rotated left by `left`) when `right <= left`:
// symmetric 4-pointer bridge swaps favoring the shorter right segment, followed by a prefix reversal.
const fn stable_rotate_trinity_r<T>(v: []mut T, lo: usize, hi: usize, left: usize)
    requires lo <= hi && hi <= v.len() && left <= hi - lo && hi - lo - left <= left
    ensures v.view().len() == old(v.view()).len()
    ensures v.view().take(lo as int) == old(v.view()).take(lo as int)
    ensures v.view().skip(hi as int) == old(v.view()).skip(hi as int)
    ensures v.view().subrange(lo as int, hi as int) == old(v.view()).subrange(lo as int, hi as int).skip(left as int).concat(
        old(v.view()).subrange(lo as int, hi as int).take(left as int),
    )
    ensures seq_perm(v.view(), old(v.view()))
    panics if false
{
    ghost let s0 = v.view();
    let n = hi - lo;
    let right = n - left;
    let mut a: usize = 0;
    let mut b = left;
    let mut c = left;
    let mut d = n;
    let m1 = right / 2;
    for step in 0..m1
        invariant a == step && b == left - step && c == left + step && d == n - step
        invariant v.view().len() == s0.len()
        invariant forall k in 0..lo as int { v.view()[k] == s0[k] }
        invariant forall k in hi as int..s0.len() as int { v.view()[k] == s0[k] }
        invariant forall k in lo as int..lo as int + a as int {
            v.view()[k] == rot_at(s0, lo as int, hi as int, left as int, k - lo as int)
        }
        invariant forall k in lo as int + d as int..hi as int {
            v.view()[k] == rot_at(s0, lo as int, hi as int, left as int, k - lo as int)
        }
        invariant forall k in lo as int + a as int..lo as int + b as int { v.view()[k] == s0[k] }
        invariant forall k in lo as int + b as int..lo as int + c as int {
            v.view()[k] == rot_at(s0, lo as int, hi as int, left as int, hi as int - 1 - k)
        }
        invariant forall k in lo as int + c as int..lo as int + d as int { v.view()[k] == s0[k] }
    {
        b -= 1;
        d -= 1;
        rot_at_lo(s0, lo as int, hi as int, left as int, a as int);
        rot_at_hi(s0, lo as int, hi as int, left as int, d as int);
        rot_at_hi(s0, lo as int, hi as int, left as int, hi as int - 1 - (lo as int + b as int));
        rot_at_lo(s0, lo as int, hi as int, left as int, hi as int - 1 - (lo as int + c as int));
        unsafe {
            let t = v.ptr[lo + b];
            v.ptr[lo + b] = v.ptr[lo + a];
            v.ptr[lo + a] = v.ptr[lo + c];
            v.ptr[lo + c] = v.ptr[lo + d];
            v.ptr[lo + d] = t;
        }
        a += 1;
        c += 1;
    }

    assert forall k in lo as int + b as int..lo as int + d as int {
        v.view()[k] == rot_at(s0, lo as int, hi as int, left as int, hi as int - 1 - k)
    } by {
        if c < d {
            assert d as int == c as int + 1 && hi as int - 1 - (lo as int + c as int) == c as int - left as int by {};
            rot_at_lo(s0, lo as int, hi as int, left as int, hi as int - 1 - (lo as int + c as int));
        }
    };
    let m2 = (b - a) / 2;
    ghost let a0 = a;
    ghost let b0 = b;
    ghost let d0 = d;
    for step in 0..m2
        invariant a == a0 + step && b == b0 - step && d == d0 - step
        invariant a as int + d as int == n as int && d as int == b as int + right as int && a <= b
        invariant v.view().len() == s0.len()
        invariant forall k in 0..lo as int { v.view()[k] == s0[k] }
        invariant forall k in hi as int..s0.len() as int { v.view()[k] == s0[k] }
        invariant forall k in lo as int..lo as int + a as int {
            v.view()[k] == rot_at(s0, lo as int, hi as int, left as int, k - lo as int)
        }
        invariant forall k in lo as int + d as int..hi as int {
            v.view()[k] == rot_at(s0, lo as int, hi as int, left as int, k - lo as int)
        }
        invariant forall k in lo as int + a as int..lo as int + b as int { v.view()[k] == s0[k] }
        invariant forall k in lo as int + b as int..lo as int + d as int {
            v.view()[k] == rot_at(s0, lo as int, hi as int, left as int, hi as int - 1 - k)
        }
    {
        b -= 1;
        d -= 1;
        rot_at_hi(s0, lo as int, hi as int, left as int, d as int);
        rot_at_hi(s0, lo as int, hi as int, left as int, hi as int - 1 - (lo as int + b as int));
        assert hi as int - 1 - (lo as int + d as int) == a as int by {};
        unsafe {
            let t = v.ptr[lo + b];
            v.ptr[lo + b] = v.ptr[lo + a];
            v.ptr[lo + a] = v.ptr[lo + d];
            v.ptr[lo + d] = t;
        }
        a += 1;
    }
    ghost let sb = v.view();
    rot_trinity_mid_r(s0, sb, lo as int, hi as int, left as int, a as int, b as int, d as int);
    seq_reverse_slice(v, lo + a, lo + d);
    rot_trinity_after_rev(s0, sb, v.view(), lo as int, hi as int, left as int, a as int, d as int);
}

const fn stable_rotate_bridge_r<T>(v: []mut T, lo: usize, hi: usize, left: usize, buf: []mut T)
    requires lo <= hi && hi <= v.len() && left <= hi - lo
    requires left < hi - lo - left && hi - lo - left - left <= buf.len() && sizeof(T) > 0
    ensures v.view().len() == old(v.view()).len()
    ensures v.view().take(lo as int) == old(v.view()).take(lo as int)
    ensures v.view().skip(hi as int) == old(v.view()).skip(hi as int)
    ensures v.view().subrange(lo as int, hi as int) == old(v.view()).subrange(lo as int, hi as int).skip(left as int).concat(
        old(v.view()).subrange(lo as int, hi as int).take(left as int),
    )
    ensures seq_perm(v.view(), old(v.view()))
    panics if false
{
    ghost let s0 = v.view();
    let n = hi - lo;
    let right = n - left;
    let bridge = right - left;
    slice_copy(buf, 0, v, lo + left, bridge);
    ghost let b0 = buf.view();
    let mut b = left;
    let mut c = right;
    let mut d = n;
    for step in 0..left
        invariant b == left - step && c == right - step && d == n - step
        invariant v.view().len() == s0.len() && buf.view() == b0
        invariant forall k in 0..lo as int { v.view()[k] == s0[k] }
        invariant forall k in hi as int..s0.len() as int { v.view()[k] == s0[k] }
        invariant forall k in lo as int..lo as int + b as int { v.view()[k] == s0[k] }
        invariant forall k in lo as int + c as int..lo as int + right as int { v.view()[k] == s0[k + left as int] }
        invariant forall k in lo as int + right as int..lo as int + d as int { v.view()[k] == s0[k] }
        invariant forall k in lo as int + d as int..hi as int { v.view()[k] == s0[k - right as int] }
    {
        c -= 1;
        d -= 1;
        b -= 1;
        unsafe {
            v.ptr[lo + c] = v.ptr[lo + d];
            v.ptr[lo + d] = v.ptr[lo + b];
        }
    }
    ghost let v1 = v.view();
    slice_copy(v, lo, buf, 0, bridge);
    rot_bridge_r_join(s0, b0, v1, v.view(), lo as int, hi as int, left as int);
}

const fn stable_rotate_bridge_l<T>(v: []mut T, lo: usize, hi: usize, left: usize, buf: []mut T)
    requires lo <= hi && hi <= v.len() && left <= hi - lo
    requires hi - lo - left < left && left - (hi - lo - left) <= buf.len() && sizeof(T) > 0
    ensures v.view().len() == old(v.view()).len()
    ensures v.view().take(lo as int) == old(v.view()).take(lo as int)
    ensures v.view().skip(hi as int) == old(v.view()).skip(hi as int)
    ensures v.view().subrange(lo as int, hi as int) == old(v.view()).subrange(lo as int, hi as int).skip(left as int).concat(
        old(v.view()).subrange(lo as int, hi as int).take(left as int),
    )
    ensures seq_perm(v.view(), old(v.view()))
    panics if false
{
    ghost let s0 = v.view();
    let n = hi - lo;
    let right = n - left;
    let bridge = left - right;
    slice_copy(buf, 0, v, lo + right, bridge);
    ghost let b0 = buf.view();
    let mut a: usize = 0;
    let mut b = left;
    let mut c = right;
    for step in 0..right
        invariant a == step && b == left + step && c == right + step
        invariant v.view().len() == s0.len() && buf.view() == b0
        invariant forall k in 0..lo as int { v.view()[k] == s0[k] }
        invariant forall k in hi as int..s0.len() as int { v.view()[k] == s0[k] }
        invariant forall k in lo as int..lo as int + a as int { v.view()[k] == s0[k + left as int] }
        invariant forall k in lo as int + a as int..lo as int + right as int { v.view()[k] == s0[k] }
        invariant forall k in lo as int + right as int..lo as int + c as int { v.view()[k] == s0[k - right as int] }
        invariant forall k in lo as int + b as int..hi as int { v.view()[k] == s0[k] }
    {
        unsafe {
            v.ptr[lo + c] = v.ptr[lo + a];
            v.ptr[lo + a] = v.ptr[lo + b];
        }
        a += 1;
        b += 1;
        c += 1;
    }
    ghost let v1 = v.view();
    slice_copy(v, lo + (n - bridge), buf, 0, bridge);
    rot_bridge_l_join(s0, b0, v1, v.view(), lo as int, hi as int, left as int);
}

const fn stable_rotate_slice<T>(v: []mut T, lo: usize, hi: usize, left: usize, buf: []mut T)
    requires lo <= hi && hi <= v.len() && left <= hi - lo
    requires buf.len() == 0 || sizeof(T) > 0
    ensures v.view().len() == old(v.view()).len()
    ensures v.view().take(lo as int) == old(v.view()).take(lo as int)
    ensures v.view().skip(hi as int) == old(v.view()).skip(hi as int)
    ensures v.view().subrange(lo as int, hi as int) == old(v.view()).subrange(lo as int, hi as int).skip(left as int).concat(
        old(v.view()).subrange(lo as int, hi as int).take(left as int),
    )
    ensures seq_perm(v.view(), old(v.view()))
    panics if false
{
    ghost let s0 = v.view();
    let n = hi - lo;
    let right = n - left;
    if left == 0 || right == 0 {
        rot_finish_seq(s0, v.view(), lo as int, hi as int, left as int);
        return;
    }
    let room = buf.len();
    if left <= right && left <= room {
        slice_copy(buf, 0, v, lo, left);
        ghost let b1 = buf.view();
        slice_move(v, lo, lo + left, right);
        ghost let v1 = v.view();
        slice_copy(v, lo + right, buf, 0, left);
        rot_buf_join(s0, b1, v1, v.view(), lo as int, hi as int, left as int, true);
        return;
    }
    if right < left && right <= room {
        slice_copy(buf, 0, v, lo + left, right);
        ghost let b1 = buf.view();
        slice_move(v, lo + right, lo, left);
        ghost let v1 = v.view();
        slice_copy(v, lo, buf, 0, right);
        rot_buf_join(s0, b1, v1, v.view(), lo as int, hi as int, left as int, false);
        return;
    }
    if left < right && right - left <= room {
        stable_rotate_bridge_r(v, lo, hi, left, buf);
        return;
    }
    if right < left && left - right <= room {
        stable_rotate_bridge_l(v, lo, hi, left, buf);
        return;
    }
    if left < right {
        stable_rotate_trinity_l(v, lo, hi, left);
    } else {
        stable_rotate_trinity_r(v, lo, hi, left);
    }
}

@opaque
spec fn seq_filter_pred<T, P: SortPivotPred<T>>(s: Seq<T>, piv: T, keep: bool) Seq<T>
    decreases s.len()
{
    if s.len() == 0 {
        return Seq::<T>::empty();
    }
    let rest = seq_filter_pred::<T, P>(s.skip(1), piv, keep);
    if P::holds(&s[0], &piv) == keep {
        return Seq::<T>::empty().push(s[0]).concat(rest);
    }
    return rest;
}

lemma seq_filter_pred_empty<T, P: SortPivotPred<T>>(piv: T, keep: bool)
    ensures seq_filter_pred::<T, P>(Seq::<T>::empty(), piv, keep) == Seq::<T>::empty()
{}

lemma seq_filter_pred_concat<T, P: SortPivotPred<T>>(a: Seq<T>, b: Seq<T>, piv: T, keep: bool)
    ensures seq_filter_pred::<T, P>(a.concat(b), piv, keep) == seq_filter_pred::<T, P>(a, piv, keep).concat(
        seq_filter_pred::<T, P>(b, piv, keep),
    )
    decreases a.len()
{
    if a.len() == 0 {
        assert a.concat(b) == b by {};
    } else {
        assert a.concat(b).skip(1) == a.skip(1).concat(b) && a.concat(b)[0] == a[0] by {};
        seq_filter_pred_concat::<T, P>(a.skip(1), b, piv, keep);
        let ra = seq_filter_pred::<T, P>(a.skip(1), piv, keep);
        let rb = seq_filter_pred::<T, P>(b, piv, keep);
        if P::holds(&a[0], &piv) == keep {
            let one = Seq::<T>::empty().push(a[0]);
            assert one.concat(ra.concat(rb)) == one.concat(ra).concat(rb) by {};
        }
    }
}

lemma seq_filter_pred_push<T, P: SortPivotPred<T>>(a: Seq<T>, x: T, piv: T, keep: bool)
    ensures seq_filter_pred::<T, P>(a.push(x), piv, keep) == if P::holds(&x, &piv) == keep {
        seq_filter_pred::<T, P>(a, piv, keep).push(x)
    } else {
        seq_filter_pred::<T, P>(a, piv, keep)
    }
{
    let one = Seq::<T>::empty().push(x);
    assert a.push(x) == a.concat(one) && one[0] == x && one.skip(1) == Seq::<T>::empty() by {};
    seq_filter_pred_empty::<T, P>(piv, keep);
    seq_filter_pred_concat::<T, P>(a, one, piv, keep);
    if P::holds(&x, &piv) == keep {
        assert seq_filter_pred::<T, P>(one, piv, keep) == one && seq_filter_pred::<T, P>(a, piv, keep).concat(one) == seq_filter_pred::<
            T,
            P
        >(a, piv, keep).push(x) by {};
    } else {
        assert seq_filter_pred::<T, P>(one, piv, keep) == Seq::<T>::empty() && seq_filter_pred::<T, P>(a, piv, keep).concat(
            Seq::<T>::empty(),
        ) == seq_filter_pred::<T, P>(a, piv, keep) by {};
    }
}

lemma seq_filter_pred_all<T, P: SortPivotPred<T>>(s: Seq<T>, piv: T, keep: bool)
    ensures forall i in 0..seq_filter_pred::<T, P>(s, piv, keep).len() as int {
        P::holds(&seq_filter_pred::<T, P>(s, piv, keep)[i], &piv) == keep
    }
    decreases s.len()
{
    if s.len() > 0 {
        seq_filter_pred_all::<T, P>(s.skip(1), piv, keep);
    }
}

lemma seq_filter_pred_perm<T, P: SortPivotPred<T>>(s: Seq<T>, piv: T)
    ensures seq_perm(seq_filter_pred::<T, P>(s, piv, true).concat(seq_filter_pred::<T, P>(s, piv, false)), s)
    decreases s.len()
{
    if s.len() == 0 {
        seq_perm_refl(s);
    } else {
        let rest = s.skip(1);
        let one = Seq::<T>::empty().push(s[0]);
        assert s == one.concat(rest) by {};
        seq_filter_pred_perm::<T, P>(rest, piv);
        let rt = seq_filter_pred::<T, P>(rest, piv, true);
        let rf = seq_filter_pred::<T, P>(rest, piv, false);
        seq_perm_refl(one);
        seq_perm_concat(one, rt.concat(rf), one, rest);
        if P::holds(&s[0], &piv) {
            assert one.concat(rt).concat(rf) == one.concat(rt.concat(rf)) by {};
        } else {
            seq_perm_rotate(one, rt);
            seq_perm_sym(one.concat(rt), rt.concat(one));
            seq_perm_refl(rf);
            seq_perm_concat(rt.concat(one), rf, one.concat(rt), rf);

            assert rt.concat(one.concat(rf)) == rt.concat(one).concat(rf) && one.concat(rt).concat(rf) == one.concat(
                rt.concat(rf),
            ) by {};
            seq_perm_trans(rt.concat(one.concat(rf)), one.concat(rt.concat(rf)), s);
        }
    }
}

lemma seq_filter_pred_below_x<T, L: SortLess<T>>(less: L, s: Seq<T>, piv: T, x: T)
    requires L::ordered()
    ensures L::lt_spec(&x, &piv) ==> seq_filter_less::<T, L>(seq_filter_pred::<T, BelowLess<T, L>>(s, piv, true), x) == seq_filter_less::<
        T,
        L
    >(s, x) && seq_filter_less::<T, L>(seq_filter_pred::<T, BelowLess<T, L>>(s, piv, false), x) == Seq::<T>::empty()
    ensures !L::lt_spec(&x, &piv) ==> seq_filter_less::<T, L>(seq_filter_pred::<T, BelowLess<T, L>>(s, piv, true), x) == Seq::<
        T
    >::empty() && seq_filter_less::<T, L>(seq_filter_pred::<T, BelowLess<T, L>>(s, piv, false), x) == seq_filter_less::<
        T,
        L
    >(s, x)
    decreases s.len()
{
    if s.len() > 0 {
        seq_filter_pred_below_x::<T, L>(less, s.skip(1), piv, x);
        let ft = seq_filter_pred::<T, BelowLess<T, L>>(s.skip(1), piv, true);
        let ff = seq_filter_pred::<T, BelowLess<T, L>>(s.skip(1), piv, false);
        let one = Seq::<T>::empty().push(s[0]);
        if less_equiv::<T, L>(&s[0], &x) {
            if L::lt_spec(&x, &piv) && !L::lt_spec(&s[0], &piv) {
                less.lt_neg_trans(&x, &s[0], &piv);
            }
            if !L::lt_spec(&x, &piv) && L::lt_spec(&s[0], &piv) {
                less.lt_neg_trans(&s[0], &x, &piv);
            }
        }
        if L::lt_spec(&s[0], &piv) {
            seq_filter_less_concat::<T, L>(one, ft, x);
            seq_filter_less_head::<T, L>(one, x);
            seq_filter_less_head::<T, L>(s, x);
            assert one[0] == s[0] && one.skip(1) == Seq::<T>::empty() by {};
        } else {
            seq_filter_less_concat::<T, L>(one, ff, x);
            seq_filter_less_head::<T, L>(one, x);
            seq_filter_less_head::<T, L>(s, x);
            assert one[0] == s[0] && one.skip(1) == Seq::<T>::empty() by {};
        }
    }
}

lemma seq_filter_pred_below_stable<T, L: SortLess<T>>(less: L, s: Seq<T>, piv: T)
    requires L::ordered()
    ensures seq_stable_less::<T, L>(
        seq_filter_pred::<T, BelowLess<T, L>>(s, piv, true).concat(seq_filter_pred::<T, BelowLess<T, L>>(s, piv, false)),
        s,
    )
{
    let ft = seq_filter_pred::<T, BelowLess<T, L>>(s, piv, true);
    let ff = seq_filter_pred::<T, BelowLess<T, L>>(s, piv, false);
    seq_filter_pred_perm::<T, BelowLess<T, L>>(s, piv);
    let n = s.len() as int;
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n
        invariant forall q in 0..i { seq_filter_less::<T, L>(ft.concat(ff), s[q]) == seq_filter_less::<T, L>(s, s[q]) }
        decreases n - i
    {
        seq_filter_less_concat::<T, L>(ft, ff, s[i]);
        seq_filter_pred_below_x::<T, L>(less, s, piv, s[i]);
        i += 1;
    }
}

lemma seq_filter_pred_upto_x<T, L: SortLess<T>>(less: L, s: Seq<T>, piv: T, x: T)
    requires L::ordered()
    ensures !L::lt_spec(&piv, &x) ==> seq_filter_less::<T, L>(seq_filter_pred::<T, UpToLess<T, L>>(s, piv, true), x) == seq_filter_less::<
        T,
        L
    >(s, x) && seq_filter_less::<T, L>(seq_filter_pred::<T, UpToLess<T, L>>(s, piv, false), x) == Seq::<T>::empty()
    ensures L::lt_spec(&piv, &x) ==> seq_filter_less::<T, L>(seq_filter_pred::<T, UpToLess<T, L>>(s, piv, true), x) == Seq::<
        T
    >::empty() && seq_filter_less::<T, L>(seq_filter_pred::<T, UpToLess<T, L>>(s, piv, false), x) == seq_filter_less::<
        T,
        L
    >(s, x)
    decreases s.len()
{
    if s.len() > 0 {
        seq_filter_pred_upto_x::<T, L>(less, s.skip(1), piv, x);
        let ft = seq_filter_pred::<T, UpToLess<T, L>>(s.skip(1), piv, true);
        let ff = seq_filter_pred::<T, UpToLess<T, L>>(s.skip(1), piv, false);
        let one = Seq::<T>::empty().push(s[0]);
        if less_equiv::<T, L>(&s[0], &x) {
            if !L::lt_spec(&piv, &x) && L::lt_spec(&piv, &s[0]) {
                less.lt_neg_trans(&piv, &x, &s[0]);
            }
            if L::lt_spec(&piv, &x) && !L::lt_spec(&piv, &s[0]) {
                less.lt_neg_trans(&piv, &s[0], &x);
            }
        }
        if !L::lt_spec(&piv, &s[0]) {
            seq_filter_less_concat::<T, L>(one, ft, x);
            seq_filter_less_head::<T, L>(one, x);
            seq_filter_less_head::<T, L>(s, x);
            assert one[0] == s[0] && one.skip(1) == Seq::<T>::empty() by {};
        } else {
            seq_filter_less_concat::<T, L>(one, ff, x);
            seq_filter_less_head::<T, L>(one, x);
            seq_filter_less_head::<T, L>(s, x);
            assert one[0] == s[0] && one.skip(1) == Seq::<T>::empty() by {};
        }
    }
}

lemma seq_filter_pred_upto_stable<T, L: SortLess<T>>(less: L, s: Seq<T>, piv: T)
    requires L::ordered()
    ensures seq_stable_less::<T, L>(
        seq_filter_pred::<T, UpToLess<T, L>>(s, piv, true).concat(seq_filter_pred::<T, UpToLess<T, L>>(s, piv, false)),
        s,
    )
{
    let ft = seq_filter_pred::<T, UpToLess<T, L>>(s, piv, true);
    let ff = seq_filter_pred::<T, UpToLess<T, L>>(s, piv, false);
    seq_filter_pred_perm::<T, UpToLess<T, L>>(s, piv);
    let n = s.len() as int;
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n
        invariant forall q in 0..i { seq_filter_less::<T, L>(ft.concat(ff), s[q]) == seq_filter_less::<T, L>(s, s[q]) }
        decreases n - i
    {
        seq_filter_less_concat::<T, L>(ft, ff, s[i]);
        seq_filter_pred_upto_x::<T, L>(less, s, piv, s[i]);
        i += 1;
    }
}

lemma part_base_step_perm<T>(vl: Seq<T>, br: Seq<T>, tail: Seq<T>, go: bool)
    requires tail.len() > 0
    ensures go ==> seq_perm(vl.push(tail[0]).concat(br).concat(tail.skip(1)), vl.concat(br).concat(tail))
    ensures !go ==> vl.concat(br.push(tail[0])).concat(tail.skip(1)) == vl.concat(br).concat(tail)
{
    let one = Seq::<T>::empty().push(tail[0]);
    assert tail == one.concat(tail.skip(1)) by {};
    if go {
        assert vl.push(tail[0]).concat(br).concat(tail.skip(1)) == vl.concat(one.concat(br)).concat(tail.skip(1)) by {};
        assert vl.concat(br).concat(tail) == vl.concat(br.concat(one)).concat(tail.skip(1)) by {};
        seq_perm_rotate(br, one);
        seq_perm_sym(br.concat(one), one.concat(br));
        seq_perm_refl(vl);
        seq_perm_refl(tail.skip(1));
        seq_perm_concat(vl, one.concat(br), vl, br.concat(one));
        seq_perm_concat(vl.concat(one.concat(br)), tail.skip(1), vl.concat(br.concat(one)), tail.skip(1));
    } else {
        assert br.push(tail[0]).concat(tail.skip(1)) == br.concat(tail) by {};
    }
}

lemma part_base_step_subranges<T>(
    s0: Seq<T>,
    v0: Seq<T>,
    v1: Seq<T>,
    b0: Seq<T>,
    b1: Seq<T>,
    lo: int,
    hi: int,
    i: int,
    m: int,
    go: bool,
)
    requires 0 <= lo && lo <= hi && hi <= s0.len() && 0 <= m && m <= i && i < hi - lo && hi - lo <= b0.len()
    requires v0.len() == s0.len() && v1.len() == s0.len() && b1.len() == b0.len()
    requires v0[lo + i] == s0[lo + i] && b1 == b0.update(i - m, v0[lo + i]) && v1 == v0.update(lo + m, b1[i - m])
    ensures go ==> v1.subrange(lo, lo + m + 1) == v0.subrange(lo, lo + m).push(s0[lo + i]) && b1.subrange(0, i - m) == b0.subrange(
        0,
        i - m,
    )
    ensures !go ==> v1.subrange(lo, lo + m) == v0.subrange(lo, lo + m) && b1.subrange(0, i + 1 - m) == b0.subrange(
        0,
        i - m,
    ).push(s0[lo + i])
{
    assert b1[i - m] == s0[lo + i] by {};
    if go {
        let lhs = v1.subrange(lo, lo + m + 1);
        let rhs = v0.subrange(lo, lo + m).push(s0[lo + i]);
        assert lhs.len() == m + 1 && rhs.len() == m + 1 && forall q in 0..m + 1 { lhs[q] == rhs[q] } by {};

        assert b1.subrange(0, i - m).len() == i - m && b0.subrange(0, i - m).len() == i - m && forall q in 0..i - m {
            b1.subrange(0, i - m)[q] == b0.subrange(0, i - m)[q]
        } by {};
    } else {
        assert v1.subrange(lo, lo + m).len() == m && v0.subrange(lo, lo + m).len() == m && forall q in 0..m {
            v1.subrange(lo, lo + m)[q] == v0.subrange(lo, lo + m)[q]
        } by {};
        let lhs = b1.subrange(0, i + 1 - m);
        let rhs = b0.subrange(0, i - m).push(s0[lo + i]);
        assert lhs.len() == i + 1 - m && rhs.len() == i + 1 - m && forall q in 0..i + 1 - m { lhs[q] == rhs[q] } by {};
    }
}

@opaque
spec fn part_split<T, P: SortPivotPred<T>>(v: Seq<T>, s0: Seq<T>, pv: Seq<T>, lo: int, r: int, hi: int) bool
    requires 0 <= lo && lo <= r && r <= hi && hi <= s0.len() && v.len() == s0.len() && pv.len() >= 1
{
    return v.subrange(lo, r) == seq_filter_pred::<T, P>(s0.subrange(lo, hi), pv[0], true) && v.subrange(r, hi) == seq_filter_pred::<
        T,
        P
    >(s0.subrange(lo, hi), pv[0], false);
}

@opaque
spec fn part_base_perm<T>(v: Seq<T>, buf: Seq<T>, s0: Seq<T>, lo: int, hi: int, i: int, m: int) bool
    requires 0 <= lo && lo <= hi && hi <= s0.len() && 0 <= m && m <= i && i <= hi - lo && hi - lo <= buf.len() && v.len() == s0.len()
{
    return seq_perm(
        v.subrange(lo, lo + m).concat(buf.subrange(0, i - m)).concat(s0.subrange(lo + i, hi)),
        s0.subrange(lo, hi),
    );
}

@opaque
spec fn part_base_inv<T, P: SortPivotPred<T>>(
    v: Seq<T>,
    buf: Seq<T>,
    s0: Seq<T>,
    pv: Seq<T>,
    lo: int,
    hi: int,
    i: int,
    m: int,
) bool
    requires 0 <= lo && lo <= hi && hi <= s0.len() && 0 <= m && m <= i && i <= hi - lo && hi - lo <= buf.len() && v.len() == s0.len() && pv.len() >= 1
{
    return v.subrange(lo, lo + m) == seq_filter_pred::<T, P>(s0.subrange(lo, lo + i), pv[0], true) && buf.subrange(
        0,
        i - m,
    ) == seq_filter_pred::<T, P>(s0.subrange(lo, lo + i), pv[0], false);
}

lemma part_base_init<T, P: SortPivotPred<T>>(s0: Seq<T>, buf: Seq<T>, pv: Seq<T>, lo: int, hi: int)
    requires 0 <= lo && lo <= hi && hi <= s0.len() && hi - lo <= buf.len() && pv.len() >= 1
    ensures part_base_perm(s0, buf, s0, lo, hi, 0, 0)
    ensures part_base_inv::<T, P>(s0, buf, s0, pv, lo, hi, 0, 0)
{
    seq_filter_pred_empty::<T, P>(pv[0], true);
    seq_filter_pred_empty::<T, P>(pv[0], false);
    assert s0.subrange(lo, lo) == Seq::<T>::empty() && buf.subrange(0, 0) == Seq::<T>::empty() by {};
    assert Seq::<T>::empty().concat(Seq::<T>::empty()).concat(s0.subrange(lo, hi)) == s0.subrange(lo, hi) by {};
    seq_perm_refl(s0.subrange(lo, hi));
}

lemma part_base_step_perm_state<T>(
    s0: Seq<T>,
    v0: Seq<T>,
    v1: Seq<T>,
    b0: Seq<T>,
    b1: Seq<T>,
    lo: int,
    hi: int,
    i: int,
    m: int,
    go: bool,
)
    requires 0 <= lo && lo <= hi && hi <= s0.len() && 0 <= m && m <= i && i < hi - lo && hi - lo <= b0.len()
    requires v0.len() == s0.len() && v1.len() == s0.len() && b1.len() == b0.len()
    requires v0[lo + i] == s0[lo + i] && b1 == b0.update(i - m, v0[lo + i]) && v1 == v0.update(lo + m, b1[i - m])
    requires part_base_perm(v0, b0, s0, lo, hi, i, m)
    ensures part_base_perm(
        v1,
        b1,
        s0,
        lo,
        hi,
        i + 1,
        m + if go {
            1
        } else {
            0
        },
    )
{
    part_base_step_subranges(s0, v0, v1, b0, b1, lo, hi, i, m, go);
    let vl = v0.subrange(lo, lo + m);
    let br = b0.subrange(0, i - m);
    let tail = s0.subrange(lo + i, hi);
    assert tail[0] == s0[lo + i] && tail.skip(1) == s0.subrange(lo + i + 1, hi) by {};
    part_base_step_perm(vl, br, tail, go);
    if go {
        seq_perm_trans(
            vl.push(tail[0]).concat(br).concat(tail.skip(1)),
            vl.concat(br).concat(tail),
            s0.subrange(lo, hi),
        );
    }
}

lemma part_base_step_inv_state<T, P: SortPivotPred<T>>(
    s0: Seq<T>,
    v0: Seq<T>,
    v1: Seq<T>,
    b0: Seq<T>,
    b1: Seq<T>,
    pv: Seq<T>,
    lo: int,
    hi: int,
    i: int,
    m: int,
    go: bool,
)
    requires 0 <= lo && lo <= hi && hi <= s0.len() && 0 <= m && m <= i && i < hi - lo && hi - lo <= b0.len() && pv.len() >= 1
    requires v0.len() == s0.len() && v1.len() == s0.len() && b1.len() == b0.len()
    requires v0[lo + i] == s0[lo + i] && b1 == b0.update(i - m, v0[lo + i]) && v1 == v0.update(lo + m, b1[i - m])
    requires go == P::holds(&s0[lo + i], &pv[0]) && part_base_inv::<T, P>(v0, b0, s0, pv, lo, hi, i, m)
    ensures part_base_inv::<T, P>(
        v1,
        b1,
        s0,
        pv,
        lo,
        hi,
        i + 1,
        m + if go {
            1
        } else {
            0
        },
    )
{
    part_base_step_subranges(s0, v0, v1, b0, b1, lo, hi, i, m, go);
    assert s0.subrange(lo, lo + i + 1) == s0.subrange(lo, lo + i).push(s0[lo + i]) by {};
    seq_filter_pred_push::<T, P>(s0.subrange(lo, lo + i), s0[lo + i], pv[0], true);
    seq_filter_pred_push::<T, P>(s0.subrange(lo, lo + i), s0[lo + i], pv[0], false);
}

lemma part_base_step_cf<T, P: SortPivotPred<T>>(
    s0: Seq<T>,
    v0: Seq<T>,
    v1: Seq<T>,
    b0: Seq<T>,
    b1: Seq<T>,
    pv: Seq<T>,
    lo: int,
    hi: int,
    i: int,
    m: int,
    go: bool,
)
    requires 0 <= lo && lo <= hi && hi <= s0.len() && 0 <= m && m <= i && i < hi - lo && hi - lo <= b0.len() && pv.len() >= 1
    requires v0.len() == s0.len() && v1.len() == s0.len() && b1.len() == b0.len()
    requires cell_free::<T>() ==> seq_eq_outside(v0, s0, lo, hi)
    requires cell_free::<T>() ==> forall q in lo + i..hi { v0[q] == s0[q] }
    requires cell_free::<T>() ==> b1 == b0.update(i - m, v0[lo + i]) && v1 == v0.update(lo + m, b1[i - m])
    requires cell_free::<T>() ==> part_base_perm(v0, b0, s0, lo, hi, i, m)
    requires cell_free::<T>() && P::pure() ==> go == P::holds(&s0[lo + i], &pv[0]) && part_base_inv::<T, P>(
        v0,
        b0,
        s0,
        pv,
        lo,
        hi,
        i,
        m,
    )
    ensures cell_free::<T>() ==> seq_eq_outside(v1, s0, lo, hi) && forall q in lo + i + 1..hi { v1[q] == s0[q] }
    ensures cell_free::<T>() ==> part_base_perm(
        v1,
        b1,
        s0,
        lo,
        hi,
        i + 1,
        m + if go {
            1
        } else {
            0
        },
    )
    ensures cell_free::<T>() && P::pure() ==> part_base_inv::<T, P>(
        v1,
        b1,
        s0,
        pv,
        lo,
        hi,
        i + 1,
        m + if go {
            1
        } else {
            0
        },
    )
{
    if cell_free::<T>() {
        seq_eq_outside_update(v0, s0, lo, hi, lo + m, b1[i - m]);
        part_base_step_perm_state(s0, v0, v1, b0, b1, lo, hi, i, m, go);
        if P::pure() {
            part_base_step_inv_state::<T, P>(s0, v0, v1, b0, b1, pv, lo, hi, i, m, go);
        }
    }
}

lemma part_base_finish_perm<T>(s0: Seq<T>, v_mid: Seq<T>, b_fin: Seq<T>, v_fin: Seq<T>, lo: int, hi: int, m: int)
    requires 0 <= lo && lo <= hi && hi <= s0.len() && 0 <= m && m <= hi - lo && hi - lo <= b_fin.len()
    requires v_mid.len() == s0.len() && v_fin.len() == s0.len()
    requires seq_eq_outside(v_mid, s0, lo, hi) && part_base_perm(v_mid, b_fin, s0, lo, hi, hi - lo, m)
    requires forall k in 0..lo + m { v_fin[k] == v_mid[k] } && forall k in lo + m..hi {
        v_fin[k] == b_fin[k - (lo + m)]
    } && forall k in hi..s0.len() as int { v_fin[k] == v_mid[k] }
    ensures seq_eq_outside(v_fin, s0, lo, hi) && seq_perm(v_fin, s0)
{
    assert seq_eq_outside(v_fin, v_mid, lo, hi) by {};
    seq_eq_outside_trans(v_fin, v_mid, s0, lo, hi);
    let vl = v_mid.subrange(lo, lo + m);
    let br = b_fin.subrange(0, hi - lo - m);
    assert v_fin.subrange(lo, lo + m) == vl && v_fin.subrange(lo + m, hi) == br by {};
    assert v_fin.subrange(lo, hi) == vl.concat(br) && vl.concat(br).concat(s0.subrange(hi, hi)) == vl.concat(br) by {};
    let mut k: int = 0;
    while k < lo
        invariant 0 <= k && k <= lo && forall q in 0..k { v_fin.take(lo)[q] == s0.take(lo)[q] }
        decreases lo - k
    {
        seq_eq_outside_at(v_fin, s0, lo, hi, k);
        k += 1;
    }
    assert v_fin.take(lo) == s0.take(lo) by {};
    let tail = s0.len() - hi;
    let mut j: int = 0;
    while j < tail
        invariant 0 <= j && j <= tail && forall q in 0..j { v_fin.skip(hi)[q] == s0.skip(hi)[q] }
        decreases tail - j
    {
        seq_eq_outside_at(v_fin, s0, lo, hi, hi + j);
        j += 1;
    }
    assert v_fin.skip(hi) == s0.skip(hi) by {};
    seq_perm_sub(v_fin, s0, lo, hi);
}

lemma part_base_finish_split<T, P: SortPivotPred<T>>(
    s0: Seq<T>,
    v_mid: Seq<T>,
    b_fin: Seq<T>,
    v_fin: Seq<T>,
    pv: Seq<T>,
    lo: int,
    hi: int,
    m: int,
)
    requires 0 <= lo && lo <= hi && hi <= s0.len() && 0 <= m && m <= hi - lo && hi - lo <= b_fin.len() && pv.len() >= 1
    requires v_mid.len() == s0.len() && v_fin.len() == s0.len()
    requires part_base_inv::<T, P>(v_mid, b_fin, s0, pv, lo, hi, hi - lo, m)
    requires forall k in 0..lo + m { v_fin[k] == v_mid[k] } && forall k in lo + m..hi {
        v_fin[k] == b_fin[k - (lo + m)]
    }
    ensures part_split::<T, P>(v_fin, s0, pv, lo, lo + m, hi)
{
    assert v_fin.subrange(lo, lo + m) == v_mid.subrange(lo, lo + m) && v_fin.subrange(lo + m, hi) == b_fin.subrange(
        0,
        hi - lo - m,
    ) by {};
}

lemma part_base_finish_cf<T, P: SortPivotPred<T>>(
    s0: Seq<T>,
    v_mid: Seq<T>,
    b_fin: Seq<T>,
    v_fin: Seq<T>,
    pv: Seq<T>,
    lo: int,
    hi: int,
    m: int,
)
    requires 0 <= lo && lo <= hi && hi <= s0.len() && 0 <= m && m <= hi - lo && hi - lo <= b_fin.len() && pv.len() >= 1
    requires v_mid.len() == s0.len() && v_fin.len() == s0.len()
    requires cell_free::<T>() ==> seq_eq_outside(v_mid, s0, lo, hi)
    requires cell_free::<T>() ==> forall k in 0..lo + m { v_fin[k] == v_mid[k] } && forall k in lo + m..hi {
        v_fin[k] == b_fin[k - (lo + m)]
    } && forall k in hi..s0.len() as int { v_fin[k] == v_mid[k] }
    requires cell_free::<T>() ==> part_base_perm(v_mid, b_fin, s0, lo, hi, hi - lo, m)
    requires cell_free::<T>() && P::pure() ==> part_base_inv::<T, P>(v_mid, b_fin, s0, pv, lo, hi, hi - lo, m)
    ensures cell_free::<T>() ==> seq_eq_outside(v_fin, s0, lo, hi) && seq_perm(v_fin, s0)
    ensures cell_free::<T>() && P::pure() ==> part_split::<T, P>(v_fin, s0, pv, lo, lo + m, hi)
{
    if cell_free::<T>() {
        part_base_finish_perm(s0, v_mid, b_fin, v_fin, lo, hi, m);
        if P::pure() {
            part_base_finish_split::<T, P>(s0, v_mid, b_fin, v_fin, pv, lo, hi, m);
        }
    }
}

lemma part_join_lhs1<T>(s1: Seq<T>, s2: Seq<T>, s3: Seq<T>, lo: int, l: int, h: int, r: int, hi: int)
    requires 0 <= lo && lo <= l && l <= h && h <= r && r <= hi && hi <= s1.len() && s2.len() == s1.len() && s3.len() == s1.len()
    requires forall q in lo..h { s2[q] == s1[q] }
    requires s3.take(l) == s2.take(l) && s3.subrange(l, r) == s2.subrange(l, r).skip(h - l).concat(
        s2.subrange(l, r).take(h - l),
    )
    ensures s3.subrange(lo, l + (r - h)) == s1.subrange(lo, l).concat(s2.subrange(h, r))
{
    let m = l + (r - h);
    let a1 = s1.subrange(lo, l);
    let a2 = s2.subrange(h, r);
    assert s2.subrange(l, r).skip(h - l) == a2 by {};
    let lhs1 = s3.subrange(lo, m);
    let rhs1 = a1.concat(a2);
    let mut i1: int = 0;
    while i1 < m - lo
        invariant 0 <= i1 && i1 <= m - lo && forall q in 0..i1 { lhs1[q] == rhs1[q] }
        decreases m - lo - i1
    {
        if lo + i1 < l {
            assert lhs1[i1] == s3.take(l)[lo + i1] && s2.take(l)[lo + i1] == s2[lo + i1] && rhs1[i1] == s1[lo + i1] by {};
        } else {
            let off = lo + i1 - l;
            assert lhs1[i1] == s3.subrange(l, r)[off] && rhs1[i1] == a2[off] by {};
        }
        i1 += 1;
    }
    assert lhs1.len() == m - lo && rhs1.len() == m - lo by {};
}

lemma part_join_lhs2<T>(s1: Seq<T>, s2: Seq<T>, s3: Seq<T>, lo: int, l: int, h: int, r: int, hi: int)
    requires 0 <= lo && lo <= l && l <= h && h <= r && r <= hi && hi <= s1.len() && s2.len() == s1.len() && s3.len() == s1.len()
    requires forall q in lo..h { s2[q] == s1[q] }
    requires s3.skip(r) == s2.skip(r) && s3.subrange(l, r) == s2.subrange(l, r).skip(h - l).concat(
        s2.subrange(l, r).take(h - l),
    )
    ensures s3.subrange(l + (r - h), hi) == s1.subrange(l, h).concat(s2.subrange(r, hi))
{
    let m = l + (r - h);
    let b1 = s1.subrange(l, h);
    let b2 = s2.subrange(r, hi);
    assert s2.subrange(l, r).take(h - l) == b1 by {};
    let lhs2 = s3.subrange(m, hi);
    let rhs2 = b1.concat(b2);
    let mut i2: int = 0;
    while i2 < hi - m
        invariant 0 <= i2 && i2 <= hi - m && forall q in 0..i2 { lhs2[q] == rhs2[q] }
        decreases hi - m - i2
    {
        if m + i2 < r {
            let off = m + i2 - l;
            assert lhs2[i2] == s3.subrange(l, r)[off] && off == r - h + i2 && rhs2[i2] == b1[i2] by {};
        } else {
            let off = m + i2 - r;
            assert lhs2[i2] == s3.skip(r)[off] && s2.skip(r)[off] == s2[r + off] && rhs2[i2] == b2[off] by {};
        }
        i2 += 1;
    }
    assert lhs2.len() == hi - m && rhs2.len() == hi - m by {};
}

lemma part_join_subranges<T>(s0: Seq<T>, s1: Seq<T>, s2: Seq<T>, s3: Seq<T>, lo: int, l: int, h: int, r: int, hi: int)
    requires 0 <= lo && lo <= l && l <= h && h <= r && r <= hi && hi <= s0.len()
    requires s1.len() == s0.len() && s2.len() == s0.len() && s3.len() == s0.len()
    requires seq_eq_outside(s1, s0, lo, h) && seq_eq_outside(s2, s1, h, hi)
    requires s3.take(l) == s2.take(l) && s3.skip(r) == s2.skip(r)
    requires s3.subrange(l, r) == s2.subrange(l, r).skip(h - l).concat(s2.subrange(l, r).take(h - l))
    ensures s1.subrange(h, hi) == s0.subrange(h, hi)
    ensures s3.subrange(lo, l + (r - h)) == s1.subrange(lo, l).concat(s2.subrange(h, r))
    ensures s3.subrange(l + (r - h), hi) == s1.subrange(l, h).concat(s2.subrange(r, hi))
{
    let mut k = h;
    while k < hi
        invariant h <= k && k <= hi && forall q in h..k { s1[q] == s0[q] }
        decreases hi - k
    {
        seq_eq_outside_at(s1, s0, lo, h, k);
        k += 1;
    }
    assert s1.subrange(h, hi) == s0.subrange(h, hi) by {};
    let mut j = lo;
    while j < h
        invariant lo <= j && j <= h && forall q in lo..j { s2[q] == s1[q] }
        decreases h - j
    {
        seq_eq_outside_at(s2, s1, h, hi, j);
        j += 1;
    }
    part_join_lhs1(s1, s2, s3, lo, l, h, r, hi);
    part_join_lhs2(s1, s2, s3, lo, l, h, r, hi);
}

lemma part_join_split<T, P: SortPivotPred<T>>(
    s0: Seq<T>,
    s1: Seq<T>,
    s2: Seq<T>,
    s3: Seq<T>,
    pv: Seq<T>,
    lo: int,
    l: int,
    h: int,
    r: int,
    hi: int,
)
    requires 0 <= lo && lo <= l && l <= h && h <= r && r <= hi && hi <= s0.len() && pv.len() >= 1
    requires s1.len() == s0.len() && s2.len() == s0.len() && s3.len() == s0.len()
    requires s1.subrange(h, hi) == s0.subrange(h, hi)
    requires s3.subrange(lo, l + (r - h)) == s1.subrange(lo, l).concat(s2.subrange(h, r))
    requires s3.subrange(l + (r - h), hi) == s1.subrange(l, h).concat(s2.subrange(r, hi))
    requires part_split::<T, P>(s1, s0, pv, lo, l, h) && part_split::<T, P>(s2, s1, pv, h, r, hi)
    ensures part_split::<T, P>(s3, s0, pv, lo, l + (r - h), hi)
{
    assert s0.subrange(lo, hi) == s0.subrange(lo, h).concat(s0.subrange(h, hi)) by {};
    seq_filter_pred_concat::<T, P>(s0.subrange(lo, h), s0.subrange(h, hi), pv[0], true);
    seq_filter_pred_concat::<T, P>(s0.subrange(lo, h), s0.subrange(h, hi), pv[0], false);
}

lemma part_join_cf<T, P: SortPivotPred<T>>(
    s0: Seq<T>,
    s1: Seq<T>,
    s2: Seq<T>,
    s3: Seq<T>,
    pv: Seq<T>,
    lo: int,
    l: int,
    h: int,
    r: int,
    hi: int,
)
    requires 0 <= lo && lo <= l && l <= h && h <= r && r <= hi && hi <= s0.len() && pv.len() >= 1
    requires s1.len() == s0.len() && s2.len() == s0.len() && s3.len() == s0.len()
    requires cell_free::<T>() ==> seq_eq_outside(s1, s0, lo, h) && seq_perm(s1, s0)
    requires cell_free::<T>() ==> seq_eq_outside(s2, s1, h, hi) && seq_perm(s2, s1)
    requires cell_free::<T>() ==> s3.take(l) == s2.take(l) && s3.skip(r) == s2.skip(r) && seq_perm(s3, s2)
    requires cell_free::<T>() ==> s3.subrange(l, r) == s2.subrange(l, r).skip(h - l).concat(
        s2.subrange(l, r).take(h - l),
    )
    requires cell_free::<T>() && P::pure() ==> part_split::<T, P>(s1, s0, pv, lo, l, h) && part_split::<T, P>(
        s2,
        s1,
        pv,
        h,
        r,
        hi,
    )
    ensures cell_free::<T>() ==> seq_eq_outside(s3, s0, lo, hi) && seq_perm(s3, s0)
    ensures cell_free::<T>() && P::pure() ==> part_split::<T, P>(s3, s0, pv, lo, l + (r - h), hi)
{
    if cell_free::<T>() {
        seq_perm_trans(s2, s1, s0);
        seq_perm_trans(s3, s2, s0);
        seq_eq_outside_from_take_skip(s3, s2, l, r);
        seq_eq_outside_widen(s1, s0, lo, h, lo, hi);
        seq_eq_outside_widen(s2, s1, h, hi, lo, hi);
        seq_eq_outside_widen(s3, s2, l, r, lo, hi);
        seq_eq_outside_trans(s2, s1, s0, lo, hi);
        seq_eq_outside_trans(s3, s2, s0, lo, hi);
        if P::pure() {
            part_join_subranges(s0, s1, s2, s3, lo, l, h, r, hi);
            part_join_split::<T, P>(s0, s1, s2, s3, pv, lo, l, h, r, hi);
        }
    }
}

@always_inline
fn stable_partition_base<T, P: SortPivotPred<T>>(v: []mut T, lo: usize, hi: usize, piv: []mut T, left: P, buf: []mut T) usize
    requires lo <= hi && hi <= v.len() && hi - lo <= buf.len() && piv.len() >= 1 && sizeof(T) > 0
    ensures |r| lo <= r && r <= hi && v.view().len() == old(v.view()).len() && piv.view().len() == old(piv.view()).len() && buf.view().len() == old(buf.view()).len()
    ensures |r| cell_free::<T>() ==> piv.view() == old(piv.view()) && seq_eq_outside(
        v.view(),
        old(v.view()),
        lo as int,
        hi as int,
    ) && seq_perm(v.view(), old(v.view()))
    ensures |r| cell_free::<T>() && P::pure() ==> part_split::<T, P>(
        v.view(),
        old(v.view()),
        old(piv.view()),
        lo as int,
        r as int,
        hi as int,
    )
    panics if true
{
    ghost let s0 = v.view();
    ghost let p0 = piv.view();
    seq_eq_outside_refl(s0, lo as int, hi as int);
    part_base_init::<T, P>(s0, buf.view(), p0, lo as int, hi as int);
    let mut l: usize = lo;
    let mut r: usize = 0;
    let mut k: usize = lo;
    while k < hi
        invariant lo <= l && l <= k && k <= hi && r == k - l
        invariant v.view().len() == s0.len() && piv.view().len() == p0.len() && buf.view().len() == old(buf.view()).len()
        invariant cell_free::<T>() ==> piv.view() == p0 && seq_eq_outside(v.view(), s0, lo as int, hi as int)
        invariant cell_free::<T>() ==> forall q in k as int..hi as int { v.view()[q] == s0[q] }
        invariant cell_free::<T>() ==> part_base_perm(
            v.view(),
            buf.view(),
            s0,
            lo as int,
            hi as int,
            (k - lo) as int,
            (l - lo) as int,
        )
        invariant cell_free::<T>() && P::pure() ==> part_base_inv::<T, P>(
            v.view(),
            buf.view(),
            s0,
            p0,
            lo as int,
            hi as int,
            (k - lo) as int,
            (l - lo) as int,
        )
        decreases hi as int - k as int
    {
        let go = left.test(&unsafe v.ptr[k], &unsafe piv.ptr[0]);
        ghost let v_pre = v.view();
        ghost let b_pre = buf.view();
        slice_copy_one(buf, r, v, k);
        slice_copy_one(v, l, buf, r);
        part_base_step_cf::<T, P>(
            s0,
            v_pre,
            v.view(),
            b_pre,
            buf.view(),
            p0,
            lo as int,
            hi as int,
            (k - lo) as int,
            (l - lo) as int,
            go,
        );
        l = l.wrapping_add(go as usize);
        r = r.wrapping_add((!go) as usize);
        k = k.wrapping_add(1);
    }
    ghost let v_mid = v.view();
    slice_copy(v, l, buf, 0, r);
    part_base_finish_cf::<T, P>(s0, v_mid, buf.view(), v.view(), p0, lo as int, hi as int, (l - lo) as int);
    return l;
}

fn stable_partition_pivot<T, P: SortPivotPred<T>>(v: []mut T, lo: usize, hi: usize, piv: []mut T, left: P, buf: []mut T) usize
    requires lo <= hi && hi <= v.len() && piv.len() >= 1 && buf.len() >= 1 && sizeof(T) > 0
    ensures |r| lo <= r && r <= hi && v.view().len() == old(v.view()).len() && piv.view().len() == old(piv.view()).len() && buf.view().len() == old(buf.view()).len()
    ensures |r| cell_free::<T>() ==> piv.view() == old(piv.view()) && seq_eq_outside(
        v.view(),
        old(v.view()),
        lo as int,
        hi as int,
    ) && seq_perm(v.view(), old(v.view()))
    ensures |r| cell_free::<T>() && P::pure() ==> part_split::<T, P>(
        v.view(),
        old(v.view()),
        old(piv.view()),
        lo as int,
        r as int,
        hi as int,
    )
    decreases hi as int - lo as int
    panics if true
{
    let n = hi - lo;
    if n > buf.len() {
        ghost let s0 = v.view();
        ghost let p0 = piv.view();
        let h = lo + n / 2;
        let l = stable_partition_pivot(v, lo, h, piv, left, buf);
        ghost let s1 = v.view();
        let r = stable_partition_pivot(v, h, hi, piv, left, buf);
        ghost let s2 = v.view();
        stable_rotate_slice(v, l, r, h - l, buf);
        part_join_cf::<T, P>(s0, s1, s2, v.view(), p0, lo as int, l as int, h as int, r as int, hi as int);
        return l + (r - h);
    }
    return stable_partition_base(v, lo, hi, piv, left, buf);
}

fn stable_pivot<T, L: SortLess<T>>(v: []mut T, lo: usize, hi: usize, piv: []mut T, buf: []mut T, less: L) bool
    requires lo < hi && hi <= v.len() && hi - lo > STABLE_QUICK_MIN && piv.len() >= 1 && buf.len() >= 32 && sizeof(T) > 0
    ensures v.view().len() == old(v.view()).len() && piv.view().len() == old(piv.view()).len() && buf.view().len() == old(buf.view()).len()
    ensures cell_free::<T>() ==> v.view() == old(v.view())
    panics if true
{
    let n = hi - lo;
    let room = buf.len();
    let mut s: usize = 9;
    if n > STABLE_SAMPLE_MIN {
        s = 32;
        while s <= 2048 && s <= room / 2 && s as u64 * s as u64 * s as u64 < n as u64
            invariant 32 <= s && s <= room && s <= n
            decreases room as int - s as int
        {
            s = s * 2;
        }
    }
    let d = n / s;
    arith::div_mod(n as int, s as int);
    for k in 0..s
        invariant v.view().len() == old(v.view()).len() && piv.view().len() == old(piv.view()).len() && buf.view().len() == old(buf.view()).len()
        invariant cell_free::<T>() ==> v.view() == old(v.view())
    {
        arith::mul_le(k as int, s as int - 1, d as int);
        slice_copy_one(buf, k, v, lo + k * d);
    }
    sort_unstable(buf, 0, s, less);
    slice_copy_one(piv, 0, buf, s / 2);
    return s == 9 || less.lt(&unsafe buf.ptr[0], &unsafe buf.ptr[s - 1]);
}

lemma quick_part_below_ord<T, L: SortLess<T>>(
    less: L,
    sb: Seq<T>,
    s1: Seq<T>,
    piv0: T,
    lo: int,
    a: int,
    hi: int,
    has_max: bool,
    mx0: T,
)
    requires L::ordered() && 0 <= lo && lo <= a && a <= hi && hi <= sb.len() && s1.len() == sb.len()
    requires seq_perm(s1.subrange(lo, hi), sb.subrange(lo, hi))
    requires forall q in lo..a { L::lt_spec(&s1[q], &piv0) }
    requires forall q in a..hi { !L::lt_spec(&s1[q], &piv0) }
    requires has_max ==> !L::lt_spec(&piv0, &mx0) && forall q in lo..hi { !L::lt_spec(&mx0, &sb[q]) }
    requires !has_max ==> forall q in lo..hi { !L::lt_spec(&piv0, &sb[q]) }
    ensures seq_sorted_range::<T, L>(s1, a, hi) && range_le::<T, L>(s1, lo, a, a, hi)
{
    let mut k = a;
    while k < hi
        invariant a <= k && k <= hi
        invariant forall q in a..k { !L::lt_spec(&piv0, &s1[q]) && !L::lt_spec(&s1[q], &piv0) }
        decreases hi - k
    {
        seq_perm_sub_has(s1, sb, lo, hi, k);
        if has_max {
            less.lt_neg_trans(&piv0, &mx0, &s1[k]);
        }
        k += 1;
    }
    let mut i = a;
    while i < hi - 1
        invariant a <= i && (hi - 1 < a || i <= hi - 1)
        invariant forall q in a..i { !L::lt_spec(&s1[q + 1], &s1[q]) }
        decreases hi - i
    {
        less.lt_neg_trans(&s1[i + 1], &piv0, &s1[i]);
        i += 1;
    }
    let mut x = lo;
    while x < a
        invariant lo <= x && x <= a
        invariant forall p in lo..x { forall q in a..hi { !L::lt_spec(&s1[q], &s1[p]) } }
        decreases a - x
    {
        let mut y = a;
        while y < hi
            invariant a <= y && y <= hi
            invariant forall q in a..y { !L::lt_spec(&s1[q], &s1[x]) }
            decreases hi - y
        {
            if L::lt_spec(&s1[y], &s1[x]) {
                less.lt_trans(&s1[y], &s1[x], &piv0);
            }
            y += 1;
        }
        x += 1;
    }
}

lemma part_split_below_stable<T, L: SortLess<T>>(less: L, sb: Seq<T>, s1: Seq<T>, pv: Seq<T>, lo: int, a: int, hi: int)
    requires L::ordered() && 0 <= lo && lo <= a && a <= hi && hi <= sb.len() && s1.len() == sb.len() && pv.len() >= 1
    requires seq_eq_outside(s1, sb, lo, hi) && part_split::<T, BelowLess<T, L>>(s1, sb, pv, lo, a, hi)
    ensures seq_stable_less::<T, L>(s1, sb)
{
    let sub = sb.subrange(lo, hi);
    assert s1.subrange(lo, hi) == s1.subrange(lo, a).concat(s1.subrange(a, hi)) by {};
    seq_filter_pred_below_stable::<T, L>(less, sub, pv[0]);
    seq_stable_less_sub::<T, L>(less, s1, sb, lo, hi);
}

lemma part_split_below_bounds<T, L: SortLess<T>>(sb: Seq<T>, s1: Seq<T>, pv: Seq<T>, lo: int, a: int, hi: int)
    requires 0 <= lo && lo <= a && a <= hi && hi <= sb.len() && s1.len() == sb.len() && pv.len() >= 1
    requires part_split::<T, BelowLess<T, L>>(s1, sb, pv, lo, a, hi)
    ensures forall q in lo..a { L::lt_spec(&s1[q], &pv[0]) }
    ensures forall q in a..hi { !L::lt_spec(&s1[q], &pv[0]) }
{
    let sub = sb.subrange(lo, hi);
    seq_filter_pred_all::<T, BelowLess<T, L>>(sub, pv[0], true);
    seq_filter_pred_all::<T, BelowLess<T, L>>(sub, pv[0], false);
    let mut k = lo;
    while k < a
        invariant lo <= k && k <= a && forall q in lo..k { L::lt_spec(&s1[q], &pv[0]) }
        decreases a - k
    {
        assert s1[k] == s1.subrange(lo, a)[k - lo] by {};
        k += 1;
    }
    let mut j = a;
    while j < hi
        invariant a <= j && j <= hi && forall q in a..j { !L::lt_spec(&s1[q], &pv[0]) }
        decreases hi - j
    {
        assert s1[j] == s1.subrange(a, hi)[j - a] by {};
        j += 1;
    }
}

lemma part_split_upto_stable<T, L: SortLess<T>>(less: L, sb: Seq<T>, s1: Seq<T>, pv: Seq<T>, lo: int, a: int, hi: int)
    requires L::ordered() && 0 <= lo && lo <= a && a <= hi && hi <= sb.len() && s1.len() == sb.len() && pv.len() >= 1
    requires seq_eq_outside(s1, sb, lo, hi) && part_split::<T, UpToLess<T, L>>(s1, sb, pv, lo, a, hi)
    ensures seq_stable_less::<T, L>(s1, sb)
{
    let sub = sb.subrange(lo, hi);
    assert s1.subrange(lo, hi) == s1.subrange(lo, a).concat(s1.subrange(a, hi)) by {};
    seq_filter_pred_upto_stable::<T, L>(less, sub, pv[0]);
    seq_stable_less_sub::<T, L>(less, s1, sb, lo, hi);
}

lemma part_split_upto_bounds<T, L: SortLess<T>>(sb: Seq<T>, s1: Seq<T>, pv: Seq<T>, lo: int, a: int, hi: int)
    requires 0 <= lo && lo <= a && a <= hi && hi <= sb.len() && s1.len() == sb.len() && pv.len() >= 1
    requires part_split::<T, UpToLess<T, L>>(s1, sb, pv, lo, a, hi)
    ensures forall q in lo..a { !L::lt_spec(&pv[0], &s1[q]) }
    ensures forall q in a..hi { L::lt_spec(&pv[0], &s1[q]) }
{
    let sub = sb.subrange(lo, hi);
    seq_filter_pred_all::<T, UpToLess<T, L>>(sub, pv[0], true);
    seq_filter_pred_all::<T, UpToLess<T, L>>(sub, pv[0], false);
    let mut k = lo;
    while k < a
        invariant lo <= k && k <= a && forall q in lo..k { !L::lt_spec(&pv[0], &s1[q]) }
        decreases a - k
    {
        assert s1[k] == s1.subrange(lo, a)[k - lo] by {};
        k += 1;
    }
    let mut j = a;
    while j < hi
        invariant a <= j && j <= hi && forall q in a..j { L::lt_spec(&pv[0], &s1[q]) }
        decreases hi - j
    {
        assert s1[j] == s1.subrange(a, hi)[j - a] by {};
        j += 1;
    }
}

lemma quick_part_below_cf<T, L: SortLess<T>>(
    less: L,
    s0: Seq<T>,
    sb: Seq<T>,
    s1: Seq<T>,
    pv: Seq<T>,
    lo: int,
    a: int,
    hi: int,
    hi0: int,
    has_max: bool,
    mv: Seq<T>,
)
    requires 0 <= lo && lo <= a && a <= hi && hi <= hi0 && hi0 <= s0.len() && sb.len() == s0.len() && s1.len() == s0.len() && pv.len() >= 1 && mv.len() >= 1
    requires cell_free::<T>() ==> seq_eq_outside(sb, s0, lo, hi0) && seq_perm(sb, s0)
    requires cell_free::<T>() ==> seq_eq_outside(s1, sb, lo, hi) && seq_perm(s1, sb)
    requires cell_free::<T>() && L::ordered() ==> seq_stable_less::<T, L>(sb, s0) && seq_sorted_range::<T, L>(
        sb,
        hi,
        hi0,
    ) && range_le::<T, L>(sb, lo, hi, hi, hi0)
    requires cell_free::<T>() && L::ordered() ==> part_split::<T, BelowLess<T, L>>(s1, sb, pv, lo, a, hi)
    requires cell_free::<T>() && L::ordered() && has_max ==> !L::lt_spec(&pv[0], &mv[0]) && forall q in lo..hi {
        !L::lt_spec(&mv[0], &sb[q])
    }
    requires cell_free::<T>() && L::ordered() && !has_max ==> forall q in lo..hi { !L::lt_spec(&pv[0], &sb[q]) }
    ensures cell_free::<T>() ==> seq_eq_outside(s1, s0, lo, hi0) && seq_perm(s1, s0)
    ensures cell_free::<T>() && L::ordered() ==> seq_stable_less::<T, L>(s1, s0) && seq_sorted_range::<T, L>(s1, a, hi0) && range_le::<
        T,
        L
    >(s1, lo, a, a, hi0)
{
    if cell_free::<T>() {
        seq_perm_trans(s1, sb, s0);
        seq_eq_outside_widen(s1, sb, lo, hi, lo, hi0);
        seq_eq_outside_trans(s1, sb, s0, lo, hi0);
        if L::ordered() {
            part_split_below_stable::<T, L>(less, sb, s1, pv, lo, a, hi);
            part_split_below_bounds::<T, L>(sb, s1, pv, lo, a, hi);
            seq_stable_less_trans::<T, L>(s1, sb, s0);
            seq_eq_outside_perm_sub(s1, sb, lo, hi);
            quick_part_below_ord::<T, L>(less, sb, s1, pv[0], lo, a, hi, has_max, mv[0]);
            seq_sorted_range_disjoint::<T, L>(s1, sb, lo, hi, hi, hi0);
            range_le_perm_left::<T, L>(s1, sb, lo, hi, lo, hi, hi, hi0);
            range_le_sub::<T, L>(s1, lo, hi, hi, hi0, a, hi, hi, hi0);
            seq_sorted_range_join_le::<T, L>(s1, a, hi, hi0);
            range_le_sub::<T, L>(s1, lo, hi, hi, hi0, lo, a, hi, hi0);
            range_le_join_right::<T, L>(s1, lo, a, a, hi, hi0);
        }
    }
}

lemma quick_part_upto_ord<T, L: SortLess<T>>(less: L, s1: Seq<T>, piv0: T, lo: int, a: int, hi: int)
    requires L::ordered() && 0 <= lo && lo <= a && a <= hi && hi <= s1.len()
    requires forall q in lo..a { !L::lt_spec(&piv0, &s1[q]) }
    requires forall q in a..hi { L::lt_spec(&piv0, &s1[q]) }
    ensures range_le::<T, L>(s1, lo, a, a, hi)
{
    let mut x = lo;
    while x < a
        invariant lo <= x && x <= a
        invariant forall p in lo..x { forall q in a..hi { !L::lt_spec(&s1[q], &s1[p]) } }
        decreases a - x
    {
        let mut y = a;
        while y < hi
            invariant a <= y && y <= hi
            invariant forall q in a..y { !L::lt_spec(&s1[q], &s1[x]) }
            decreases hi - y
        {
            if L::lt_spec(&s1[y], &s1[x]) {
                less.lt_trans(&piv0, &s1[y], &s1[x]);
            }
            y += 1;
        }
        x += 1;
    }
}

lemma quick_part_upto_cf<T, L: SortLess<T>>(
    less: L,
    s0: Seq<T>,
    sb: Seq<T>,
    s1: Seq<T>,
    pv: Seq<T>,
    lo: int,
    a: int,
    hi: int,
    hi0: int,
)
    requires 0 <= lo && lo <= a && a <= hi && hi <= hi0 && hi0 <= s0.len() && sb.len() == s0.len() && s1.len() == s0.len() && pv.len() >= 1
    requires cell_free::<T>() ==> seq_eq_outside(sb, s0, lo, hi0) && seq_perm(sb, s0)
    requires cell_free::<T>() ==> seq_eq_outside(s1, sb, lo, hi) && seq_perm(s1, sb)
    requires cell_free::<T>() && L::ordered() ==> seq_stable_less::<T, L>(sb, s0) && seq_sorted_range::<T, L>(
        sb,
        hi,
        hi0,
    ) && range_le::<T, L>(sb, lo, hi, hi, hi0)
    requires cell_free::<T>() && L::ordered() ==> part_split::<T, UpToLess<T, L>>(s1, sb, pv, lo, a, hi)
    ensures cell_free::<T>() ==> seq_eq_outside(s1, s0, lo, hi0) && seq_perm(s1, s0)
    ensures cell_free::<T>() && L::ordered() ==> seq_stable_less::<T, L>(s1, s0) && seq_sorted_range::<T, L>(
        s1,
        hi,
        hi0,
    ) && range_le::<T, L>(s1, lo, hi, hi, hi0) && range_le::<T, L>(s1, lo, a, a, hi) && forall q in lo..a {
        !L::lt_spec(&pv[0], &s1[q])
    }
{
    if cell_free::<T>() {
        seq_perm_trans(s1, sb, s0);
        seq_eq_outside_widen(s1, sb, lo, hi, lo, hi0);
        seq_eq_outside_trans(s1, sb, s0, lo, hi0);
        if L::ordered() {
            part_split_upto_stable::<T, L>(less, sb, s1, pv, lo, a, hi);
            part_split_upto_bounds::<T, L>(sb, s1, pv, lo, a, hi);
            seq_stable_less_trans::<T, L>(s1, sb, s0);
            seq_sorted_range_disjoint::<T, L>(s1, sb, lo, hi, hi, hi0);
            range_le_perm_left::<T, L>(s1, sb, lo, hi, lo, hi, hi, hi0);
            quick_part_upto_ord::<T, L>(less, s1, pv[0], lo, a, hi);
        }
    }
}

lemma range_le_disjoint<T, L: SortLess<T>>(
    s2: Seq<T>,
    s1: Seq<T>,
    mlo: int,
    mhi: int,
    a0: int,
    a1: int,
    b0: int,
    b1: int,
)
    requires seq_eq_outside(s2, s1, mlo, mhi) && range_le::<T, L>(s1, a0, a1, b0, b1)
    requires (a1 <= mlo || mhi <= a0) && (b1 <= mlo || mhi <= b0)
    ensures range_le::<T, L>(s2, a0, a1, b0, b1)
{
    let mut x = a0;
    while x < a1
        invariant a0 <= x && x <= a1
        invariant forall p in a0..x { forall q in b0..b1 { !L::lt_spec(&s2[q], &s2[p]) } }
        decreases a1 - x
    {
        seq_eq_outside_at(s2, s1, mlo, mhi, x);
        let mut y = b0;
        while y < b1
            invariant b0 <= y && y <= b1 && forall q in b0..y { !L::lt_spec(&s2[q], &s2[x]) }
            decreases b1 - y
        {
            seq_eq_outside_at(s2, s1, mlo, mhi, y);
            y += 1;
        }
        x += 1;
    }
}

lemma quick_join_right_cf<T, L: SortLess<T>>(
    s0: Seq<T>,
    s1: Seq<T>,
    s2: Seq<T>,
    piv0: T,
    lo: int,
    a: int,
    hi: int,
    hi0: int,
)
    requires 0 <= lo && lo <= a && a <= hi && hi <= hi0 && hi0 <= s0.len() && s1.len() == s0.len() && s2.len() == s0.len()
    requires cell_free::<T>() ==> seq_eq_outside(s1, s0, lo, hi0) && seq_perm(s1, s0)
    requires cell_free::<T>() ==> seq_eq_outside(s2, s1, a, hi) && seq_perm(s2, s1)
    requires cell_free::<T>() && L::ordered() ==> seq_stable_less::<T, L>(s1, s0) && seq_stable_less::<T, L>(s2, s1)
    requires cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(s1, hi, hi0) && seq_sorted_range::<T, L>(
        s2,
        a,
        hi,
    )
    requires cell_free::<T>() && L::ordered() ==> range_le::<T, L>(s1, lo, hi, hi, hi0) && range_le::<T, L>(
        s1,
        lo,
        a,
        a,
        hi,
    )
    requires cell_free::<T>() && L::ordered() ==> forall q in lo..a { !L::lt_spec(&piv0, &s1[q]) }
    ensures cell_free::<T>() ==> seq_eq_outside(s2, s0, lo, hi0) && seq_perm(s2, s0)
    ensures cell_free::<T>() && L::ordered() ==> seq_stable_less::<T, L>(s2, s0) && seq_sorted_range::<T, L>(s2, a, hi0) && range_le::<
        T,
        L
    >(s2, lo, a, a, hi0) && forall q in lo..a { !L::lt_spec(&piv0, &s2[q]) }
{
    if cell_free::<T>() {
        seq_perm_trans(s2, s1, s0);
        seq_eq_outside_widen(s2, s1, a, hi, lo, hi0);
        seq_eq_outside_trans(s2, s1, s0, lo, hi0);
        if L::ordered() {
            seq_stable_less_trans::<T, L>(s2, s1, s0);
            seq_sorted_range_disjoint::<T, L>(s2, s1, a, hi, hi, hi0);
            range_le_perm_right::<T, L>(s2, s1, a, hi, lo, a, a, hi);
            range_le_sub::<T, L>(s1, lo, hi, hi, hi0, a, hi, hi, hi0);
            range_le_perm_left::<T, L>(s2, s1, a, hi, a, hi, hi, hi0);
            seq_sorted_range_join_le::<T, L>(s2, a, hi, hi0);
            range_le_sub::<T, L>(s1, lo, hi, hi, hi0, lo, a, hi, hi0);
            range_le_disjoint::<T, L>(s2, s1, a, hi, lo, a, hi, hi0);
            range_le_join_right::<T, L>(s2, lo, a, a, hi, hi0);
            let mut k = lo;
            while k < a
                invariant lo <= k && k <= a && forall q in lo..k { !L::lt_spec(&piv0, &s2[q]) }
                decreases a - k
            {
                seq_eq_outside_at(s2, s1, a, hi, k);
                k += 1;
            }
        }
    }
}

lemma quick_finish_prefix_cf<T, L: SortLess<T>>(s0: Seq<T>, sb: Seq<T>, s1: Seq<T>, lo: int, hi: int, hi0: int)
    requires 0 <= lo && lo <= hi && hi <= hi0 && hi0 <= s0.len() && sb.len() == s0.len() && s1.len() == s0.len()
    requires cell_free::<T>() ==> seq_eq_outside(sb, s0, lo, hi0) && seq_perm(sb, s0)
    requires cell_free::<T>() ==> seq_eq_outside(s1, sb, lo, hi) && seq_perm(s1, sb)
    requires cell_free::<T>() && L::ordered() ==> seq_stable_less::<T, L>(sb, s0) && seq_stable_less::<T, L>(s1, sb)
    requires cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(sb, hi, hi0) && seq_sorted_range::<T, L>(
        s1,
        lo,
        hi,
    ) && range_le::<T, L>(sb, lo, hi, hi, hi0)
    ensures cell_free::<T>() ==> seq_eq_outside(s1, s0, lo, hi0) && seq_perm(s1, s0)
    ensures cell_free::<T>() && L::ordered() ==> seq_stable_less::<T, L>(s1, s0) && seq_sorted_range::<T, L>(
        s1,
        lo,
        hi0,
    )
{
    if cell_free::<T>() {
        seq_perm_trans(s1, sb, s0);
        seq_eq_outside_widen(s1, sb, lo, hi, lo, hi0);
        seq_eq_outside_trans(s1, sb, s0, lo, hi0);
        if L::ordered() {
            seq_stable_less_trans::<T, L>(s1, sb, s0);
            seq_sorted_range_disjoint::<T, L>(s1, sb, lo, hi, hi, hi0);
            range_le_perm_left::<T, L>(s1, sb, lo, hi, lo, hi, hi, hi0);
            seq_sorted_range_join_le::<T, L>(s1, lo, hi, hi0);
        }
    }
}

// Depth-bounded stable quicksort loop (`glidesort`-style) over `v[lo..hi0]` using scratch `buf`
// to stably partition around a pivot; drops into `stable_powersort` when recursion budget `depth0` hits 0.
@always_inline
fn stable_quick_loop<T, L: SortLess<T>>(
    v: []mut T,
    lo: usize,
    hi0: usize,
    buf: []mut T,
    piv: []mut T,
    mx: []mut T,
    less: L,
    depth0: u32,
)
    requires lo <= hi0 && hi0 <= v.len() && hi0 <= isize::MAX as usize && sizeof(T) > 0 && sizeof(T) <= 64 && buf.len() >= 64 && piv.len() >= 1 && mx.len() >= 1
    ensures v.view().len() == old(v.view()).len() && buf.view().len() == old(buf.view()).len() && piv.view().len() == old(piv.view()).len() && mx.view().len() == old(mx.view()).len()
    ensures cell_free::<T>() ==> seq_eq_outside(v.view(), old(v.view()), lo as int, hi0 as int) && seq_perm(
        v.view(),
        old(v.view()),
    )
    ensures cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), lo as int, hi0 as int) && seq_stable_less::<
        T,
        L
    >(v.view(), old(v.view()))
    decreases 2 * depth0 as int
    panics if true
{
    ghost let s0 = v.view();
    seq_eq_outside_refl(s0, lo as int, hi0 as int);
    seq_perm_refl(s0);
    seq_stable_less_refl::<T, L>(s0);
    seq_sorted_range_small::<T, L>(s0, hi0 as int, hi0 as int);
    range_le_empty::<T, L>(s0, lo as int, hi0 as int, hi0 as int, hi0 as int);
    let mut hi = hi0;
    let mut depth = depth0;
    let mut has_max = false;
    while hi - lo > 1
        invariant lo <= hi && hi <= hi0 && depth <= depth0
        invariant v.view().len() == s0.len() && buf.view().len() == old(buf.view()).len() && piv.view().len() == old(piv.view()).len() && mx.view().len() == old(mx.view()).len()
        invariant cell_free::<T>() ==> seq_eq_outside(v.view(), s0, lo as int, hi0 as int) && seq_perm(v.view(), s0)
        invariant cell_free::<T>() && L::ordered() ==> seq_stable_less::<T, L>(v.view(), s0) && seq_sorted_range::<T, L>(
            v.view(),
            hi as int,
            hi0 as int,
        ) && range_le::<T, L>(v.view(), lo as int, hi as int, hi as int, hi0 as int)
        invariant cell_free::<T>() && L::ordered() && has_max ==> forall q in lo as int..hi as int {
            !L::lt_spec(&mx.view()[0], &v.view()[q])
        }
        decreases depth as int
    {
        if hi - lo <= STABLE_QUICK_MIN || depth == 0 || !stable_pivot(v, lo, hi, piv, buf, less) {
            ghost let sb_p = v.view();
            stable_powersort(v, lo, hi, less, buf);
            quick_finish_prefix_cf::<T, L>(s0, sb_p, v.view(), lo as int, hi as int, hi0 as int);
            return;
        }
        depth -= 1;
        ghost let pv = piv.view();
        if has_max && !less.lt(&unsafe piv.ptr[0], &unsafe mx.ptr[0]) {
            ghost let sb_b = v.view();
            ghost let mv = mx.view();
            let a = if hi - lo <= buf.len() {
                stable_partition_base(v, lo, hi, piv, BelowLess::<T, L> { less: less }, buf)
            } else {
                stable_partition_pivot(v, lo, hi, piv, BelowLess::<T, L> { less: less }, buf)
            };
            quick_part_below_cf::<T, L>(
                less,
                s0,
                sb_b,
                v.view(),
                pv,
                lo as int,
                a as int,
                hi as int,
                hi0 as int,
                true,
                mv,
            );
            hi = a;
            has_max = false;
            continue;
        }
        ghost let sb_u = v.view();
        let a = if hi - lo <= buf.len() {
            stable_partition_base(v, lo, hi, piv, UpToLess::<T, L> { less: less }, buf)
        } else {
            stable_partition_pivot(v, lo, hi, piv, UpToLess::<T, L> { less: less }, buf)
        };
        ghost let s1 = v.view();
        quick_part_upto_cf::<T, L>(less, s0, sb_u, s1, pv, lo as int, a as int, hi as int, hi0 as int);
        if a == hi {
            let a2 = if hi - lo <= buf.len() {
                stable_partition_base(v, lo, hi, piv, BelowLess::<T, L> { less: less }, buf)
            } else {
                stable_partition_pivot(v, lo, hi, piv, BelowLess::<T, L> { less: less }, buf)
            };
            quick_part_below_cf::<T, L>(
                less,
                s0,
                s1,
                v.view(),
                pv,
                lo as int,
                a2 as int,
                hi as int,
                hi0 as int,
                false,
                pv,
            );
            hi = a2;
            has_max = false;
            continue;
        }
        stable_quick(v, a, hi, buf, less, depth);
        quick_join_right_cf::<T, L>(s0, s1, v.view(), pv[0], lo as int, a as int, hi as int, hi0 as int);
        hi = a;
        slice_copy_one(mx, 0, piv, 0);
        has_max = true;
    }
    ghost let sb_end = v.view();
    seq_eq_outside_refl(sb_end, lo as int, hi as int);
    seq_perm_refl(sb_end);
    seq_stable_less_refl::<T, L>(sb_end);
    seq_sorted_range_small::<T, L>(sb_end, lo as int, hi as int);
    quick_finish_prefix_cf::<T, L>(s0, sb_end, sb_end, lo as int, hi as int, hi0 as int);
}

fn stable_quick<T, L: SortLess<T>>(v: []mut T, lo: usize, hi0: usize, buf: []mut T, less: L, depth0: u32)
    requires lo <= hi0 && hi0 <= v.len() && hi0 <= isize::MAX as usize && sizeof(T) > 0 && sizeof(T) <= 64 && buf.len() >= 64
    ensures v.view().len() == old(v.view()).len() && buf.view().len() == old(buf.view()).len()
    ensures cell_free::<T>() ==> seq_eq_outside(v.view(), old(v.view()), lo as int, hi0 as int) && seq_perm(
        v.view(),
        old(v.view()),
    )
    ensures cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), lo as int, hi0 as int) && seq_stable_less::<
        T,
        L
    >(v.view(), old(v.view()))
    decreases 2 * depth0 as int + 1
    panics if true
{
    let mut ps: [u64; 8] = [0; 8];
    let mut ms: [u64; 8] = [0; 8];
    let piv = unsafe SliceMut::<T> { ptr: ((&mut ps[0]) as *mut u64) as *mut T, len: 1 };
    let mx = unsafe SliceMut::<T> { ptr: ((&mut ms[0]) as *mut u64) as *mut T, len: 1 };
    stable_quick_loop(v, lo, hi0, buf, piv, mx, less, depth0);
}

fn sort_stable_in_place_impl<T, L: SortLess<T>>(v: []mut T, less: L)
    requires sizeof(T) == 0 || v.len() as int <= isize::MAX as int / sizeof(T) as int
    ensures v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    ensures cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), 0, v.view().len()) && seq_stable_less::<
        T,
        L
    >(v.view(), old(v.view()))
    panics if true
{
    ghost let s0 = v.view();
    let n = v.len();
    if n < 2 {
        seq_perm_refl(s0);
        seq_sorted_range_small::<T, L>(s0, 0, n as int);
        seq_stable_less_refl::<T, L>(s0);
        return;
    }
    let mut i: usize = 1;
    while i < n && !less.lt(&v[i], &v[i - 1])
        invariant 1 <= i && i <= n && v.view().len() == s0.len()
        invariant cell_free::<T>() ==> v.view() == s0
        invariant cell_free::<T>() && L::ordered() ==> forall k in 0..i as int - 1 { !L::lt_spec(&s0[k + 1], &s0[k]) }
        decreases n as int - i as int
    {
        i += 1;
    }
    if i == n {
        seq_perm_refl(s0);
        seq_stable_less_refl::<T, L>(s0);
        assert cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(s0, 0, n as int) by {
            if cell_free::<T>() && L::ordered() {
                seq_sorted_range_from_less::<T, L>(s0, 0, n as int);
            }
        };
        return;
    }
    if i == 1 {
        let mut j: usize = 2;
        while j < n && less.lt(&v[j], &v[j - 1])
            invariant 2 <= j && j <= n && v.view().len() == s0.len()
            invariant cell_free::<T>() ==> v.view() == s0
            invariant cell_free::<T>() && L::ordered() ==> forall k in 0..j as int - 1 {
                L::lt_spec(&s0[k + 1], &s0[k])
            }
            decreases n as int - j as int
        {
            j += 1;
        }
        if j == n {
            seq_reverse_slice(v, 0, n);

            assert cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(v.view(), 0, n as int) && seq_stable_less::<
                T,
                L
            >(v.view(), s0) by {
                if cell_free::<T>() && L::ordered() {
                    seq_eq_outside_from_take_skip(v.view(), s0, 0, n as int);
                    seq_stable_less_strict_desc_rev::<T, L>(less, s0, v.view(), 0, n as int);
                }
            };
            return;
        }
    }
    if sizeof(T) == 0 {
        if n <= isize::MAX as usize {
            stable_powersort(v, 0, n, less, unsafe SliceMut::<T> { ptr: null, len: 0 });
        } else {
            sort_insertion(v, 0, n, less);
        }
        return;
    }
    arith::mul_le(n as int, isize::MAX as int / sizeof(T) as int, sizeof(T) as int);
    arith::div_mod(isize::MAX as int, sizeof(T) as int);
    let mut stack: [u64; 512] = [0; 512];
    let buf_ptr = ((&mut stack[0]) as *mut u64) as *mut T;
    let room: usize = if alignof(T) <= 8 {
        STABLE_STACK_BYTES / sizeof(T)
    } else {
        0
    };
    let buf = unsafe SliceMut::<T> { ptr: buf_ptr, len: room };
    if sizeof(T) <= 64 && room >= 64 && n > STABLE_QUICK_MIN {
        let depth = 2 * (64 - (n as u64).leading_zeros() as u32);
        stable_quick(v, 0, n, buf, less, depth);
    } else {
        stable_powersort(v, 0, n, less, buf);
    }
}

spec fn radix_type_ok<T>(signed: bool) bool {
    return if signed {
        type_info::<T>().kind == TypeTag::Int || type_info::<T>().kind == TypeTag::Float && (sizeof(T) == 4 || sizeof(T) == 8)
    } else {
        type_info::<T>().kind == TypeTag::Uint
    };
}

@trusted
spec fn radix_key<T>(x: &T, signed: bool) u64;

@trusted
@always_inline
const fn read_radix_key<T>(v: []mut T, i: usize, signed: bool) u64
    requires i < v.len() && sizeof(T) > 0 && sizeof(T) <= 8
    ensures |k| k == radix_key::<T>(&v.view()[i as int], signed)
    ensures v.view() == old(v.view())
    panics if false
{
    let sz = sizeof(T);
    let mut k: u64 = 0;
    unsafe {
        memcpy(&mut k, v.ptr + i, sz);
    }
    if !signed {
        return k;
    }
    if type_info::<T>().kind == TypeTag::Float {
        if sz == 4 {
            let b = k as u32;
            let mask: u32 = if b >> 31 != 0 {
                0xFFFF_FFFFu32
            } else {
                0x8000_0000u32
            };
            return b ^ mask;
        }
        let mask: u64 = if k >> 63 != 0 {
            0xFFFF_FFFF_FFFF_FFFFu64
        } else {
            0x8000_0000_0000_0000u64
        };
        return k ^ mask;
    }
    return k ^ 1u64 << (sz * 8 - 1) as u32;
}

spec fn pow256(d: int) int {
    return if d <= 0 {
        1
    } else if d == 1 {
        256
    } else if d == 2 {
        65536
    } else if d == 3 {
        16777216
    } else if d == 4 {
        4294967296
    } else if d == 5 {
        1099511627776
    } else if d == 6 {
        281474976710656
    } else if d == 7 {
        72057594037927936
    } else {
        18446744073709551616
    };
}

spec fn radix_byte(k: u64, d: int) int
    requires 0 <= d && d < 8
{
    return (k >> (d * 8) as u32 & 0xFFu64) as int;
}

spec fn radix_low(k: u64, d: int) int
    requires 0 <= d && d <= 8
{
    return k as int % pow256(d);
}

@trusted
lemma radix_byte_div_mod(k: u64, d: int)
    requires 0 <= d && d < 8
    ensures 0 <= radix_byte(k, d) && radix_byte(k, d) < 256
    ensures radix_byte(k, d) == k as int / pow256(d) % 256;

lemma radix_low_step_one(a: u64, d: int)
    requires 0 <= d && d < 8
    ensures pow256(d + 1) == pow256(d) * 256
    ensures 0 <= radix_low(a, d) && radix_low(a, d) < pow256(d)
    ensures radix_low(a, d + 1) == radix_low(a, d) + radix_byte(a, d) * pow256(d)
{
    radix_byte_div_mod(a, d);
    let p = pow256(d);
    let p1 = pow256(d + 1);
    assert p > 0 && p1 == p * 256 by {};
    let q = a as int / p;
    let r = a as int % p;
    arith::div_mod(a as int, p);
    let q2 = q / 256;
    let b = q % 256;
    arith::div_mod(q, 256);
    assert a as int == q2 * p1 + (r + b * p) by {};
    arith::mul_nonneg(b, p);
    arith::mul_le(b, 255, p);
    assert 0 <= r + b * p && r + b * p < p1 by {};
    arith::mod_unique(a as int, q2, r + b * p, p1);
}

lemma radix_low_step(a: u64, b: u64, d: int)
    requires 0 <= d && d < 8
    ensures radix_byte(a, d) < radix_byte(b, d) ==> radix_low(a, d + 1) < radix_low(b, d + 1)
    ensures radix_byte(a, d) == radix_byte(b, d) && radix_low(a, d) <= radix_low(b, d) ==> radix_low(a, d + 1) <= radix_low(
        b,
        d + 1,
    )
{
    radix_low_step_one(a, d);
    radix_low_step_one(b, d);
    if radix_byte(a, d) < radix_byte(b, d) {
        arith::mul_le(radix_byte(a, d) + 1, radix_byte(b, d), pow256(d));
    }
}

@trusted
lemma radix_key_props<T: Ord>(signed: bool, a: T, b: T)
    requires sizeof(T) > 0 && sizeof(T) <= 8
    requires radix_type_ok::<T>(signed)
    ensures T::less(&a, &b) == radix_key::<T>(&a, signed) < radix_key::<T>(&b, signed)
    ensures radix_key::<T>(&a, signed) == radix_key::<T>(&b, signed) ==> a == b
    ensures radix_key::<T>(&a, signed) as int < pow256(sizeof(T) as int);

spec fn radix_bucket_count<T>(s: Seq<T>, signed: bool, d: int, b: int) nat
    requires 0 <= d && d < 8
    decreases s.len()
{
    return if s.len() == 0 {
        0
    } else {
        let m = s.len() - 1;
        radix_bucket_count(s.take(m), signed, d, b) + if radix_byte(radix_key::<T>(&s[m], signed), d) == b {
            1
        } else {
            0
        }
    };
}

lemma radix_bucket_count_le<T>(s: Seq<T>, signed: bool, d: int, b: int)
    requires 0 <= d && d < 8
    ensures radix_bucket_count(s, signed, d, b) <= s.len()
    decreases s.len()
{
    if s.len() > 0 {
        radix_bucket_count_le(s.take(s.len() - 1), signed, d, b);
    }
}

lemma radix_bucket_count_concat<T>(a: Seq<T>, c: Seq<T>, signed: bool, d: int, b: int)
    requires 0 <= d && d < 8
    ensures radix_bucket_count(a.concat(c), signed, d, b) == radix_bucket_count(a, signed, d, b) + radix_bucket_count(
        c,
        signed,
        d,
        b,
    )
    decreases c.len()
{
    if c.len() == 0 {
        assert a.concat(c) == a by {};
    } else {
        let m = c.len() - 1;
        assert a.concat(c).take(a.len() + m) == a.concat(c.take(m)) by {};
        radix_bucket_count_concat(a, c.take(m), signed, d, b);
    }
}

lemma seq_perm_remove_last<T>(a: Seq<T>, c: Seq<T>, j: int)
    requires a.len() > 0 && seq_perm(a, c) && 0 <= j && j < c.len() && c[j] == a[a.len() - 1]
    ensures seq_perm(a.take(a.len() - 1), c.take(j).concat(c.skip(j + 1)))
{
    seq_perm_len(a, c);
    let m = a.len() - 1;
    let x = a[m];
    let a1 = a.take(m);
    let cl = c.take(j);
    let cr = c.skip(j + 1);
    let c1 = cl.concat(cr);
    assert c == cl.push(x).concat(cr) && cl.push(x).take(j) == cl by {};
    let mut k: int = 0;
    while k < m
        invariant 0 <= k && k <= m
        invariant forall q in 0..k {
            seq_count(a1, a1[q]) == seq_count(c1, a1[q]) && seq_count(a1, c1[q]) == seq_count(c1, c1[q])
        }
        decreases m - k
    {
        seq_perm_count(a, c, a1[k]);
        seq_count_concat(cl.push(x), cr, a1[k]);
        seq_count_concat(cl, cr, a1[k]);
        seq_perm_count(a, c, c1[k]);
        seq_count_concat(cl.push(x), cr, c1[k]);
        seq_count_concat(cl, cr, c1[k]);
        k += 1;
    }
    seq_perm_intro(a1, c1);
}

lemma radix_bucket_count_perm<T>(a: Seq<T>, c: Seq<T>, signed: bool, d: int, b: int)
    requires 0 <= d && d < 8 && seq_perm(a, c)
    ensures radix_bucket_count(a, signed, d, b) == radix_bucket_count(c, signed, d, b)
    decreases a.len()
{
    seq_perm_len(a, c);
    if a.len() == 0 {
        return;
    }
    let m = a.len() - 1;
    let x = a[m];
    seq_perm_has(a, c, m);
    let mut j: int = 0;
    while j < c.len() && c[j] != x
        invariant 0 <= j && j <= c.len() && forall q in 0..j { c[q] != x }
        decreases c.len() - j
    {
        j += 1;
    }
    assert j < c.len() && c[j] == x by {};
    let a1 = a.take(m);
    let cl = c.take(j);
    let cr = c.skip(j + 1);
    let c1 = cl.concat(cr);
    assert c == cl.push(x).concat(cr) && cl.push(x).take(j) == cl by {};
    seq_perm_remove_last(a, c, j);
    radix_bucket_count_perm(a1, c1, signed, d, b);
    radix_bucket_count_concat(cl.push(x), cr, signed, d, b);
    radix_bucket_count_concat(cl, cr, signed, d, b);
}

lemma radix_bucket_count_all<T>(s: Seq<T>, signed: bool, d: int, b: int)
    requires 0 <= d && d < 8 && radix_bucket_count(s, signed, d, b) == s.len()
    ensures forall k in 0..s.len() as int { radix_byte(radix_key::<T>(&s[k], signed), d) == b }
    decreases s.len()
{
    if s.len() > 0 {
        let m = s.len() - 1;
        let pre = s.take(m);
        radix_bucket_count_le(pre, signed, d, b);
        radix_bucket_count_all(pre, signed, d, b);
        let mut k: int = 0;
        while k < m
            invariant 0 <= k && k <= m && forall q in 0..k { radix_byte(radix_key::<T>(&s[q], signed), d) == b }
            decreases m - k
        {
            assert s[k] == pre[k] by {};
            k += 1;
        }
    }
}

lemma radix_bucket_count_prefix_lt<T>(s: Seq<T>, signed: bool, d: int, i: int, b: int)
    requires 0 <= d && d < 8 && 0 <= i && i < s.len() && radix_byte(radix_key::<T>(&s[i], signed), d) == b
    ensures radix_bucket_count(s.take(i), signed, d, b) < radix_bucket_count(s, signed, d, b)
{
    assert s == s.take(i + 1).concat(s.skip(i + 1)) && s.take(i + 1).take(i) == s.take(i) by {};
    radix_bucket_count_concat(s.take(i + 1), s.skip(i + 1), signed, d, b);
}

spec fn radix_bucket_start<T>(s: Seq<T>, signed: bool, d: int, b: int) nat
    requires 0 <= d && d < 8 && 0 <= b && b <= 256
    decreases b
{
    return if b <= 0 {
        0
    } else {
        radix_bucket_start(s, signed, d, b - 1) + radix_bucket_count(s, signed, d, b - 1)
    };
}

lemma radix_bucket_start_mono<T>(s: Seq<T>, signed: bool, d: int, b1: int, b2: int)
    requires 0 <= d && d < 8 && 0 <= b1 && b1 <= b2 && b2 <= 256
    ensures radix_bucket_start(s, signed, d, b1) <= radix_bucket_start(s, signed, d, b2)
    decreases b2 - b1
{
    if b1 < b2 {
        radix_bucket_start_mono(s, signed, d, b1, b2 - 1);
    }
}

lemma radix_bucket_start_step<T>(s: Seq<T>, signed: bool, d: int, b: int)
    requires 0 <= d && d < 8 && s.len() > 0 && 0 <= b && b <= 256
    ensures radix_bucket_start(s, signed, d, b) == radix_bucket_start(s.take(s.len() - 1), signed, d, b) + if radix_byte(
        radix_key::<T>(&s[s.len() - 1], signed),
        d,
    ) < b {
        1
    } else {
        0
    }
    decreases b
{
    if b > 0 {
        radix_bucket_start_step(s, signed, d, b - 1);
    }
}

lemma radix_bucket_start_total<T>(s: Seq<T>, signed: bool, d: int)
    requires 0 <= d && d < 8
    ensures radix_bucket_start(s, signed, d, 256) == s.len()
    decreases s.len()
{
    if s.len() == 0 {
        let mut b: int = 0;
        while b < 256
            invariant 0 <= b && b <= 256 && radix_bucket_start(s, signed, d, b) == 0
            decreases 256 - b
        {
            b += 1;
        }
    } else {
        let m = s.len() - 1;
        radix_byte_div_mod(radix_key::<T>(&s[m], signed), d);
        radix_bucket_start_total(s.take(m), signed, d);
        radix_bucket_start_step(s, signed, d, 256);
    }
}

lemma radix_bucket_start_perm<T>(a: Seq<T>, c: Seq<T>, signed: bool, d: int, b: int)
    requires 0 <= d && d < 8 && 0 <= b && b <= 256 && seq_perm(a, c)
    ensures radix_bucket_start(a, signed, d, b) == radix_bucket_start(c, signed, d, b)
    decreases b
{
    if b > 0 {
        radix_bucket_start_perm(a, c, signed, d, b - 1);
        radix_bucket_count_perm(a, c, signed, d, b - 1);
    }
}

spec fn radix_filter_bucket<T>(s: Seq<T>, signed: bool, d: int, b: int) Seq<T>
    requires 0 <= d && d < 8
    decreases s.len()
{
    return if s.len() == 0 {
        Seq::<T>::empty()
    } else {
        let m = s.len() - 1;
        let prev = radix_filter_bucket(s.take(m), signed, d, b);
        if radix_byte(radix_key::<T>(&s[m], signed), d) == b {
            prev.push(s[m])
        } else {
            prev
        }
    };
}

lemma radix_filter_bucket_len<T>(s: Seq<T>, signed: bool, d: int, b: int)
    requires 0 <= d && d < 8
    ensures radix_filter_bucket(s, signed, d, b).len() == radix_bucket_count(s, signed, d, b)
    decreases s.len()
{
    if s.len() > 0 {
        radix_filter_bucket_len(s.take(s.len() - 1), signed, d, b);
    }
}

lemma radix_filter_bucket_all<T>(s: Seq<T>, signed: bool, d: int, b: int)
    requires 0 <= d && d < 8
    ensures forall k in 0..radix_filter_bucket(s, signed, d, b).len() as int {
        radix_byte(radix_key::<T>(&radix_filter_bucket(s, signed, d, b)[k], signed), d) == b
    }
    decreases s.len()
{
    if s.len() > 0 {
        radix_filter_bucket_all(s.take(s.len() - 1), signed, d, b);
    }
}

lemma radix_filter_bucket_count<T>(s: Seq<T>, signed: bool, d: int, b: int, x: T)
    requires 0 <= d && d < 8
    ensures seq_count(radix_filter_bucket(s, signed, d, b), x) == if radix_byte(radix_key::<T>(&x, signed), d) == b {
        seq_count(s, x)
    } else {
        0
    }
    decreases s.len()
{
    if s.len() > 0 {
        let m = s.len() - 1;
        let prev = radix_filter_bucket(s.take(m), signed, d, b);
        radix_filter_bucket_count(s.take(m), signed, d, b, x);
        if radix_byte(radix_key::<T>(&s[m], signed), d) == b {
            assert prev.push(s[m]).take(prev.len()) == prev by {};
        }
    }
}

@opaque
spec fn radix_sorted_low<T>(s: Seq<T>, signed: bool, d: int) bool
    requires 0 <= d && d <= 8
{
    return forall i in 0..s.len() as int - 1 {
        radix_low(radix_key::<T>(&s[i], signed), d) <= radix_low(radix_key::<T>(&s[i + 1], signed), d)
    };
}

lemma radix_sorted_low_pair<T>(s: Seq<T>, signed: bool, d: int, i: int, j: int)
    requires 0 <= d && d <= 8 && 0 <= i && i <= j && j < s.len() && radix_sorted_low(s, signed, d)
    ensures radix_low(radix_key::<T>(&s[i], signed), d) <= radix_low(radix_key::<T>(&s[j], signed), d)
    decreases j - i
{
    if i < j {
        radix_sorted_low_pair(s, signed, d, i, j - 1);
    }
}

lemma radix_sorted_low_take<T>(s: Seq<T>, signed: bool, d: int, m: int)
    requires 0 <= d && d <= 8 && 0 <= m && m <= s.len() && radix_sorted_low(s, signed, d)
    ensures radix_sorted_low(s.take(m), signed, d)
{}

lemma radix_sorted_low_zero<T>(s: Seq<T>, signed: bool)
    ensures radix_sorted_low(s, signed, 0)
{}

lemma radix_filter_bucket_bound<T>(s: Seq<T>, signed: bool, d: int, b: int, bound: int)
    requires 0 <= d && d < 8 && forall k in 0..s.len() as int { radix_low(radix_key::<T>(&s[k], signed), d) <= bound }
    ensures forall k in 0..radix_filter_bucket(s, signed, d, b).len() as int {
        radix_low(radix_key::<T>(&radix_filter_bucket(s, signed, d, b)[k], signed), d) <= bound
    }
    decreases s.len()
{
    if s.len() > 0 {
        let m = s.len() - 1;
        let pre = s.take(m);
        assert forall k in 0..m { radix_low(radix_key::<T>(&pre[k], signed), d) <= bound } by {};
        radix_filter_bucket_bound(pre, signed, d, b, bound);
    }
}

lemma radix_take_step<T>(s: Seq<T>, signed: bool, d: int, i: int, b: int)
    requires 0 <= d && d < 8 && 0 <= i && i < s.len()
    ensures radix_bucket_count(s.take(i + 1), signed, d, b) == radix_bucket_count(s.take(i), signed, d, b) + if radix_byte(
        radix_key::<T>(&s[i], signed),
        d,
    ) == b {
        1
    } else {
        0
    }
    ensures radix_filter_bucket(s.take(i + 1), signed, d, b) == if radix_byte(radix_key::<T>(&s[i], signed), d) == b {
        radix_filter_bucket(s.take(i), signed, d, b).push(s[i])
    } else {
        radix_filter_bucket(s.take(i), signed, d, b)
    }
{
    let cur = s.take(i + 1);
    assert cur.len() == i + 1 && cur.take(i) == s.take(i) && cur[i] == s[i] by {};
}

lemma radix_sorted_low_push<T>(fb: Seq<T>, x: T, signed: bool, d: int)
    requires 0 <= d && d <= 8 && radix_sorted_low(fb, signed, d)
    requires fb.len() == 0 || radix_low(radix_key::<T>(&fb[fb.len() - 1], signed), d) <= radix_low(
        radix_key::<T>(&x, signed),
        d,
    )
    ensures radix_sorted_low(fb.push(x), signed, d)
{
    let out = fb.push(x);
    if fb.len() > 0 {
        assert out[fb.len() - 1] == fb[fb.len() - 1] && out[fb.len()] == x by {};

        assert forall q in 0..out.len() as int - 1 {
            radix_low(radix_key::<T>(&out[q], signed), d) <= radix_low(radix_key::<T>(&out[q + 1], signed), d)
        } by {};
    }
}

lemma radix_filter_bucket_sorted<T>(s: Seq<T>, signed: bool, d: int, b: int)
    requires 0 <= d && d < 8 && radix_sorted_low(s, signed, d)
    ensures radix_sorted_low(radix_filter_bucket(s, signed, d, b), signed, d)
    decreases s.len()
{
    if s.len() > 0 {
        let m = s.len() - 1;
        let pre = s.take(m);
        radix_sorted_low_take(s, signed, d, m);
        radix_filter_bucket_sorted(pre, signed, d, b);
        if radix_byte(radix_key::<T>(&s[m], signed), d) == b {
            let bound = radix_low(radix_key::<T>(&s[m], signed), d);
            let mut k: int = 0;
            while k < m
                invariant 0 <= k && k <= m && forall q in 0..k {
                    radix_low(radix_key::<T>(&pre[q], signed), d) <= bound
                }
                decreases m - k
            {
                radix_sorted_low_pair(s, signed, d, k, m);
                k += 1;
            }
            radix_filter_bucket_bound(pre, signed, d, b, bound);
            radix_sorted_low_push(radix_filter_bucket(pre, signed, d, b), s[m], signed, d);
        }
    }
}

@opaque
spec fn radix_counts_row<T>(counts: Seq<usize>, s: Seq<T>, signed: bool, d: int) bool
    requires 0 <= d && d < 8 && counts.len() >= (d + 1) * 256
{
    return forall b in 0..256 as int { counts[d * 256 + b] as int == radix_bucket_count(s, signed, d, b) };
}

@opaque
spec fn radix_counts_ok<T>(counts: Seq<usize>, s: Seq<T>, signed: bool, d_from: int, sz: int) bool
    requires 0 <= d_from && d_from <= sz && sz <= 8 && counts.len() >= sz * 256
{
    return forall d in d_from..sz { radix_counts_row(counts, s, signed, d) };
}

@opaque
spec fn radix_counts_partial<T>(counts: Seq<usize>, s: Seq<T>, signed: bool, i: int, d_done: int, sz: int) bool
    requires 0 <= i && i < s.len() && 0 <= d_done && d_done <= sz && sz <= 8 && counts.len() >= sz * 256
{
    return forall d in 0..d_done { radix_counts_row(counts, s.take(i + 1), signed, d) } && forall d in d_done..sz {
        radix_counts_row(counts, s.take(i), signed, d)
    };
}

lemma radix_counts_row_zero<T>(counts: Seq<usize>, s: Seq<T>, signed: bool, d: int)
    requires 0 <= d && d < 8 && counts.len() >= (d + 1) * 256 && forall q in d * 256..(d + 1) * 256 { counts[q] == 0 }
    ensures radix_counts_row(counts, s.take(0), signed, d)
{}

lemma radix_counts_zero<T>(counts: Seq<usize>, s: Seq<T>, signed: bool, sz: int)
    requires 0 <= sz && sz <= 8 && counts.len() >= sz * 256 && forall q in 0..sz * 256 { counts[q] == 0 }
    ensures radix_counts_ok(counts, s.take(0), signed, 0, sz)
{
    let mut d: int = 0;
    while d < sz
        invariant 0 <= d && d <= sz && forall d2 in 0..d { radix_counts_row(counts, s.take(0), signed, d2) }
        decreases sz - d
    {
        radix_counts_row_zero(counts, s, signed, d);
        d += 1;
    }
}

lemma radix_counts_start_row<T>(counts: Seq<usize>, s: Seq<T>, signed: bool, i: int, sz: int)
    requires 0 <= i && i < s.len() && 0 <= sz && sz <= 8 && counts.len() >= sz * 256
    requires radix_counts_ok(counts, s.take(i), signed, 0, sz)
    ensures radix_counts_partial(counts, s, signed, i, 0, sz)
{}

lemma radix_counts_row_eq<T>(c0: Seq<usize>, c1: Seq<usize>, s: Seq<T>, signed: bool, d: int)
    requires 0 <= d && d < 8 && c0.len() >= (d + 1) * 256 && c1.len() == c0.len()
    requires radix_counts_row(c0, s, signed, d) && forall b in 0..256 as int { c1[d * 256 + b] == c0[d * 256 + b] }
    ensures radix_counts_row(c1, s, signed, d)
{}

lemma radix_counts_row_inc<T>(c0: Seq<usize>, c1: Seq<usize>, s: Seq<T>, signed: bool, i: int, d: int, b0: int)
    requires 0 <= i && i < s.len() && 0 <= d && d < 8 && c0.len() >= (d + 1) * 256 && c1.len() == c0.len()
    requires b0 == radix_byte(radix_key::<T>(&s[i], signed), d) && 0 <= b0 && b0 < 256
    requires radix_counts_row(c0, s.take(i), signed, d)
    requires c0[d * 256 + b0] < usize::MAX && c1 == c0.update(d * 256 + b0, c0[d * 256 + b0] + 1)
    ensures radix_counts_row(c1, s.take(i + 1), signed, d)
{
    let cur = s.take(i + 1);
    let mut b: int = 0;
    while b < 256
        invariant 0 <= b && b <= 256 && forall b2 in 0..b {
            c1[d * 256 + b2] as int == radix_bucket_count(cur, signed, d, b2)
        }
        decreases 256 - b
    {
        radix_take_step(s, signed, d, i, b);
        b += 1;
    }
}

lemma radix_counts_step<T>(
    counts0: Seq<usize>,
    counts1: Seq<usize>,
    s: Seq<T>,
    signed: bool,
    i: int,
    d: int,
    sz: int,
    b0: int,
)
    requires 0 <= i && i < s.len() && 0 <= d && d < sz && sz <= 8 && counts0.len() >= sz * 256 && counts1.len() == counts0.len()
    requires b0 == radix_byte(radix_key::<T>(&s[i], signed), d) && 0 <= b0 && b0 < 256
    requires radix_counts_partial(counts0, s, signed, i, d, sz)
    requires counts0[d * 256 + b0] < usize::MAX && counts1 == counts0.update(d * 256 + b0, counts0[d * 256 + b0] + 1)
    ensures radix_counts_partial(counts1, s, signed, i, d + 1, sz)
{
    radix_counts_row_inc(counts0, counts1, s, signed, i, d, b0);
    let mut k: int = 0;
    while k < d
        invariant 0 <= k && k <= d && forall d2 in 0..k { radix_counts_row(counts1, s.take(i + 1), signed, d2) }
        decreases d - k
    {
        radix_counts_row_eq(counts0, counts1, s.take(i + 1), signed, k);
        k += 1;
    }
    let mut j = d + 1;
    while j < sz
        invariant d + 1 <= j && j <= sz && forall d2 in d + 1..j { radix_counts_row(counts1, s.take(i), signed, d2) }
        decreases sz - j
    {
        radix_counts_row_eq(counts0, counts1, s.take(i), signed, j);
        j += 1;
    }
}

lemma radix_counts_row_get_le<T>(counts: Seq<usize>, s: Seq<T>, signed: bool, i: int, d: int, b0: int)
    requires 0 <= i && i < s.len() && 0 <= d && d < 8 && counts.len() >= (d + 1) * 256 && 0 <= b0 && b0 < 256
    requires radix_counts_row(counts, s.take(i), signed, d)
    ensures counts[d * 256 + b0] as int <= i
{
    radix_bucket_count_le(s.take(i), signed, d, b0);
}

lemma radix_counts_get_le<T>(counts: Seq<usize>, s: Seq<T>, signed: bool, i: int, d: int, sz: int, b0: int)
    requires 0 <= i && i < s.len() && 0 <= d && d < sz && sz <= 8 && counts.len() >= sz * 256 && 0 <= b0 && b0 < 256
    requires radix_counts_partial(counts, s, signed, i, d, sz)
    ensures counts[d * 256 + b0] as int <= i
{
    radix_counts_row_get_le(counts, s, signed, i, d, b0);
}

lemma radix_counts_row_get_bucket<T>(counts: Seq<usize>, s: Seq<T>, signed: bool, d: int, b: int)
    requires 0 <= d && d < 8 && counts.len() >= (d + 1) * 256 && 0 <= b && b < 256
    requires radix_counts_row(counts, s, signed, d)
    ensures counts[d * 256 + b] as int == radix_bucket_count(s, signed, d, b)
{}

lemma radix_counts_get_bucket<T>(counts: Seq<usize>, s: Seq<T>, signed: bool, d: int, sz: int, b: int)
    requires 0 <= d && d < sz && sz <= 8 && counts.len() >= sz * 256 && 0 <= b && b < 256
    requires radix_counts_ok(counts, s, signed, d, sz)
    ensures counts[d * 256 + b] as int == radix_bucket_count(s, signed, d, b)
{
    radix_counts_row_get_bucket(counts, s, signed, d, b);
}

lemma radix_counts_finish_row<T>(counts: Seq<usize>, s: Seq<T>, signed: bool, i: int, sz: int)
    requires 0 <= i && i < s.len() && 0 <= sz && sz <= 8 && counts.len() >= sz * 256
    requires radix_counts_partial(counts, s, signed, i, sz, sz)
    ensures radix_counts_ok(counts, s.take(i + 1), signed, 0, sz)
{}

lemma radix_counts_row_perm<T>(counts: Seq<usize>, a: Seq<T>, c: Seq<T>, signed: bool, d: int)
    requires 0 <= d && d < 8 && counts.len() >= (d + 1) * 256 && radix_counts_row(counts, a, signed, d) && seq_perm(
        c,
        a,
    )
    ensures radix_counts_row(counts, c, signed, d)
{
    let mut b: int = 0;
    while b < 256
        invariant 0 <= b && b <= 256
        invariant forall b2 in 0..b { counts[d * 256 + b2] as int == radix_bucket_count(c, signed, d, b2) }
        decreases 256 - b
    {
        radix_bucket_count_perm(c, a, signed, d, b);
        b += 1;
    }
}

lemma radix_counts_perm<T>(counts: Seq<usize>, a: Seq<T>, c: Seq<T>, signed: bool, d_from: int, sz: int)
    requires 0 <= d_from && d_from <= sz && sz <= 8 && counts.len() >= sz * 256
    requires radix_counts_ok(counts, a, signed, d_from, sz) && seq_perm(c, a)
    ensures radix_counts_ok(counts, c, signed, d_from, sz)
{
    let mut d = d_from;
    while d < sz
        invariant d_from <= d && d <= sz && forall d2 in d_from..d { radix_counts_row(counts, c, signed, d2) }
        decreases sz - d
    {
        radix_counts_row_perm(counts, a, c, signed, d);
        d += 1;
    }
}

lemma radix_skip_adj<T>(s: Seq<T>, signed: bool, d: int, b0: int, i: int)
    requires 0 <= d && d < 8 && 0 <= i && i + 1 < s.len()
    requires radix_sorted_low(s, signed, d)
    requires radix_byte(radix_key::<T>(&s[i], signed), d) == b0 && radix_byte(radix_key::<T>(&s[i + 1], signed), d) == b0
    ensures radix_low(radix_key::<T>(&s[i], signed), d + 1) <= radix_low(radix_key::<T>(&s[i + 1], signed), d + 1)
{
    radix_low_step(radix_key::<T>(&s[i], signed), radix_key::<T>(&s[i + 1], signed), d);
}

lemma radix_skip_sorted<T>(s: Seq<T>, signed: bool, d: int, b0: int)
    requires 0 <= d && d < 8 && radix_sorted_low(s, signed, d) && radix_bucket_count(s, signed, d, b0) == s.len()
    ensures radix_sorted_low(s, signed, d + 1)
{
    radix_bucket_count_all(s, signed, d, b0);
    let mut i: int = 0;
    while i < s.len() as int - 1
        invariant 0 <= i && (s.len() < 2 || i <= s.len() as int - 1)
        invariant forall p in 0..i {
            radix_low(radix_key::<T>(&s[p], signed), d + 1) <= radix_low(radix_key::<T>(&s[p + 1], signed), d + 1)
        }
        decreases s.len() - i
    {
        radix_skip_adj(s, signed, d, b0, i);
        i += 1;
    }
}

lemma radix_counts_skip_step<T>(counts: Seq<usize>, s: Seq<T>, signed: bool, d: int, sz: int, b0: int)
    requires 0 <= d && d < sz && sz <= 8 && counts.len() >= sz * 256 && 0 <= b0 && b0 < 256
    requires radix_counts_ok(counts, s, signed, d, sz) && radix_sorted_low(s, signed, d)
    requires counts[d * 256 + b0] as int == s.len()
    ensures radix_counts_ok(counts, s, signed, d + 1, sz) && radix_sorted_low(s, signed, d + 1)
{
    radix_counts_get_bucket(counts, s, signed, d, sz, b0);
    radix_skip_sorted(s, signed, d, b0);
}

@opaque
spec fn radix_cursor_ok<T>(counts: Seq<usize>, src: Seq<T>, signed: bool, d: int, i: int, b: int) bool
    requires 0 <= d && d < 8 && 0 <= i && i <= src.len() && counts.len() >= (d + 1) * 256 && 0 <= b && b < 256
{
    return counts[d * 256 + b] as int == radix_bucket_start(src, signed, d, b) + radix_bucket_count(
        src.take(i),
        signed,
        d,
        b,
    );
}

@opaque
spec fn radix_scatter_cursors<T>(counts: Seq<usize>, src: Seq<T>, signed: bool, d: int, i: int) bool
    requires 0 <= d && d < 8 && 0 <= i && i <= src.len() && counts.len() >= (d + 1) * 256
{
    return forall b in 0..256 as int { radix_cursor_ok(counts, src, signed, d, i, b) };
}

@opaque
spec fn radix_bucket_ok<T>(dst: Seq<T>, src: Seq<T>, signed: bool, d: int, i: int, b: int) bool
    requires 0 <= d && d < 8 && 0 <= i && i <= src.len() && dst.len() == src.len() && 0 <= b && b < 256
{
    let st = radix_bucket_start(src, signed, d, b);
    let cnt = radix_bucket_count(src.take(i), signed, d, b);
    return st + cnt <= dst.len() && dst.subrange(st, st + cnt) == radix_filter_bucket(src.take(i), signed, d, b);
}

@opaque
spec fn radix_scatter_buckets<T>(dst: Seq<T>, src: Seq<T>, signed: bool, d: int, i: int) bool
    requires 0 <= d && d < 8 && 0 <= i && i <= src.len() && dst.len() == src.len()
{
    return forall b in 0..256 as int { radix_bucket_ok(dst, src, signed, d, i, b) };
}

lemma radix_bucket_ok_zero<T>(dst: Seq<T>, src: Seq<T>, signed: bool, d: int, b: int)
    requires 0 <= d && d < 8 && dst.len() == src.len() && 0 <= b && b < 256
    ensures radix_bucket_ok(dst, src, signed, d, 0, b)
{
    radix_bucket_start_total(src, signed, d);
    radix_bucket_start_mono(src, signed, d, b, 256);
    let st = radix_bucket_start(src, signed, d, b);
    assert dst.subrange(st, st) == Seq::<T>::empty() && radix_filter_bucket(src.take(0), signed, d, b) == Seq::<T>::empty() by {};
}

lemma radix_cursor_ok_zero<T>(counts: Seq<usize>, src: Seq<T>, signed: bool, d: int, b: int)
    requires 0 <= d && d < 8 && counts.len() >= (d + 1) * 256 && 0 <= b && b < 256
    requires counts[d * 256 + b] as int == radix_bucket_start(src, signed, d, b)
    ensures radix_cursor_ok(counts, src, signed, d, 0, b)
{}

lemma radix_prefix_init<T>(
    counts0: Seq<usize>,
    counts1: Seq<usize>,
    src: Seq<T>,
    dst: Seq<T>,
    signed: bool,
    d: int,
    sz: int,
)
    requires 0 <= d && d < sz && sz <= 8 && dst.len() == src.len() && counts0.len() >= sz * 256 && counts1.len() == counts0.len()
    requires radix_counts_ok(counts0, src, signed, d, sz)
    requires forall b in 0..256 as int { counts1[d * 256 + b] as int == radix_bucket_start(src, signed, d, b) }
    requires forall q in (d + 1) * 256..sz * 256 { counts1[q] == counts0[q] }
    ensures radix_counts_ok(counts1, src, signed, d + 1, sz)
    ensures radix_scatter_cursors(counts1, src, signed, d, 0)
    ensures radix_scatter_buckets(dst, src, signed, d, 0)
{
    let mut k = d + 1;
    while k < sz
        invariant d + 1 <= k && k <= sz && forall d2 in d + 1..k { radix_counts_row(counts1, src, signed, d2) }
        decreases sz - k
    {
        radix_counts_row_eq(counts0, counts1, src, signed, k);
        k += 1;
    }
    let mut b: int = 0;
    while b < 256
        invariant 0 <= b && b <= 256 && forall b2 in 0..b {
            radix_cursor_ok(counts1, src, signed, d, 0, b2) && radix_bucket_ok(dst, src, signed, d, 0, b2)
        }
        decreases 256 - b
    {
        radix_cursor_ok_zero(counts1, src, signed, d, b);
        radix_bucket_ok_zero(dst, src, signed, d, b);
        b += 1;
    }
}

lemma radix_cursor_ok_read<T>(counts: Seq<usize>, src: Seq<T>, signed: bool, d: int, i: int, b0: int)
    requires 0 <= d && d < 8 && 0 <= i && i <= src.len() && counts.len() >= (d + 1) * 256 && 0 <= b0 && b0 < 256
    requires radix_cursor_ok(counts, src, signed, d, i, b0)
    ensures counts[d * 256 + b0] as int == radix_bucket_start(src, signed, d, b0) + radix_bucket_count(
        src.take(i),
        signed,
        d,
        b0,
    )
{}

lemma radix_scatter_cursor_at<T>(counts: Seq<usize>, src: Seq<T>, signed: bool, d: int, i: int, b0: int)
    requires 0 <= d && d < 8 && 0 <= i && i <= src.len() && counts.len() >= (d + 1) * 256 && 0 <= b0 && b0 < 256
    requires radix_scatter_cursors(counts, src, signed, d, i)
    ensures counts[d * 256 + b0] as int == radix_bucket_start(src, signed, d, b0) + radix_bucket_count(
        src.take(i),
        signed,
        d,
        b0,
    )
{
    radix_cursor_ok_read(counts, src, signed, d, i, b0);
}

lemma radix_scatter_pos_bound<T>(counts: Seq<usize>, src: Seq<T>, signed: bool, d: int, i: int, b0: int)
    requires 0 <= d && d < 8 && 0 <= i && i < src.len() && counts.len() >= (d + 1) * 256
    requires b0 == radix_byte(radix_key::<T>(&src[i], signed), d) && 0 <= b0 && b0 < 256
    requires radix_scatter_cursors(counts, src, signed, d, i)
    ensures counts[d * 256 + b0] as int == radix_bucket_start(src, signed, d, b0) + radix_bucket_count(
        src.take(i),
        signed,
        d,
        b0,
    )
    ensures counts[d * 256 + b0] as int < src.len()
{
    radix_scatter_cursor_at(counts, src, signed, d, i, b0);
    radix_bucket_count_prefix_lt(src, signed, d, i, b0);

    assert radix_bucket_start(src, signed, d, b0 + 1) == radix_bucket_start(src, signed, d, b0) + radix_bucket_count(
        src,
        signed,
        d,
        b0,
    ) by {};
    radix_bucket_start_mono(src, signed, d, b0 + 1, 256);
    radix_bucket_start_total(src, signed, d);
}

lemma radix_counts_keep_above<T>(
    counts0: Seq<usize>,
    counts1: Seq<usize>,
    src: Seq<T>,
    signed: bool,
    d: int,
    sz: int,
    slot: int,
    val: usize,
)
    requires 0 <= d && d < sz && sz <= 8 && counts0.len() >= sz * 256 && counts1.len() == counts0.len()
    requires 0 <= slot && slot < (d + 1) * 256 && counts1 == counts0.update(slot, val)
    requires radix_counts_ok(counts0, src, signed, d + 1, sz)
    ensures radix_counts_ok(counts1, src, signed, d + 1, sz)
{
    let mut k = d + 1;
    while k < sz
        invariant d + 1 <= k && k <= sz && forall d2 in d + 1..k { radix_counts_row(counts1, src, signed, d2) }
        decreases sz - k
    {
        radix_counts_row_eq(counts0, counts1, src, signed, k);
        k += 1;
    }
}

lemma radix_cursor_ok_step<T>(
    counts0: Seq<usize>,
    counts1: Seq<usize>,
    src: Seq<T>,
    signed: bool,
    d: int,
    i: int,
    b0: int,
    b: int,
)
    requires 0 <= d && d < 8 && 0 <= i && i < src.len() && counts0.len() >= (d + 1) * 256 && counts1.len() == counts0.len()
    requires b0 == radix_byte(radix_key::<T>(&src[i], signed), d) && 0 <= b0 && b0 < 256 && 0 <= b && b < 256
    requires radix_cursor_ok(counts0, src, signed, d, i, b)
    requires counts0[d * 256 + b0] < usize::MAX && counts1 == counts0.update(d * 256 + b0, counts0[d * 256 + b0] + 1)
    ensures radix_cursor_ok(counts1, src, signed, d, i + 1, b)
{
    radix_take_step(src, signed, d, i, b);
}

lemma radix_scatter_step_cursors<T>(
    counts0: Seq<usize>,
    counts1: Seq<usize>,
    src: Seq<T>,
    signed: bool,
    d: int,
    i: int,
    b0: int,
)
    requires 0 <= d && d < 8 && 0 <= i && i < src.len() && counts0.len() >= (d + 1) * 256 && counts1.len() == counts0.len()
    requires b0 == radix_byte(radix_key::<T>(&src[i], signed), d) && 0 <= b0 && b0 < 256
    requires radix_scatter_cursors(counts0, src, signed, d, i)
    requires counts0[d * 256 + b0] < usize::MAX && counts1 == counts0.update(d * 256 + b0, counts0[d * 256 + b0] + 1)
    ensures radix_scatter_cursors(counts1, src, signed, d, i + 1)
{
    let mut b: int = 0;
    while b < 256
        invariant 0 <= b && b <= 256 && forall b2 in 0..b { radix_cursor_ok(counts1, src, signed, d, i + 1, b2) }
        decreases 256 - b
    {
        radix_cursor_ok_step(counts0, counts1, src, signed, d, i, b0, b);
        b += 1;
    }
}

lemma radix_bucket_ok_hit<T>(dst0: Seq<T>, dst1: Seq<T>, src: Seq<T>, signed: bool, d: int, i: int, b0: int, pos: int)
    requires 0 <= d && d < 8 && 0 <= i && i < src.len() && dst0.len() == src.len() && dst1.len() == src.len()
    requires b0 == radix_byte(radix_key::<T>(&src[i], signed), d) && 0 <= b0 && b0 < 256
    requires pos == radix_bucket_start(src, signed, d, b0) + radix_bucket_count(src.take(i), signed, d, b0) && pos < src.len()
    requires dst1 == dst0.update(pos, src[i]) && radix_bucket_ok(dst0, src, signed, d, i, b0)
    ensures radix_bucket_ok(dst1, src, signed, d, i + 1, b0)
{
    radix_take_step(src, signed, d, i, b0);
    let st = radix_bucket_start(src, signed, d, b0);
    let cnt0 = radix_bucket_count(src.take(i), signed, d, b0);
    let lhs = dst1.subrange(st, pos + 1);
    let rhs = dst0.subrange(st, pos).push(src[i]);
    assert lhs.len() == cnt0 + 1 && rhs.len() == cnt0 + 1 && forall q in 0..cnt0 + 1 { lhs[q] == rhs[q] } by {};
    assert lhs == rhs by {};

    assert dst1.subrange(st, st + radix_bucket_count(src.take(i + 1), signed, d, b0)) == radix_filter_bucket(
        src.take(i + 1),
        signed,
        d,
        b0,
    ) by {};
}

lemma radix_bucket_ok_miss<T>(
    dst0: Seq<T>,
    dst1: Seq<T>,
    src: Seq<T>,
    signed: bool,
    d: int,
    i: int,
    b0: int,
    b: int,
    pos: int,
)
    requires 0 <= d && d < 8 && 0 <= i && i < src.len() && dst0.len() == src.len() && dst1.len() == src.len()
    requires b0 == radix_byte(radix_key::<T>(&src[i], signed), d) && 0 <= b0 && b0 < 256 && 0 <= b && b < 256 && b != b0
    requires pos == radix_bucket_start(src, signed, d, b0) + radix_bucket_count(src.take(i), signed, d, b0) && pos < src.len()
    requires dst1 == dst0.update(pos, src[i]) && radix_bucket_ok(dst0, src, signed, d, i, b)
    ensures radix_bucket_ok(dst1, src, signed, d, i + 1, b)
{
    radix_take_step(src, signed, d, i, b);
    let pre = src.take(i);
    let st = radix_bucket_start(src, signed, d, b);
    let cnt0 = radix_bucket_count(pre, signed, d, b);
    if b < b0 {
        radix_bucket_count_concat(pre, src.skip(i), signed, d, b);
        assert pre.concat(src.skip(i)) == src by {};
        assert radix_bucket_start(src, signed, d, b + 1) == st + radix_bucket_count(src, signed, d, b) by {};
        radix_bucket_start_mono(src, signed, d, b + 1, b0);
    } else {
        radix_bucket_count_prefix_lt(src, signed, d, i, b0);

        assert radix_bucket_start(src, signed, d, b0 + 1) == radix_bucket_start(src, signed, d, b0) + radix_bucket_count(
            src,
            signed,
            d,
            b0,
        ) by {};
        radix_bucket_start_mono(src, signed, d, b0 + 1, b);
    }
    let lhs = dst1.subrange(st, st + cnt0);
    let rhs = dst0.subrange(st, st + cnt0);
    assert lhs.len() == cnt0 && rhs.len() == cnt0 && forall q in 0..cnt0 { lhs[q] == rhs[q] } by {};
    assert lhs == rhs by {};

    assert dst1.subrange(st, st + radix_bucket_count(src.take(i + 1), signed, d, b)) == radix_filter_bucket(
        src.take(i + 1),
        signed,
        d,
        b,
    ) by {};
}

lemma radix_scatter_step_buckets<T>(
    dst0: Seq<T>,
    dst1: Seq<T>,
    src: Seq<T>,
    signed: bool,
    d: int,
    i: int,
    b0: int,
    pos: int,
)
    requires 0 <= d && d < 8 && 0 <= i && i < src.len() && dst0.len() == src.len() && dst1.len() == src.len()
    requires b0 == radix_byte(radix_key::<T>(&src[i], signed), d) && 0 <= b0 && b0 < 256
    requires pos == radix_bucket_start(src, signed, d, b0) + radix_bucket_count(src.take(i), signed, d, b0) && pos < src.len()
    requires dst1 == dst0.update(pos, src[i]) && radix_scatter_buckets(dst0, src, signed, d, i)
    ensures radix_scatter_buckets(dst1, src, signed, d, i + 1)
{
    let mut b: int = 0;
    while b < 256
        invariant 0 <= b && b <= 256 && forall b2 in 0..b { radix_bucket_ok(dst1, src, signed, d, i + 1, b2) }
        decreases 256 - b
    {
        if b == b0 {
            radix_bucket_ok_hit(dst0, dst1, src, signed, d, i, b0, pos);
        } else {
            radix_bucket_ok_miss(dst0, dst1, src, signed, d, i, b0, b, pos);
        }
        b += 1;
    }
}

lemma radix_bucket_ok_full<T>(dst: Seq<T>, src: Seq<T>, signed: bool, d: int, b: int)
    requires 0 <= d && d < 8 && dst.len() == src.len() && 0 <= b && b < 256
    requires radix_bucket_ok(dst, src, signed, d, src.len(), b)
    ensures radix_bucket_start(src, signed, d, b + 1) <= dst.len()
    ensures dst.subrange(radix_bucket_start(src, signed, d, b), radix_bucket_start(src, signed, d, b + 1)) == radix_filter_bucket(
        src,
        signed,
        d,
        b,
    )
{
    assert src.take(src.len()) == src by {};
}

lemma radix_scatter_count_one<T>(dst: Seq<T>, src: Seq<T>, signed: bool, d: int, x: T)
    requires 0 <= d && d < 8 && dst.len() == src.len() && radix_scatter_buckets(dst, src, signed, d, src.len())
    ensures seq_count(dst, x) == seq_count(src, x)
{
    radix_bucket_start_total(src, signed, d);
    let bx = radix_byte(radix_key::<T>(&x, signed), d);
    radix_byte_div_mod(radix_key::<T>(&x, signed), d);
    let mut b: int = 0;
    while b < 256
        invariant 0 <= b && b <= 256
        invariant seq_count(dst.take(radix_bucket_start(src, signed, d, b)), x) == if bx < b {
            seq_count(src, x)
        } else {
            0
        }
        decreases 256 - b
    {
        let s0 = radix_bucket_start(src, signed, d, b);
        let s1 = radix_bucket_start(src, signed, d, b + 1);
        radix_bucket_ok_full(dst, src, signed, d, b);
        assert dst.take(s1) == dst.take(s0).concat(dst.subrange(s0, s1)) by {};
        seq_count_concat(dst.take(s0), dst.subrange(s0, s1), x);
        radix_filter_bucket_count(src, signed, d, b, x);
        b += 1;
    }
    assert dst.take(dst.len()) == dst by {};
}

lemma radix_scatter_finish_perm<T>(dst: Seq<T>, src: Seq<T>, signed: bool, d: int)
    requires 0 <= d && d < 8 && dst.len() == src.len() && radix_scatter_buckets(dst, src, signed, d, src.len())
    ensures seq_perm(dst, src)
{
    let mut k: int = 0;
    while k < dst.len()
        invariant 0 <= k && k <= dst.len()
        invariant forall q in 0..k {
            seq_count(dst, dst[q]) == seq_count(src, dst[q]) && seq_count(dst, src[q]) == seq_count(src, src[q])
        }
        decreases dst.len() - k
    {
        radix_scatter_count_one(dst, src, signed, d, dst[k]);
        radix_scatter_count_one(dst, src, signed, d, src[k]);
        k += 1;
    }
    seq_perm_intro(dst, src);
}

spec fn radix_find_bucket<T>(src: Seq<T>, signed: bool, d: int, idx: int, b: int) int
    requires 0 <= d && d < 8 && 0 <= b && b <= 256
    decreases 256 - b
{
    return if b >= 256 || idx < radix_bucket_start(src, signed, d, b + 1) {
        b
    } else {
        radix_find_bucket(src, signed, d, idx, b + 1)
    };
}

lemma radix_find_bucket_ok<T>(src: Seq<T>, signed: bool, d: int, idx: int, b: int)
    requires 0 <= d && d < 8 && 0 <= idx && idx < src.len() && 0 <= b && b <= 256 && radix_bucket_start(
        src,
        signed,
        d,
        b,
    ) <= idx
    ensures 0 <= radix_find_bucket(src, signed, d, idx, b) && radix_find_bucket(src, signed, d, idx, b) < 256
    ensures radix_bucket_start(src, signed, d, radix_find_bucket(src, signed, d, idx, b)) <= idx && idx < radix_bucket_start(
        src,
        signed,
        d,
        radix_find_bucket(src, signed, d, idx, b) + 1,
    )
    decreases 256 - b
{
    radix_bucket_start_total(src, signed, d);
    if b < 256 && radix_bucket_start(src, signed, d, b + 1) <= idx {
        radix_find_bucket_ok(src, signed, d, idx, b + 1);
    }
}

lemma radix_scatter_adj_sorted<T>(dst: Seq<T>, src: Seq<T>, signed: bool, d: int, p: int)
    requires 0 <= d && d < 8 && dst.len() == src.len() && 0 <= p && p + 1 < dst.len()
    requires radix_sorted_low(src, signed, d) && radix_scatter_buckets(dst, src, signed, d, src.len())
    ensures radix_low(radix_key::<T>(&dst[p], signed), d + 1) <= radix_low(radix_key::<T>(&dst[p + 1], signed), d + 1)
{
    radix_find_bucket_ok(src, signed, d, p, 0);
    radix_find_bucket_ok(src, signed, d, p + 1, 0);
    let bp = radix_find_bucket(src, signed, d, p, 0);
    let bq = radix_find_bucket(src, signed, d, p + 1, 0);
    let sp = radix_bucket_start(src, signed, d, bp);
    let sq = radix_bucket_start(src, signed, d, bq);
    let fp = radix_filter_bucket(src, signed, d, bp);
    let fq = radix_filter_bucket(src, signed, d, bq);
    radix_bucket_ok_full(dst, src, signed, d, bp);
    radix_bucket_ok_full(dst, src, signed, d, bq);
    radix_filter_bucket_len(src, signed, d, bp);
    radix_filter_bucket_all(src, signed, d, bp);
    radix_filter_bucket_len(src, signed, d, bq);
    radix_filter_bucket_all(src, signed, d, bq);
    assert dst[p] == fp[p - sp] && dst[p + 1] == fq[p + 1 - sq] by {};
    if bq < bp {
        radix_bucket_start_mono(src, signed, d, bq + 1, bp);
        assert false by {};
    }
    if bq == bp {
        radix_filter_bucket_sorted(src, signed, d, bp);
        radix_sorted_low_pair(fp, signed, d, p - sp, p + 1 - sp);
    }
    radix_low_step(radix_key::<T>(&dst[p], signed), radix_key::<T>(&dst[p + 1], signed), d);
}

lemma radix_scatter_finish_sorted<T>(dst: Seq<T>, src: Seq<T>, signed: bool, d: int)
    requires 0 <= d && d < 8 && dst.len() == src.len() && radix_sorted_low(src, signed, d) && radix_scatter_buckets(
        dst,
        src,
        signed,
        d,
        src.len(),
    )
    ensures radix_sorted_low(dst, signed, d + 1)
{
    let mut p: int = 0;
    while p < dst.len() as int - 1
        invariant 0 <= p && (dst.len() < 2 || p <= dst.len() as int - 1)
        invariant forall i in 0..p {
            radix_low(radix_key::<T>(&dst[i], signed), d + 1) <= radix_low(radix_key::<T>(&dst[i + 1], signed), d + 1)
        }
        decreases dst.len() - p
    {
        radix_scatter_adj_sorted(dst, src, signed, d, p);
        p += 1;
    }
}

lemma radix_filter_equiv_eq<T: Ord>(s: Seq<T>, x: T, signed: bool)
    requires sizeof(T) > 0 && sizeof(T) <= 8
    requires radix_type_ok::<T>(signed)
    ensures seq_filter_equiv(s, x).len() == seq_count(s, x)
    ensures forall k in 0..seq_filter_equiv(s, x).len() as int { seq_filter_equiv(s, x)[k] == x }
    decreases s.len()
{
    if s.len() > 0 {
        let m = s.len() - 1;
        radix_filter_equiv_eq(s.take(m), x, signed);
        radix_key_props::<T>(signed, s[m], x);
        radix_key_props::<T>(signed, x, s[m]);
        if T::equiv(&s[m], &x) {
            T::less_equiv(&s[m], &x, &x);
            T::less_equiv(&s[m], &x, &s[m]);
            T::less_irrefl(&x);
            T::less_irrefl(&s[m]);
        } else if s[m] == x {
            T::equiv_refl(&x);
        }
    }
}

lemma radix_sorted_to_ord<T: Ord>(s: Seq<T>, signed: bool)
    requires sizeof(T) > 0 && sizeof(T) <= 8
    requires radix_type_ok::<T>(signed)
    requires radix_sorted_low(s, signed, sizeof(T) as int)
    ensures seq_sorted(s)
{
    let sz = sizeof(T) as int;
    let mut i: int = 0;
    while i < s.len() as int - 1
        invariant 0 <= i && (s.len() < 2 || i <= s.len() as int - 1)
        invariant forall q in 0..i { !T::less(&s[q + 1], &s[q]) }
        decreases s.len() - i
    {
        radix_key_props::<T>(signed, s[i], s[i + 1]);
        radix_key_props::<T>(signed, s[i + 1], s[i]);
        arith::mod_unique(radix_key::<T>(&s[i], signed) as int, 0, radix_key::<T>(&s[i], signed) as int, pow256(sz));
        arith::mod_unique(
            radix_key::<T>(&s[i + 1], signed) as int,
            0,
            radix_key::<T>(&s[i + 1], signed) as int,
            pow256(sz),
        );
        i += 1;
    }
}

lemma radix_filter_equiv_same<T: Ord>(s: Seq<T>, s0: Seq<T>, x: T, signed: bool)
    requires sizeof(T) > 0 && sizeof(T) <= 8
    requires radix_type_ok::<T>(signed)
    requires seq_perm(s, s0)
    ensures seq_filter_equiv(s, x) == seq_filter_equiv(s0, x)
{
    seq_perm_count(s, s0, x);
    radix_filter_equiv_eq(s, x, signed);
    radix_filter_equiv_eq(s0, x, signed);
    let a = seq_filter_equiv(s, x);
    let b = seq_filter_equiv(s0, x);
    assert a.len() == b.len() && forall k in 0..a.len() as int { a[k] == b[k] } by {};
}

lemma radix_perm_to_stable<T: Ord>(s: Seq<T>, s0: Seq<T>, signed: bool)
    requires sizeof(T) > 0 && sizeof(T) <= 8
    requires radix_type_ok::<T>(signed)
    requires seq_perm(s, s0)
    ensures seq_stable(s, s0)
{
    let mut j: int = 0;
    while j < s0.len()
        invariant 0 <= j && j <= s0.len()
        invariant forall q in 0..j { seq_filter_equiv(s, s0[q]) == seq_filter_equiv(s0, s0[q]) }
        decreases s0.len() - j
    {
        radix_filter_equiv_same(s, s0, s0[j], signed);
        j += 1;
    }
}

@always_inline
fn sort_radix_prefix_sum<T: Ord>(src: []mut T, dst: []mut T, counts: []mut usize, d: usize, signed: bool)
    requires src.len() > 0 && dst.len() == src.len() && sizeof(T) > 0 && sizeof(T) <= 8
    requires d < sizeof(T) && counts.len() >= sizeof(T) * 256
    requires radix_counts_ok(counts.view(), src.view(), signed, d as int, sizeof(T) as int)
    ensures src.view() == old(src.view()) && dst.view() == old(dst.view()) && counts.view().len() == old(counts.view()).len()
    ensures radix_counts_ok(counts.view(), src.view(), signed, d as int + 1, sizeof(T) as int)
    ensures radix_scatter_cursors(counts.view(), src.view(), signed, d as int, 0)
    ensures radix_scatter_buckets(dst.view(), src.view(), signed, d as int, 0)
    panics if false
{
    let sz = sizeof(T);
    let base = d * 256;
    ghost let c0 = counts.view();
    radix_bucket_start_total(src.view(), signed, d as int);
    let mut sum: usize = 0;
    let mut b: usize = 0;
    while b < 256
        invariant 0 <= b && b <= 256 && counts.view().len() == c0.len() && src.view() == old(src.view()) && dst.view() == old(dst.view())
        invariant sum as int == radix_bucket_start(src.view(), signed, d as int, b as int)
        invariant forall q in 0..b as int {
            counts.view()[base as int + q] as int == radix_bucket_start(src.view(), signed, d as int, q)
        }
        invariant forall q in (base + b) as int..c0.len() as int { counts.view()[q] == c0[q] }
        decreases 256 - b as int
    {
        radix_bucket_start_mono(src.view(), signed, d as int, b as int + 1, 256);
        radix_counts_get_bucket(c0, src.view(), signed, d as int, sz as int, b as int);
        let c = counts[base + b];
        counts[base + b] = sum;
        sum += c;
        b += 1;
    }
    radix_prefix_init(c0, counts.view(), src.view(), dst.view(), signed, d as int, sz as int);
}

lemma radix_scatter_step_all<T>(
    dst0: Seq<T>,
    dst1: Seq<T>,
    counts0: Seq<usize>,
    counts1: Seq<usize>,
    src: Seq<T>,
    signed: bool,
    d: int,
    sz: int,
    i: int,
    b0: int,
    pos: usize,
)
    requires 0 <= d && d < sz && sz <= 8 && 0 <= i && i < src.len() && dst0.len() == src.len() && dst1.len() == src.len()
    requires counts0.len() >= sz * 256 && counts1.len() == counts0.len()
    requires b0 == radix_byte(radix_key::<T>(&src[i], signed), d) && 0 <= b0 && b0 < 256
    requires pos == counts0[d * 256 + b0] && pos as int < src.len() && pos < usize::MAX
    requires dst1 == dst0.update(pos as int, src[i]) && counts1 == counts0.update(d * 256 + b0, pos + 1)
    requires radix_counts_ok(counts0, src, signed, d + 1, sz) && radix_scatter_cursors(counts0, src, signed, d, i) && radix_scatter_buckets(
        dst0,
        src,
        signed,
        d,
        i,
    )
    ensures radix_counts_ok(counts1, src, signed, d + 1, sz) && radix_scatter_cursors(counts1, src, signed, d, i + 1) && radix_scatter_buckets(
        dst1,
        src,
        signed,
        d,
        i + 1,
    )
{
    radix_scatter_cursor_at(counts0, src, signed, d, i, b0);
    radix_counts_keep_above(counts0, counts1, src, signed, d, sz, d * 256 + b0, pos + 1);
    radix_scatter_step_cursors(counts0, counts1, src, signed, d, i, b0);
    radix_scatter_step_buckets(dst0, dst1, src, signed, d, i, b0, pos as int);
}

lemma radix_scatter_finish_all<T>(dst: Seq<T>, src: Seq<T>, counts: Seq<usize>, signed: bool, d: int, sz: int)
    requires 0 <= d && d < sz && sz <= 8 && dst.len() == src.len() && counts.len() >= sz * 256
    requires radix_sorted_low(src, signed, d) && radix_counts_ok(counts, src, signed, d + 1, sz) && radix_scatter_buckets(
        dst,
        src,
        signed,
        d,
        src.len(),
    )
    ensures seq_perm(dst, src) && radix_counts_ok(counts, dst, signed, d + 1, sz) && radix_sorted_low(
        dst,
        signed,
        d + 1,
    )
{
    radix_scatter_finish_perm(dst, src, signed, d);
    radix_scatter_finish_sorted(dst, src, signed, d);
    radix_counts_perm(counts, src, dst, signed, d + 1, sz);
}

@always_inline
fn sort_radix_pass<T: Ord>(src: []mut T, dst: []mut T, counts: []mut usize, d: usize, signed: bool) bool
    requires src.len() > 0 && dst.len() == src.len() && sizeof(T) > 0 && sizeof(T) <= 8
    requires d < sizeof(T) && counts.len() >= sizeof(T) * 256
    requires radix_counts_ok(counts.view(), src.view(), signed, d as int, sizeof(T) as int)
    requires radix_sorted_low(src.view(), signed, d as int)
    ensures |swapped| src.view() == old(src.view()) && dst.view().len() == src.view().len() && counts.view().len() == old(counts.view()).len()
    ensures |swapped| !swapped ==> radix_counts_ok(counts.view(), src.view(), signed, d as int + 1, sizeof(T) as int) && radix_sorted_low(
        src.view(),
        signed,
        d as int + 1,
    )
    ensures |swapped| swapped ==> seq_perm(dst.view(), src.view()) && radix_counts_ok(
        counts.view(),
        dst.view(),
        signed,
        d as int + 1,
        sizeof(T) as int,
    ) && radix_sorted_low(dst.view(), signed, d as int + 1)
    panics if false
{
    let sz = sizeof(T);
    let n = src.len();
    let base = d * 256;
    let first = read_radix_key(src, 0, signed);
    let fb = (first >> (d * 8) as u32 & 0xFF) as usize;
    radix_byte_div_mod(first, d as int);
    if counts[base + fb] == n {
        radix_counts_skip_step(counts.view(), src.view(), signed, d as int, sz as int, fb as int);
        return false;
    }
    sort_radix_prefix_sum(src, dst, counts, d, signed);
    let mut i: usize = 0;
    while i < n
        invariant 0 <= i && i <= n && src.view() == old(src.view()) && dst.view().len() == n as int && counts.view().len() == old(counts.view()).len()
        invariant radix_counts_ok(counts.view(), src.view(), signed, d as int + 1, sz as int)
        invariant radix_scatter_cursors(counts.view(), src.view(), signed, d as int, i as int)
        invariant radix_scatter_buckets(dst.view(), src.view(), signed, d as int, i as int)
        decreases n as int - i as int
    {
        let k = read_radix_key(src, i, signed);
        let bk = (k >> (d * 8) as u32 & 0xFF) as usize;
        radix_byte_div_mod(k, d as int);
        radix_scatter_pos_bound(counts.view(), src.view(), signed, d as int, i as int, bk as int);
        let slot = base + bk;
        let pos = counts[slot];
        ghost let d_pre = dst.view();
        ghost let c_pre = counts.view();
        slice_copy_one(dst, pos, src, i);
        counts[slot] = pos + 1;
        radix_scatter_step_all(
            d_pre,
            dst.view(),
            c_pre,
            counts.view(),
            src.view(),
            signed,
            d as int,
            sz as int,
            i as int,
            bk as int,
            pos,
        );
        i += 1;
    }
    radix_scatter_finish_all(dst.view(), src.view(), counts.view(), signed, d as int, sz as int);
    return true;
}

@always_inline
fn sort_radix_body<T: Ord>(v: []mut T, buf: []mut T, counts: []mut usize, signed: bool)
    requires v.len() > 0 && buf.len() == v.len() && sizeof(T) > 0 && sizeof(T) <= 8 && counts.len() >= sizeof(T) * 256
    requires radix_type_ok::<T>(signed)
    ensures v.view().len() == old(v.view()).len() && seq_perm(v.view(), old(v.view())) && seq_sorted(v.view()) && seq_stable(
        v.view(),
        old(v.view()),
    )
    panics if false
{
    let sz = sizeof(T);
    let n = v.len();
    ghost let s0 = v.view();
    let total_slots = sz * 256;
    let mut z: usize = 0;
    while z < total_slots
        invariant 0 <= z && z <= total_slots && counts.view().len() == old(counts.view()).len() && v.view() == s0 && buf.view().len() == n as int
        invariant forall q in 0..z as int { counts.view()[q] == 0 }
        decreases total_slots as int - z as int
    {
        counts[z] = 0;
        z += 1;
    }
    radix_counts_zero(counts.view(), s0, signed, sz as int);
    let mut i: usize = 0;
    while i < n
        invariant 0 <= i && i <= n && v.view() == s0 && buf.view().len() == n as int && counts.view().len() == old(counts.view()).len()
        invariant radix_counts_ok(counts.view(), s0.take(i as int), signed, 0, sz as int)
        decreases n as int - i as int
    {
        let k = read_radix_key(v, i, signed);
        radix_counts_start_row(counts.view(), s0, signed, i as int, sz as int);
        let mut d: usize = 0;
        while d < sz
            invariant 0 <= d && d <= sz && v.view() == s0 && buf.view().len() == n as int && counts.view().len() == old(counts.view()).len()
            invariant radix_counts_partial(counts.view(), s0, signed, i as int, d as int, sz as int)
            decreases sz as int - d as int
        {
            let bk = (k >> (d * 8) as u32 & 0xFF) as usize;
            radix_byte_div_mod(k, d as int);
            radix_counts_get_le(counts.view(), s0, signed, i as int, d as int, sz as int, bk as int);
            ghost let c_pre = counts.view();
            let slot = d * 256 + bk;
            counts[slot] = counts[slot] + 1;
            radix_counts_step(c_pre, counts.view(), s0, signed, i as int, d as int, sz as int, bk as int);
            d += 1;
        }
        radix_counts_finish_row(counts.view(), s0, signed, i as int, sz as int);
        i += 1;
    }
    assert s0.take(n as int) == s0 by {};
    seq_perm_refl(s0);
    radix_sorted_low_zero(s0, signed);
    let mut in_buf = false;
    let mut d: usize = 0;
    while d < sz
        invariant 0 <= d && d <= sz && v.view().len() == n as int && buf.view().len() == n as int && counts.view().len() == old(counts.view()).len()
        invariant !in_buf ==> seq_perm(v.view(), s0) && radix_counts_ok(
            counts.view(),
            v.view(),
            signed,
            d as int,
            sz as int,
        ) && radix_sorted_low(v.view(), signed, d as int)
        invariant in_buf ==> seq_perm(buf.view(), s0) && radix_counts_ok(
            counts.view(),
            buf.view(),
            signed,
            d as int,
            sz as int,
        ) && radix_sorted_low(buf.view(), signed, d as int)
        decreases sz as int - d as int
    {
        if !in_buf {
            ghost let vp = v.view();
            if sort_radix_pass(v, buf, counts, d, signed) {
                seq_perm_trans(buf.view(), vp, s0);
                in_buf = true;
            }
        } else {
            ghost let bp = buf.view();
            if sort_radix_pass(buf, v, counts, d, signed) {
                seq_perm_trans(v.view(), bp, s0);
                in_buf = false;
            }
        }
        d += 1;
    }
    if in_buf {
        slice_copy(v, 0, buf, 0, n);
        assert v.view() == buf.view() by {};
    }
    radix_sorted_to_ord(v.view(), signed);
    radix_perm_to_stable(v.view(), s0, signed);
}

fn sort_radix_ord<T: Ord>(v: []mut T, buf: []mut T, signed: bool)
    requires v.len() > 0 && buf.len() == v.len() && sizeof(T) > 0 && sizeof(T) <= 8
    requires radix_type_ok::<T>(signed)
    ensures v.view().len() == old(v.view()).len() && seq_perm(v.view(), old(v.view())) && seq_sorted(v.view()) && seq_stable(
        v.view(),
        old(v.view()),
    )
    panics if false
{
    let mut counts_arr: [usize; 2048] = [0; 2048];
    let counts = unsafe SliceMut::<usize> { ptr: &mut counts_arr[0], len: 2048 };
    sort_radix_body(v, buf, counts, signed);
}

fn sort_stable_radix_in<T: Ord, A: Allocator>(v: []mut T, alloc0: A, signed: bool)
    requires v.len() >= 2 && sizeof(T) > 0 && sizeof(T) <= 8 && v.len() as int <= isize::MAX as int / sizeof(T) as int
    requires radix_type_ok::<T>(signed)
    ensures v.view().len() == old(v.view()).len() && seq_perm(v.view(), old(v.view())) && seq_sorted(v.view()) && seq_stable(
        v.view(),
        old(v.view()),
    )
    panics if true
{
    ghost let s0 = v.view();
    let n = v.len();
    if n >= 32 && !(v[1].cmp(&v[0]) < 0) {
        let (handled, sorted) = simd_is_sorted_mut_dispatch(v);
        if handled {
            if sorted {
                seq_perm_refl(s0);
                seq_stable_less_refl::<T, OrdLess<T>>(s0);
                assert seq_stable(s0, s0) by {
                    seq_stable_less_to_ord::<T>(s0, s0);
                };
                return;
            }
            let mut alloc = alloc0;
            let buf = (unsafe alloc.alloc(n * sizeof(T), alignof(T))) as *mut T;
            sort_radix_ord(v, unsafe SliceMut::<T> { ptr: buf, len: n }, signed);
            unsafe alloc.dealloc(buf, n * sizeof(T), alignof(T));
            return;
        }
    }
    let mut i: usize = 1;
    while i < n && !(v[i].cmp(&v[i - 1]) < 0)
        invariant 1 <= i && i <= n && v.view() == s0
        invariant forall k in 0..i as int - 1 { !T::less(&s0[k + 1], &s0[k]) }
        decreases n as int - i as int
    {
        i += 1;
    }
    if i == n {
        seq_perm_refl(s0);
        seq_stable_less_refl::<T, OrdLess<T>>(s0);
        assert seq_sorted(s0) && seq_stable(s0, s0) by {
            seq_stable_less_to_ord::<T>(s0, s0);
        };
        return;
    }
    if i == 1 {
        let mut j: usize = 2;
        while j < n && v[j].cmp(&v[j - 1]) < 0
            invariant 2 <= j && j <= n && v.view() == s0
            invariant forall k in 0..j as int - 1 { T::less(&s0[k + 1], &s0[k]) }
            decreases n as int - j as int
        {
            j += 1;
        }
        if j == n {
            seq_reverse_slice(v, 0, n);
            assert seq_sorted(v.view()) && seq_stable(v.view(), s0) by {
                seq_eq_outside_from_take_skip(v.view(), s0, 0, n as int);
                seq_stable_less_strict_desc_rev::<T, OrdLess<T>>(OrdLess::<T> {}, s0, v.view(), 0, n as int);
                seq_sorted_range_to_ord::<T>(v.view());
                seq_stable_less_to_ord::<T>(v.view(), s0);
            };
            return;
        }
    }
    let mut alloc = alloc0;
    let buf = (unsafe alloc.alloc(n * sizeof(T), alignof(T))) as *mut T;
    sort_radix_ord(v, unsafe SliceMut::<T> { ptr: buf, len: n }, signed);
    unsafe alloc.dealloc(buf, n * sizeof(T), alignof(T));
}

lemma select_keep_outer<T, L: SortLess<T>>(
    s: Seq<T>,
    sb: Seq<T>,
    s0: Seq<T>,
    lo0: int,
    lo: int,
    hi: int,
    hi0: int,
    has_pred: bool,
    pred: int,
)
    requires 0 <= lo0 && lo0 <= lo && lo <= hi && hi <= hi0 && hi0 <= s0.len()
    requires has_pred ==> 0 <= pred && pred < lo
    requires seq_perm(s, sb) && seq_perm(sb, s0)
    requires seq_eq_outside(s, sb, lo, hi) && seq_eq_outside(sb, s0, lo0, hi0)
    requires range_le::<T, L>(sb, lo0, lo, lo, hi) && range_le::<T, L>(sb, lo, hi, hi, hi0)
    requires has_pred ==> elem_le_range::<T, L>(sb, pred, lo, hi)
    ensures seq_perm(s, s0) && seq_eq_outside(s, s0, lo0, hi0)
    ensures range_le::<T, L>(s, lo0, lo, lo, hi) && range_le::<T, L>(s, lo, hi, hi, hi0)
    ensures has_pred ==> elem_le_range::<T, L>(s, pred, lo, hi)
{
    seq_perm_trans(s, sb, s0);
    seq_eq_outside_widen(s, sb, lo, hi, lo0, hi0);
    seq_eq_outside_trans(s, sb, s0, lo0, hi0);
    range_le_perm_right::<T, L>(s, sb, lo, hi, lo0, lo, lo, hi);
    range_le_perm_left::<T, L>(s, sb, lo, hi, lo, hi, hi, hi0);
    if has_pred {
        elem_le_range_perm::<T, L>(s, sb, pred, lo, hi);
    }
}

lemma select_keep_cf<T, L: SortLess<T>>(
    s: Seq<T>,
    sb: Seq<T>,
    s0: Seq<T>,
    lo0: int,
    lo: int,
    hi: int,
    hi0: int,
    mlo: int,
    mhi: int,
    has_pred: bool,
    pred: int,
)
    requires 0 <= lo0 && lo0 <= lo && lo <= mlo && mlo <= mhi && mhi <= hi && hi <= hi0 && hi0 <= s0.len()
    requires has_pred ==> 0 <= pred && pred < lo
    requires cell_free::<T>() ==> seq_perm(s, sb) && seq_perm(sb, s0)
    requires cell_free::<T>() ==> seq_eq_outside(s, sb, mlo, mhi) && seq_eq_outside(sb, s0, lo0, hi0)
    requires cell_free::<T>() && L::ordered() ==> range_le::<T, L>(sb, lo0, lo, lo, hi) && range_le::<T, L>(
        sb,
        lo,
        hi,
        hi,
        hi0,
    )
    requires cell_free::<T>() && L::ordered() && has_pred ==> elem_le_range::<T, L>(sb, pred, lo, hi)
    ensures cell_free::<T>() ==> seq_perm(s, s0) && seq_eq_outside(s, s0, lo0, hi0)
    ensures cell_free::<T>() && L::ordered() ==> range_le::<T, L>(s, lo0, lo, lo, hi) && range_le::<T, L>(
        s,
        lo,
        hi,
        hi,
        hi0,
    )
    ensures cell_free::<T>() && L::ordered() && has_pred ==> elem_le_range::<T, L>(s, pred, lo, hi)
{
    if cell_free::<T>() {
        seq_eq_outside_widen(s, sb, mlo, mhi, lo, hi);
        if L::ordered() {
            select_keep_outer::<T, L>(s, sb, s0, lo0, lo, hi, hi0, has_pred, pred);
        } else {
            seq_perm_trans(s, sb, s0);
            seq_eq_outside_widen(s, sb, lo, hi, lo0, hi0);
            seq_eq_outside_trans(s, sb, s0, lo0, hi0);
        }
    }
}

lemma select_finish_sorted_cf<T, L: SortLess<T>>(less: L, s: Seq<T>, lo0: int, lo: int, k: int, hi: int, hi0: int)
    requires 0 <= lo0 && lo0 <= lo && lo <= k && k < hi && hi <= hi0 && hi0 <= s.len()
    requires cell_free::<T>() && L::ordered() ==> seq_sorted_range::<T, L>(s, lo, hi) && range_le::<T, L>(
        s,
        lo0,
        lo,
        lo,
        hi,
    ) && range_le::<T, L>(s, lo, hi, hi, hi0)
    ensures cell_free::<T>() && L::ordered() ==> seq_partitioned_range::<T, L>(s, lo0, k, hi0)
{
    if cell_free::<T>() && L::ordered() {
        partitioned_from_sorted::<T, L>(less, s, lo, k, hi);
        partitioned_widen::<T, L>(s, lo0, lo, k, hi, hi0);
    }
}

lemma select_finish_piv_cf<T, L: SortLess<T>>(less: L, s: Seq<T>, lo0: int, lo: int, mid: int, hi: int, hi0: int)
    requires 0 <= lo0 && lo0 <= lo && lo <= mid && mid < hi && hi <= hi0 && hi0 <= s.len()
    requires cell_free::<T>() && L::ordered() ==> range_lt_elem::<T, L>(s, lo, mid, mid) && elem_le_range::<T, L>(
        s,
        mid,
        mid + 1,
        hi,
    )
    requires cell_free::<T>() && L::ordered() ==> range_le::<T, L>(s, lo0, lo, lo, hi) && range_le::<T, L>(
        s,
        lo,
        hi,
        hi,
        hi0,
    )
    ensures cell_free::<T>() && L::ordered() ==> seq_partitioned_range::<T, L>(s, lo0, mid, hi0)
{
    if cell_free::<T>() && L::ordered() {
        partitioned_from_piv::<T, L>(less, s, lo, mid, hi);
        partitioned_widen::<T, L>(s, lo0, lo, mid, hi, hi0);
    }
}

lemma select_widen_cf<T, L: SortLess<T>>(s: Seq<T>, lo0: int, lo: int, k: int, hi: int, hi0: int)
    requires 0 <= lo0 && lo0 <= lo && lo <= k && k < hi && hi <= hi0 && hi0 <= s.len()
    requires cell_free::<T>() && L::ordered() ==> seq_partitioned_range::<T, L>(s, lo, k, hi) && range_le::<T, L>(
        s,
        lo0,
        lo,
        lo,
        hi,
    ) && range_le::<T, L>(s, lo, hi, hi, hi0)
    ensures cell_free::<T>() && L::ordered() ==> seq_partitioned_range::<T, L>(s, lo0, k, hi0)
{
    if cell_free::<T>() && L::ordered() {
        partitioned_widen::<T, L>(s, lo0, lo, k, hi, hi0);
    }
}

lemma select_narrow_left_cf<T, L: SortLess<T>>(
    less: L,
    s: Seq<T>,
    lo0: int,
    lo: int,
    mid: int,
    hi: int,
    hi0: int,
    has_pred: bool,
    pred: int,
)
    requires 0 <= lo0 && lo0 <= lo && lo <= mid && mid < hi && hi <= hi0 && hi0 <= s.len()
    requires has_pred ==> 0 <= pred && pred < lo
    requires cell_free::<T>() && L::ordered() ==> range_lt_elem::<T, L>(s, lo, mid, mid) && elem_le_range::<T, L>(
        s,
        mid,
        mid + 1,
        hi,
    )
    requires cell_free::<T>() && L::ordered() ==> range_le::<T, L>(s, lo0, lo, lo, hi) && range_le::<T, L>(
        s,
        lo,
        hi,
        hi,
        hi0,
    )
    requires cell_free::<T>() && L::ordered() && has_pred ==> elem_le_range::<T, L>(s, pred, lo, hi)
    ensures cell_free::<T>() && L::ordered() ==> range_le::<T, L>(s, lo0, lo, lo, mid) && range_le::<T, L>(
        s,
        lo,
        mid,
        mid,
        hi0,
    )
    ensures cell_free::<T>() && L::ordered() && has_pred ==> elem_le_range::<T, L>(s, pred, lo, mid)
{
    if cell_free::<T>() && L::ordered() {
        range_le_from_piv::<T, L>(less, s, lo, mid, hi);
        range_le_sub::<T, L>(s, lo0, lo, lo, hi, lo0, lo, lo, mid);
        range_le_sub::<T, L>(s, lo, hi, hi, hi0, lo, mid, hi, hi0);
        range_le_join_right::<T, L>(s, lo, mid, mid, hi, hi0);
        if has_pred {
            assert elem_le_range::<T, L>(s, pred, lo, mid) by {};
        }
    }
}

lemma select_narrow_right_cf<T, L: SortLess<T>>(less: L, s: Seq<T>, lo0: int, lo: int, mid: int, hi: int, hi0: int)
    requires 0 <= lo0 && lo0 <= lo && lo <= mid && mid < hi && hi <= hi0 && hi0 <= s.len()
    requires cell_free::<T>() && L::ordered() ==> range_lt_elem::<T, L>(s, lo, mid, mid) && elem_le_range::<T, L>(
        s,
        mid,
        mid + 1,
        hi,
    )
    requires cell_free::<T>() && L::ordered() ==> range_le::<T, L>(s, lo0, lo, lo, hi) && range_le::<T, L>(
        s,
        lo,
        hi,
        hi,
        hi0,
    )
    ensures cell_free::<T>() && L::ordered() ==> range_le::<T, L>(s, lo0, mid + 1, mid + 1, hi) && range_le::<T, L>(
        s,
        mid + 1,
        hi,
        hi,
        hi0,
    )
{
    if cell_free::<T>() && L::ordered() {
        range_le_from_piv::<T, L>(less, s, lo, mid, hi);
        range_le_sub::<T, L>(s, lo, hi, hi, hi0, mid + 1, hi, hi, hi0);
        range_le_sub::<T, L>(s, lo0, lo, lo, hi, lo0, lo, mid + 1, hi);
        range_le_join_left::<T, L>(s, lo0, lo, mid + 1, mid + 1, hi);
    }
}

lemma select_eq_step_cf<T, L: SortLess<T>>(
    less: L,
    s: Seq<T>,
    sb: Seq<T>,
    s0: Seq<T>,
    lo: int,
    lo2: int,
    hi: int,
    n0: int,
    pred: int,
)
    requires 0 <= pred && pred < lo && lo < lo2 && lo2 <= hi && hi <= n0 && n0 == s0.len()
    requires cell_free::<T>() ==> seq_perm(s, sb) && seq_perm(sb, s0) && seq_eq_outside(s, sb, lo, hi)
    requires cell_free::<T>() && L::ordered() ==> range_le::<T, L>(sb, 0, lo, lo, hi) && range_le::<T, L>(
        sb,
        lo,
        hi,
        hi,
        n0,
    )
    requires cell_free::<T>() && L::ordered() ==> elem_le_range::<T, L>(sb, pred, lo, hi) && !L::lt_spec(
        &sb[pred],
        &s[lo],
    )
    requires cell_free::<T>() && L::ordered() ==> forall q in lo..lo2 { !L::lt_spec(&s[lo], &s[q]) } && forall q in lo2..hi {
        L::lt_spec(&s[lo], &s[q])
    }
    ensures cell_free::<T>() ==> seq_perm(s, s0) && seq_eq_outside(s, s0, 0, n0)
    ensures cell_free::<T>() && L::ordered() ==> range_le::<T, L>(s, 0, lo, lo, hi) && range_le::<T, L>(
        s,
        lo,
        hi,
        hi,
        n0,
    )
    ensures cell_free::<T>() && L::ordered() ==> range_le::<T, L>(s, 0, lo2, lo2, hi) && range_le::<T, L>(
        s,
        lo2,
        hi,
        hi,
        n0,
    )
    ensures cell_free::<T>() && L::ordered() ==> elem_le_range::<T, L>(s, pred, lo2, hi)
    ensures cell_free::<T>() && L::ordered() ==> forall k in lo..lo2 { seq_partitioned_range::<T, L>(s, lo, k, hi) }
{
    if cell_free::<T>() {
        seq_eq_outside_refl(sb, 0, n0);
        seq_eq_outside_refl(s, 0, n0);
        seq_eq_outside_widen(s, sb, lo, hi, 0, n0);
        seq_eq_outside_refl(s0, 0, n0);
        if L::ordered() {
            select_keep_outer::<T, L>(s, sb, s0, 0, lo, hi, n0, true, pred);
            seq_eq_outside_at(s, sb, lo, hi, pred);
            equal_prefix_facts::<T, L>(less, s, pred, lo, lo2, hi);
            range_le_sub::<T, L>(s, 0, lo, lo, hi, 0, lo, lo2, hi);
            range_le_join_left::<T, L>(s, 0, lo, lo2, lo2, hi);
            range_le_sub::<T, L>(s, lo, hi, hi, n0, lo2, hi, hi, n0);
        } else {
            seq_perm_trans(s, sb, s0);
        }
        assert seq_eq_outside(s, s0, 0, n0) by {
            seq_perm_len(s, s0);
        };
    }
}

// Deterministic worst-case O(n) median-of-medians selection partitioning `v[lo0..hi0]` around index `k`.
// Used as the fallback when `sort_select`'s introselect partition budget is exhausted.
fn select_mom<T, L: SortLess<T>>(v: []mut T, lo0: usize, hi0: usize, k: usize, less: L)
    requires lo0 <= k && k < hi0 && hi0 <= v.len()
    ensures v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> seq_eq_outside(v.view(), old(v.view()), lo0 as int, hi0 as int)
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    ensures cell_free::<T>() && L::ordered() ==> seq_partitioned_range::<T, L>(
        v.view(),
        lo0 as int,
        k as int,
        hi0 as int,
    )
    decreases hi0 as int - lo0 as int
    panics if true
{
    ghost let s0 = v.view();
    seq_perm_refl(s0);
    seq_eq_outside_refl(s0, lo0 as int, hi0 as int);
    range_le_empty::<T, L>(s0, lo0 as int, lo0 as int, lo0 as int, hi0 as int);
    range_le_empty::<T, L>(s0, lo0 as int, hi0 as int, hi0 as int, hi0 as int);
    let mut lo = lo0;
    let mut hi = hi0;
    while lo < hi
        invariant lo0 <= lo && lo <= k && k < hi && hi <= hi0 && hi0 <= v.len()
        invariant v.view().len() == s0.len()
        invariant cell_free::<T>() ==> seq_eq_outside(v.view(), s0, lo0 as int, hi0 as int)
        invariant cell_free::<T>() ==> seq_perm(v.view(), s0)
        invariant cell_free::<T>() && L::ordered() ==> range_le::<T, L>(
            v.view(),
            lo0 as int,
            lo as int,
            lo as int,
            hi as int,
        )
        invariant cell_free::<T>() && L::ordered() ==> range_le::<T, L>(
            v.view(),
            lo as int,
            hi as int,
            hi as int,
            hi0 as int,
        )
        decreases hi as int - lo as int
    {
        let n = hi - lo;
        if n <= SELECT_SMALL {
            ghost let sb = v.view();
            sort_insertion(v, lo, hi, less);
            select_keep_cf::<T, L>(
                v.view(),
                sb,
                s0,
                lo0 as int,
                lo as int,
                hi as int,
                hi0 as int,
                lo as int,
                hi as int,
                false,
                0,
            );
            select_finish_sorted_cf::<T, L>(less, v.view(), lo0 as int, lo as int, k as int, hi as int, hi0 as int);
            return;
        }
        let groups = n / 5;
        let mut g: usize = 0;
        while g < groups
            invariant g <= groups && groups == n / 5 && n > SELECT_SMALL
            invariant v.view().len() == s0.len()
            invariant cell_free::<T>() ==> seq_eq_outside(v.view(), s0, lo0 as int, hi0 as int)
            invariant cell_free::<T>() ==> seq_perm(v.view(), s0)
            invariant cell_free::<T>() && L::ordered() ==> range_le::<T, L>(
                v.view(),
                lo0 as int,
                lo as int,
                lo as int,
                hi as int,
            )
            invariant cell_free::<T>() && L::ordered() ==> range_le::<T, L>(
                v.view(),
                lo as int,
                hi as int,
                hi as int,
                hi0 as int,
            )
            decreases groups as int - g as int
        {
            let glo = lo + g * 5;
            ghost let sb1 = v.view();
            sort_insertion(v, glo, glo + 5, less);
            select_keep_cf::<T, L>(
                v.view(),
                sb1,
                s0,
                lo0 as int,
                lo as int,
                hi as int,
                hi0 as int,
                glo as int,
                glo as int + 5,
                false,
                0,
            );
            ghost let sb2 = v.view();
            slice_swap(v, lo + g, glo + 2);
            swap_eq_outside_cf(sb2, v.view(), lo as int, hi as int, (lo + g) as int, (glo + 2) as int);
            select_keep_cf::<T, L>(
                v.view(),
                sb2,
                s0,
                lo0 as int,
                lo as int,
                hi as int,
                hi0 as int,
                lo as int,
                hi as int,
                false,
                0,
            );
            g += 1;
        }
        ghost let sb_mom = v.view();
        select_mom(v, lo, lo + groups, lo + groups / 2, less);
        select_keep_cf::<T, L>(
            v.view(),
            sb_mom,
            s0,
            lo0 as int,
            lo as int,
            hi as int,
            hi0 as int,
            lo as int,
            (lo + groups) as int,
            false,
            0,
        );
        ghost let sb_part = v.view();
        let (mid, _) = sort_partition_by(v, lo, hi, lo + groups / 2, less, false);
        select_keep_cf::<T, L>(
            v.view(),
            sb_part,
            s0,
            lo0 as int,
            lo as int,
            hi as int,
            hi0 as int,
            lo as int,
            hi as int,
            false,
            0,
        );
        if k == mid {
            select_finish_piv_cf::<T, L>(less, v.view(), lo0 as int, lo as int, mid as int, hi as int, hi0 as int);
            return;
        }
        if k < mid {
            select_narrow_left_cf::<T, L>(
                less,
                v.view(),
                lo0 as int,
                lo as int,
                mid as int,
                hi as int,
                hi0 as int,
                false,
                0,
            );
            hi = mid;
        } else {
            select_narrow_right_cf::<T, L>(less, v.view(), lo0 as int, lo as int, mid as int, hi as int, hi0 as int);
            lo = mid + 1;
        }
    }
}

// Introselect (`select_nth_unstable`): partitions `v` so `v[k]` holds its final sorted value with
// `v[0..k] <= v[k] <= v[k+1..]`; switches to `select_mom` after `log2(n)` unbalanced partitions.
fn sort_select<T, L: SortLess<T>>(v: []mut T, k: usize, less: L)
    requires k < v.len()
    ensures v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    ensures cell_free::<T>() && L::ordered() ==> seq_partitioned_range::<T, L>(v.view(), 0, k as int, v.view().len())
    panics if true
{
    ghost let s0 = v.view();
    let n0 = v.len();
    seq_perm_refl(s0);
    seq_eq_outside_refl(s0, 0, n0 as int);
    range_le_empty::<T, L>(s0, 0, 0, 0, n0 as int);
    range_le_empty::<T, L>(s0, 0, n0 as int, n0 as int, n0 as int);
    let mut lo: usize = 0;
    let mut hi = n0;
    let mut has_pred = false;
    let mut pred: usize = 0;
    let mut limit = 64 - (n0 as u64).leading_zeros() as u32;
    while lo < hi
        invariant lo <= k && k < hi && hi <= n0 && n0 == v.len()
        invariant !has_pred || pred < lo
        invariant v.view().len() == s0.len()
        invariant cell_free::<T>() ==> seq_perm(v.view(), s0)
        invariant cell_free::<T>() ==> seq_eq_outside(v.view(), s0, 0, n0 as int)
        invariant cell_free::<T>() && L::ordered() ==> range_le::<T, L>(v.view(), 0, lo as int, lo as int, hi as int)
        invariant cell_free::<T>() && L::ordered() ==> range_le::<T, L>(
            v.view(),
            lo as int,
            hi as int,
            hi as int,
            n0 as int,
        )
        invariant cell_free::<T>() && L::ordered() && has_pred ==> elem_le_range::<T, L>(
            v.view(),
            pred as int,
            lo as int,
            hi as int,
        )
        decreases hi as int - lo as int
    {
        let n = hi - lo;
        if n <= SELECT_SMALL {
            ghost let sb = v.view();
            sort_insertion(v, lo, hi, less);
            select_keep_cf::<T, L>(
                v.view(),
                sb,
                s0,
                0,
                lo as int,
                hi as int,
                n0 as int,
                lo as int,
                hi as int,
                has_pred,
                pred as int,
            );
            select_finish_sorted_cf::<T, L>(less, v.view(), 0, lo as int, k as int, hi as int, n0 as int);
            return;
        }
        if limit == 0 {
            ghost let sb = v.view();
            select_mom(v, lo, hi, k, less);
            select_keep_cf::<T, L>(
                v.view(),
                sb,
                s0,
                0,
                lo as int,
                hi as int,
                n0 as int,
                lo as int,
                hi as int,
                has_pred,
                pred as int,
            );
            select_widen_cf::<T, L>(v.view(), 0, lo as int, k as int, hi as int, n0 as int);
            return;
        }
        let (pi, swaps) = sort_choose_pivot(v, lo, hi, less);
        if has_pred && !less.lt(&unsafe v.ptr[pred], &unsafe v.ptr[pi]) {
            ghost let sb = v.view();
            let eq = sort_partition_equal(v, lo, hi, pi, less);
            select_eq_step_cf::<T, L>(
                less,
                v.view(),
                sb,
                s0,
                lo as int,
                (lo + eq) as int,
                hi as int,
                n0 as int,
                pred as int,
            );
            if k < lo + eq {
                select_widen_cf::<T, L>(v.view(), 0, lo as int, k as int, hi as int, n0 as int);
                return;
            }
            lo += eq;
            continue;
        }
        ghost let sb_part = v.view();
        let (mid, _) = sort_partition_by(v, lo, hi, pi, less, swaps == 0 || swaps >= SORT_PIVOT_SWAPS_MAX);
        select_keep_cf::<T, L>(
            v.view(),
            sb_part,
            s0,
            0,
            lo as int,
            hi as int,
            n0 as int,
            lo as int,
            hi as int,
            has_pred,
            pred as int,
        );
        if (mid - lo).min(hi - mid - 1) < n / 8 {
            limit -= 1;
        }
        if k == mid {
            select_finish_piv_cf::<T, L>(less, v.view(), 0, lo as int, mid as int, hi as int, n0 as int);
            return;
        }
        if k < mid {
            select_narrow_left_cf::<T, L>(
                less,
                v.view(),
                0,
                lo as int,
                mid as int,
                hi as int,
                n0 as int,
                has_pred,
                pred as int,
            );
            hi = mid;
        } else {
            select_narrow_right_cf::<T, L>(less, v.view(), 0, lo as int, mid as int, hi as int, n0 as int);
            has_pred = true;
            pred = mid;
            lo = mid + 1;
        }
    }
}

fn seq_dedup<T, S: SortSame<T>>(v: []mut T, same: S) usize
    ensures |r| r <= v.len() && v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    panics if true
{
    ghost let s0 = v.view();
    seq_perm_refl(s0);
    let n = v.len();
    if n < 2 {
        return n;
    }
    let mut w: usize = 1;
    for r in 1..n
        invariant 1 <= w && w <= r && r <= n
        invariant v.view().len() == s0.len()
        invariant cell_free::<T>() ==> seq_perm(v.view(), s0)
    {
        if !same.same(&unsafe v.ptr[w - 1], &v[r]) {
            if r != w {
                ghost let sb = v.view();
                slice_swap(v, r, w);
                perm_trans_cf(v.view(), sb, s0);
            }
            w += 1;
        }
    }
    return w;
}

const fn seq_rotate_left<T>(v: []mut T, mid: usize)
    requires mid <= v.len()
    ensures v.view() == old(v.view()).skip(mid as int).concat(old(v.view()).take(mid as int))
    ensures seq_perm(v.view(), old(v.view()))
    panics if false
{
    let n = v.len();
    if sizeof(T) == 0 || n * sizeof(T) <= ROTATE_DIRECT_BYTES || alignof(T) > 8 {
        stable_rotate_slice(v, 0, n, mid, unsafe SliceMut::<T> { ptr: null, len: 0 });
        assert v.view().subrange(0, n as int) == v.view() && old(v.view()).subrange(0, n as int) == old(v.view()) by {};
        return;
    }
    let mut stack: [u64; 512] = [0; 512];
    let buf = unsafe SliceMut::<T> { ptr: ((&mut stack[0]) as *mut u64) as *mut T, len: STABLE_STACK_BYTES / sizeof(T) };
    stable_rotate_slice(v, 0, n, mid, buf);
    assert v.view().subrange(0, n as int) == v.view() && old(v.view()).subrange(0, n as int) == old(v.view()) by {};
}

fn seq_bisect<T, P: SortProbe<T>>(v: *const T, n: usize, cmp: P) Result<usize, usize>
    ensures |r| switch r {
        Ok(i) => i < n,
        Err(i) => i <= n,
    }
    panics if true
{
    if n == 0 {
        return Err(0);
    }
    let mut base: usize = 0;
    let mut size = n;
    while size > 1
        invariant size >= 1 && base as int + size as int <= n as int
        decreases size
    {
        let half = size / 2;
        let mid = base + half;
        if cmp.probe(&unsafe v[mid]) <= 0 {
            base = mid;
        }
        size -= half;
    }
    let c = cmp.probe(&unsafe v[base]);
    if c == 0 {
        return Ok(base);
    }
    return Err(base + (c < 0) as usize);
}

extern "C" {
    fn memcpy(dst: *mut void, src: *const void, n: usize) *mut void;
    fn memmove(dst: *mut void, src: *const void, n: usize) *mut void;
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
    spec fn equiv(self: &Slice<T>, other: &Slice<T>) bool {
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

    lemma equiv_refl(a: &Slice<T>) {
        seq_equiv_refl(a.view());
    }

    lemma equiv_sym(a: &Slice<T>, b: &Slice<T>) {
        seq_equiv_sym(a.view(), b.view());
    }

    lemma equiv_trans(a: &Slice<T>, b: &Slice<T>, c: &Slice<T>) {
        seq_equiv_trans(a.view(), b.view(), c.view());
    }
}

extend<T: Ord> Slice<T> as Ord {
    spec fn less(self: &Slice<T>, other: &Slice<T>) bool {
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

    lemma less_irrefl(a: &Slice<T>) {
        seq_less_irrefl(a.view());
    }

    lemma less_trans(a: &Slice<T>, b: &Slice<T>, c: &Slice<T>) {
        seq_less_trans(a.view(), b.view(), c.view());
    }

    lemma less_total(a: &Slice<T>, b: &Slice<T>) {
        seq_less_total(a.view(), b.view());
    }

    lemma less_equiv(a: &Slice<T>, b: &Slice<T>, c: &Slice<T>) {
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

const SIMD_POP4: [u8; 16] = [0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4];
const SIMD_PERM4_32: [u8; 256] = [
    0,
    1,
    2,
    3,
    4,
    5,
    6,
    7,
    8,
    9,
    10,
    11,
    12,
    13,
    14,
    15,
    0,
    1,
    2,
    3,
    4,
    5,
    6,
    7,
    8,
    9,
    10,
    11,
    12,
    13,
    14,
    15,
    4,
    5,
    6,
    7,
    0,
    1,
    2,
    3,
    8,
    9,
    10,
    11,
    12,
    13,
    14,
    15,
    0,
    1,
    2,
    3,
    4,
    5,
    6,
    7,
    8,
    9,
    10,
    11,
    12,
    13,
    14,
    15,
    8,
    9,
    10,
    11,
    0,
    1,
    2,
    3,
    4,
    5,
    6,
    7,
    12,
    13,
    14,
    15,
    0,
    1,
    2,
    3,
    8,
    9,
    10,
    11,
    4,
    5,
    6,
    7,
    12,
    13,
    14,
    15,
    4,
    5,
    6,
    7,
    8,
    9,
    10,
    11,
    0,
    1,
    2,
    3,
    12,
    13,
    14,
    15,
    0,
    1,
    2,
    3,
    4,
    5,
    6,
    7,
    8,
    9,
    10,
    11,
    12,
    13,
    14,
    15,
    12,
    13,
    14,
    15,
    0,
    1,
    2,
    3,
    4,
    5,
    6,
    7,
    8,
    9,
    10,
    11,
    0,
    1,
    2,
    3,
    12,
    13,
    14,
    15,
    4,
    5,
    6,
    7,
    8,
    9,
    10,
    11,
    4,
    5,
    6,
    7,
    12,
    13,
    14,
    15,
    0,
    1,
    2,
    3,
    8,
    9,
    10,
    11,
    0,
    1,
    2,
    3,
    4,
    5,
    6,
    7,
    12,
    13,
    14,
    15,
    8,
    9,
    10,
    11,
    8,
    9,
    10,
    11,
    12,
    13,
    14,
    15,
    0,
    1,
    2,
    3,
    4,
    5,
    6,
    7,
    0,
    1,
    2,
    3,
    8,
    9,
    10,
    11,
    12,
    13,
    14,
    15,
    4,
    5,
    6,
    7,
    4,
    5,
    6,
    7,
    8,
    9,
    10,
    11,
    12,
    13,
    14,
    15,
    0,
    1,
    2,
    3,
    0,
    1,
    2,
    3,
    4,
    5,
    6,
    7,
    8,
    9,
    10,
    11,
    12,
    13,
    14,
    15,
];
const SIMD_PERM4_16: [u8; 128] = [
    0,
    1,
    2,
    3,
    4,
    5,
    6,
    7,
    0,
    1,
    2,
    3,
    4,
    5,
    6,
    7,
    2,
    3,
    0,
    1,
    4,
    5,
    6,
    7,
    0,
    1,
    2,
    3,
    4,
    5,
    6,
    7,
    4,
    5,
    0,
    1,
    2,
    3,
    6,
    7,
    0,
    1,
    4,
    5,
    2,
    3,
    6,
    7,
    2,
    3,
    4,
    5,
    0,
    1,
    6,
    7,
    0,
    1,
    2,
    3,
    4,
    5,
    6,
    7,
    6,
    7,
    0,
    1,
    2,
    3,
    4,
    5,
    0,
    1,
    6,
    7,
    2,
    3,
    4,
    5,
    2,
    3,
    6,
    7,
    0,
    1,
    4,
    5,
    0,
    1,
    2,
    3,
    6,
    7,
    4,
    5,
    4,
    5,
    6,
    7,
    0,
    1,
    2,
    3,
    0,
    1,
    4,
    5,
    6,
    7,
    2,
    3,
    2,
    3,
    4,
    5,
    6,
    7,
    0,
    1,
    0,
    1,
    2,
    3,
    4,
    5,
    6,
    7,
];

spec fn simd_val_eq<T>(a: T, b: T) bool {
    return Seq::<T>::empty().push(a) == Seq::<T>::empty().push(b);
}

@always_inline
const fn simd_f32_key_scalar(x: f32) u32
    ensures |r| r == if x.to_bits() >> 31 != 0 {
        x.to_bits() ^ 0xFFFF_FFFFu32
    } else {
        x.to_bits() ^ 0x8000_0000u32
    }
    panics if false
{
    let b = x.to_bits();
    if b >> 31 != 0 {
        return b ^ 0xFFFF_FFFFu32;
    }
    return b ^ 0x8000_0000u32;
}

@always_inline
const fn simd_f32_from_key_scalar(k: u32) f32
    ensures |r| simd_f32_key_scalar(r) == k
    panics if false
{
    if k >> 31 != 0 {
        return f32::from_bits(k ^ 0x8000_0000u32);
    }
    return f32::from_bits(k ^ 0xFFFF_FFFFu32);
}

@always_inline
const fn simd_f64_key_scalar(x: f64) u64
    ensures |r| r == if x.to_bits() >> 63 != 0 {
        x.to_bits() ^ 0xFFFF_FFFF_FFFF_FFFFu64
    } else {
        x.to_bits() ^ 0x8000_0000_0000_0000u64
    }
    panics if false
{
    let b = x.to_bits();
    if b >> 63 != 0 {
        return b ^ 0xFFFF_FFFF_FFFF_FFFFu64;
    }
    return b ^ 0x8000_0000_0000_0000u64;
}

@always_inline
const fn simd_f64_from_key_scalar(k: u64) f64
    ensures |r| simd_f64_key_scalar(r) == k
    panics if false
{
    if k >> 63 != 0 {
        return f64::from_bits(k ^ 0x8000_0000_0000_0000u64);
    }
    return f64::from_bits(k ^ 0xFFFF_FFFF_FFFF_FFFFu64);
}

lemma f32_key_bitmask(b: u32)
    ensures (b ^ ((b as i32 >> 31) as u32 >> 1 | 0x8000_0000u32)) == if b >> 31 != 0 {
        b ^ 0xFFFF_FFFFu32
    } else {
        b ^ 0x8000_0000u32
    }
{}

lemma f32_unkey_bitmask(k: u32)
    ensures (k ^ (((k as i32 >> 31) as u32 ^ 0xFFFF_FFFFu32) >> 1 | 0x8000_0000u32)) == if k >> 31 != 0 {
        k ^ 0x8000_0000u32
    } else {
        k ^ 0xFFFF_FFFFu32
    }
{}

lemma f64_key_bitmask(b: u64)
    ensures (b ^ ((b as i64 >> 63) as u64 >> 1 | 0x8000_0000_0000_0000u64)) == if b >> 63 != 0 {
        b ^ 0xFFFF_FFFF_FFFF_FFFFu64
    } else {
        b ^ 0x8000_0000_0000_0000u64
    }
{}

lemma f64_unkey_bitmask(k: u64)
    ensures (k ^ (((k as i64 >> 63) as u64 ^ 0xFFFF_FFFF_FFFF_FFFFu64) >> 1 | 0x8000_0000_0000_0000u64)) == if k >> 63 != 0 {
        k ^ 0x8000_0000_0000_0000u64
    } else {
        k ^ 0xFFFF_FFFF_FFFF_FFFFu64
    }
{}

@always_inline
const fn simd_f32_to_key(v: Simd<f32, 4>) Simd<u32, 4>
    ensures |r| r[0] == simd_f32_key_scalar(v[0]) && r[1] == simd_f32_key_scalar(v[1]) && r[2] == simd_f32_key_scalar(
        v[2],
    ) && r[3] == simd_f32_key_scalar(v[3])
    panics if false
{
    let b = v.to_bits();
    let s = b.bitcast::<i32, 4>().wrapping_shr(Simd::<i32, 4>::splat(31));
    let mask = s.bitcast::<u32, 4>().wrapping_shr(Simd::<u32, 4>::splat(1)) | Simd::<u32, 4>::splat(0x8000_0000u32);
    f32_key_bitmask(b[0]);
    f32_key_bitmask(b[1]);
    f32_key_bitmask(b[2]);
    f32_key_bitmask(b[3]);
    return b ^ mask;
}

@always_inline
const fn simd_f32_from_key(k: Simd<u32, 4>) Simd<f32, 4>
    ensures |r| simd_f32_key_scalar(r[0]) == k[0] && simd_f32_key_scalar(r[1]) == k[1] && simd_f32_key_scalar(r[2]) == k[2] && simd_f32_key_scalar(
        r[3],
    ) == k[3]
    panics if false
{
    let s = k.bitcast::<i32, 4>().wrapping_shr(Simd::<i32, 4>::splat(31));
    let inv = s.bitcast::<u32, 4>() ^ Simd::<u32, 4>::splat(0xFFFF_FFFFu32);
    let mask = inv.wrapping_shr(Simd::<u32, 4>::splat(1)) | Simd::<u32, 4>::splat(0x8000_0000u32);
    f32_unkey_bitmask(k[0]);
    f32_unkey_bitmask(k[1]);
    f32_unkey_bitmask(k[2]);
    f32_unkey_bitmask(k[3]);
    return Simd::<f32, 4>::from_bits(k ^ mask);
}

@always_inline
const fn simd_f64_to_key(v: Simd<f64, 2>) Simd<u64, 2>
    ensures |r| r[0] == simd_f64_key_scalar(v[0]) && r[1] == simd_f64_key_scalar(v[1])
    panics if false
{
    let b = v.to_bits();
    let s = b.bitcast::<i64, 2>().wrapping_shr(Simd::<i64, 2>::splat(63));
    let mask = s.bitcast::<u64, 2>().wrapping_shr(Simd::<u64, 2>::splat(1)) | Simd::<u64, 2>::splat(
        0x8000_0000_0000_0000u64,
    );
    f64_key_bitmask(b[0]);
    f64_key_bitmask(b[1]);
    return b ^ mask;
}

@always_inline
const fn simd_f64_from_key(k: Simd<u64, 2>) Simd<f64, 2>
    ensures |r| simd_f64_key_scalar(r[0]) == k[0] && simd_f64_key_scalar(r[1]) == k[1]
    panics if false
{
    let s = k.bitcast::<i64, 2>().wrapping_shr(Simd::<i64, 2>::splat(63));
    let inv = s.bitcast::<u64, 2>() ^ Simd::<u64, 2>::splat(0xFFFF_FFFF_FFFF_FFFFu64);
    let mask = inv.wrapping_shr(Simd::<u64, 2>::splat(1)) | Simd::<u64, 2>::splat(0x8000_0000_0000_0000u64);
    f64_unkey_bitmask(k[0]);
    f64_unkey_bitmask(k[1]);
    return Simd::<f64, 2>::from_bits(k ^ mask);
}

interface SimdMax: SimdInt + Ord + Copy {
    spec fn max_spec() Self;
    const fn max_value() Self
        ensures |r| r == Self::max_spec()
        panics if false;
    lemma max_is_top(x: Self, m: Self)
        requires m == Self::max_spec()
        ensures !Self::less(&m, &x);
    lemma max_antisym(a: Self, b: Self)
        requires !Self::less(&a, &b) && !Self::less(&b, &a)
        ensures a == b;
}

extend i8 as SimdMax {
    spec fn max_spec() i8 {
        return i8::MAX;
    }
    pub const fn max_value() i8 {
        return i8::MAX;
    }
    lemma max_is_top(x: i8, m: i8) {}
    lemma max_antisym(a: i8, b: i8) {}
}
extend i16 as SimdMax {
    spec fn max_spec() i16 {
        return i16::MAX;
    }
    pub const fn max_value() i16 {
        return i16::MAX;
    }
    lemma max_is_top(x: i16, m: i16) {}
    lemma max_antisym(a: i16, b: i16) {}
}
extend i32 as SimdMax {
    spec fn max_spec() i32 {
        return i32::MAX;
    }
    pub const fn max_value() i32 {
        return i32::MAX;
    }
    lemma max_is_top(x: i32, m: i32) {}
    lemma max_antisym(a: i32, b: i32) {}
}
extend i64 as SimdMax {
    spec fn max_spec() i64 {
        return i64::MAX;
    }
    pub const fn max_value() i64 {
        return i64::MAX;
    }
    lemma max_is_top(x: i64, m: i64) {}
    lemma max_antisym(a: i64, b: i64) {}
}
extend u8 as SimdMax {
    spec fn max_spec() u8 {
        return u8::MAX;
    }
    pub const fn max_value() u8 {
        return u8::MAX;
    }
    lemma max_is_top(x: u8, m: u8) {}
    lemma max_antisym(a: u8, b: u8) {}
}
extend u16 as SimdMax {
    spec fn max_spec() u16 {
        return u16::MAX;
    }
    pub const fn max_value() u16 {
        return u16::MAX;
    }
    lemma max_is_top(x: u16, m: u16) {}
    lemma max_antisym(a: u16, b: u16) {}
}
extend u32 as SimdMax {
    spec fn max_spec() u32 {
        return u32::MAX;
    }
    pub const fn max_value() u32 {
        return u32::MAX;
    }
    lemma max_is_top(x: u32, m: u32) {}
    lemma max_antisym(a: u32, b: u32) {}
}
extend u64 as SimdMax {
    spec fn max_spec() u64 {
        return u64::MAX;
    }
    pub const fn max_value() u64 {
        return u64::MAX;
    }
    lemma max_is_top(x: u64, m: u64) {}
    lemma max_antisym(a: u64, b: u64) {}
}

interface SimdOrder<T: SimdElement + Ord + Copy, K: SimdMax, const N: usize>: Copy {
    spec fn to_key_spec(x: T) K;
    spec fn key_max_spec() K;
    const fn to_key(self: Self, x: T) K
        ensures |r| r == Self::to_key_spec(x)
        panics if false;
    const fn from_key(self: Self, k: K) T
        ensures |r| Self::to_key_spec(r) == k
        panics if false;
    const fn key_max(self: Self) K
        ensures |r| r == Self::key_max_spec()
        panics if false;
    const fn v_to_key(self: Self, v: Simd<T, N>) Simd<K, N>
        ensures |r| forall i in 0..N { r[i] == Self::to_key_spec(v[i]) }
        panics if false;
    const fn v_from_key(self: Self, k: Simd<K, N>) Simd<T, N>
        ensures |r| forall i in 0..N { Self::to_key_spec(r[i]) == k[i] }
        panics if false;
    lemma key_lt(self: Self, a: T, b: T, ka: K, kb: K)
        requires ka == Self::to_key_spec(a) && kb == Self::to_key_spec(b)
        ensures K::less(&ka, &kb) == T::less(&a, &b);
    lemma key_injective(self: Self, a: T, b: T)
        requires Self::to_key_spec(a) == Self::to_key_spec(b)
        ensures simd_val_eq(a, b);
    lemma key_is_max(self: Self, x: T, km: K, kx: K)
        requires km == Self::key_max_spec() && kx == Self::to_key_spec(x)
        ensures !K::less(&km, &kx);
}

@derive(Copy)
// Identity `SimdOrder` for signed/unsigned integer lanes, holding `max_val` as the padding sentinel.
struct SimdIntOrder<T: Copy, const N: usize> {
    max_val: T, // sentinel value padded into partial tail lanes so they sort to the high end
}

extend<T: SimdMax, const N: usize> SimdIntOrder<T, N> as SimdOrder<T, T, N> {
    spec fn to_key_spec(x: T) T {
        return x;
    }

    spec fn key_max_spec() T {
        return T::max_spec();
    }

    @always_inline
    pub const fn to_key(self: Self, x: T) T {
        return x;
    }

    @always_inline
    pub const fn from_key(self: Self, k: T) T {
        return k;
    }

    @always_inline
    pub const fn key_max(self: Self) T {
        return T::max_value();
    }

    @always_inline
    pub const fn v_to_key(self: Self, v: Simd<T, N>) Simd<T, N> {
        return v;
    }

    @always_inline
    pub const fn v_from_key(self: Self, k: Simd<T, N>) Simd<T, N> {
        return k;
    }

    lemma key_lt(self: Self, a: T, b: T, ka: T, kb: T) {}

    lemma key_injective(self: Self, a: T, b: T) {}

    lemma key_is_max(self: Self, x: T, km: T, kx: T) {
        T::max_is_top(x, km);
    }
}

lemma simd_f32_to_key_all(v: Simd<f32, 4>, r: Simd<u32, 4>)
    requires r[0] == simd_f32_key_scalar(v[0])
    requires r[1] == simd_f32_key_scalar(v[1])
    requires r[2] == simd_f32_key_scalar(v[2])
    requires r[3] == simd_f32_key_scalar(v[3])
    ensures forall i in 0..4usize { r[i] == simd_f32_key_scalar(v[i]) }
{
    let mut j: usize = 0;
    while j < 4
        invariant j <= 4
        invariant forall q in 0..j { r[q] == simd_f32_key_scalar(v[q]) }
        decreases 4 - j
    {
        if j == 0 {
            assert r[0] == simd_f32_key_scalar(v[0]) by {};
        } else if j == 1 {
            assert r[1] == simd_f32_key_scalar(v[1]) by {};
        } else if j == 2 {
            assert r[2] == simd_f32_key_scalar(v[2]) by {};
        } else {
            assert r[3] == simd_f32_key_scalar(v[3]) by {};
        }
        j += 1;
    }
}

lemma simd_f32_from_key_all(k: Simd<u32, 4>, r: Simd<f32, 4>)
    requires simd_f32_key_scalar(r[0]) == k[0]
    requires simd_f32_key_scalar(r[1]) == k[1]
    requires simd_f32_key_scalar(r[2]) == k[2]
    requires simd_f32_key_scalar(r[3]) == k[3]
    ensures forall i in 0..4usize { simd_f32_key_scalar(r[i]) == k[i] }
{
    let mut j: usize = 0;
    while j < 4
        invariant j <= 4
        invariant forall q in 0..j { simd_f32_key_scalar(r[q]) == k[q] }
        decreases 4 - j
    {
        if j == 0 {
            assert simd_f32_key_scalar(r[0]) == k[0] by {};
        } else if j == 1 {
            assert simd_f32_key_scalar(r[1]) == k[1] by {};
        } else if j == 2 {
            assert simd_f32_key_scalar(r[2]) == k[2] by {};
        } else {
            assert simd_f32_key_scalar(r[3]) == k[3] by {};
        }
        j += 1;
    }
}

lemma simd_f64_to_key_all(v: Simd<f64, 2>, r: Simd<u64, 2>)
    requires r[0] == simd_f64_key_scalar(v[0]) && r[1] == simd_f64_key_scalar(v[1])
    ensures forall i in 0..2usize { r[i] == simd_f64_key_scalar(v[i]) }
{
    let mut j: usize = 0;
    while j < 2
        invariant j <= 2
        invariant forall q in 0..j { r[q] == simd_f64_key_scalar(v[q]) }
        decreases 2 - j
    {
        if j == 0 {
            assert r[0] == simd_f64_key_scalar(v[0]) by {};
        } else {
            assert r[1] == simd_f64_key_scalar(v[1]) by {};
        }
        j += 1;
    }
}

lemma simd_f64_from_key_all(k: Simd<u64, 2>, r: Simd<f64, 2>)
    requires simd_f64_key_scalar(r[0]) == k[0] && simd_f64_key_scalar(r[1]) == k[1]
    ensures forall i in 0..2usize { simd_f64_key_scalar(r[i]) == k[i] }
{
    let mut j: usize = 0;
    while j < 2
        invariant j <= 2
        invariant forall q in 0..j { simd_f64_key_scalar(r[q]) == k[q] }
        decreases 2 - j
    {
        if j == 0 {
            assert simd_f64_key_scalar(r[0]) == k[0] by {};
        } else {
            assert simd_f64_key_scalar(r[1]) == k[1] by {};
        }
        j += 1;
    }
}

@derive(Copy)
// Order-preserving `SimdOrder<f32, u32, 4>` mapping IEEE-754 `f32` lanes bijectively to `u32` keys.
struct SimdF32Order {}

extend SimdF32Order as SimdOrder<f32, u32, 4> {
    spec fn to_key_spec(x: f32) u32 {
        return simd_f32_key_scalar(x);
    }

    spec fn key_max_spec() u32 {
        return u32::MAX;
    }

    @always_inline
    pub const fn to_key(self: Self, x: f32) u32 {
        return simd_f32_key_scalar(x);
    }

    @always_inline
    pub const fn from_key(self: Self, k: u32) f32 {
        return simd_f32_from_key_scalar(k);
    }

    @always_inline
    pub const fn key_max(self: Self) u32 {
        return u32::MAX;
    }

    @always_inline
    pub const fn v_to_key(self: Self, v: Simd<f32, 4>) Simd<u32, 4> {
        let r = simd_f32_to_key(v);
        simd_f32_to_key_all(v, r);
        return r;
    }

    @always_inline
    pub const fn v_from_key(self: Self, k: Simd<u32, 4>) Simd<f32, 4> {
        let r = simd_f32_from_key(k);
        simd_f32_from_key_all(k, r);
        return r;
    }

    lemma key_lt(self: Self, a: f32, b: f32, ka: u32, kb: u32) {}

    lemma key_injective(self: Self, a: f32, b: f32) {
        assert a.to_bits() == b.to_bits() by {};
        assert simd_val_eq(f32::from_bits(a.to_bits()), a) && simd_val_eq(f32::from_bits(b.to_bits()), b) by {};
    }

    lemma key_is_max(self: Self, x: f32, km: u32, kx: u32) {}
}

@derive(Copy)
// Order-preserving `SimdOrder<f64, u64, 2>` mapping IEEE-754 `f64` lanes bijectively to `u64` keys.
struct SimdF64Order {}

extend SimdF64Order as SimdOrder<f64, u64, 2> {
    spec fn to_key_spec(x: f64) u64 {
        return simd_f64_key_scalar(x);
    }

    spec fn key_max_spec() u64 {
        return u64::MAX;
    }

    @always_inline
    pub const fn to_key(self: Self, x: f64) u64 {
        return simd_f64_key_scalar(x);
    }

    @always_inline
    pub const fn from_key(self: Self, k: u64) f64 {
        return simd_f64_from_key_scalar(k);
    }

    @always_inline
    pub const fn key_max(self: Self) u64 {
        return u64::MAX;
    }

    @always_inline
    pub const fn v_to_key(self: Self, v: Simd<f64, 2>) Simd<u64, 2> {
        let r = simd_f64_to_key(v);
        simd_f64_to_key_all(v, r);
        return r;
    }

    @always_inline
    pub const fn v_from_key(self: Self, k: Simd<u64, 2>) Simd<f64, 2> {
        let r = simd_f64_from_key(k);
        simd_f64_from_key_all(k, r);
        return r;
    }

    lemma key_lt(self: Self, a: f64, b: f64, ka: u64, kb: u64) {}

    lemma key_injective(self: Self, a: f64, b: f64) {
        assert a.to_bits() == b.to_bits() by {};
        assert simd_val_eq(f64::from_bits(a.to_bits()), a) && simd_val_eq(f64::from_bits(b.to_bits()), b) by {};
    }

    lemma key_is_max(self: Self, x: f64, km: u64, kx: u64) {}
}

lemma simd_sorted_vec_found_gt<T: SimdElement + Ord + Copy, K: SimdMax, const N: usize, O: SimdOrder<T, K, N>>(
    s: Seq<T>,
    lo: usize,
    hi: usize,
    i: usize,
    va: Simd<T, N>,
    vb: Simd<T, N>,
    a: Simd<K, N>,
    b: Simd<K, N>,
    gt: Mask<N>,
    ord: O,
)
    requires lo <= i && i <= hi && hi - i > N && hi <= s.len() as usize
    requires forall j in 0..N { va[j] == s[(i + j) as int] && vb[j] == s[(i + 1 + j) as int] }
    requires forall j in 0..N { a[j] == O::to_key_spec(va[j]) && b[j] == O::to_key_spec(vb[j]) }
    requires forall j in 0..N { gt.get(j) == K::less(&b[j], &a[j]) }
    requires exists j in 0..N { gt.get(j) }
    ensures !seq_sorted_range::<T, OrdLess<T>>(s, lo as int, hi as int)
{
    let mut j: usize = 0;
    while j < N
        invariant j <= N
        invariant forall t in 0..j { !gt.get(t) }
        decreases N - j
    {
        if gt.get(j) {
            ord.key_lt(vb[j], va[j], b[j], a[j]);
            seq_sorted_range_not_at::<T>(s, lo as int, hi as int, (i + j) as int);
            return;
        }
        j += 1;
    }
}

lemma simd_sorted_vec_step<T: SimdElement + Ord + Copy, K: SimdMax, const N: usize, O: SimdOrder<T, K, N>>(
    s: Seq<T>,
    lo: usize,
    hi: usize,
    i: usize,
    va: Simd<T, N>,
    vb: Simd<T, N>,
    a: Simd<K, N>,
    b: Simd<K, N>,
    gt: Mask<N>,
    ord: O,
)
    requires lo <= i && i <= hi && hi - i > N && hi <= s.len() as usize
    requires forall q in lo as int..i as int { !T::less(&s[q + 1], &s[q]) }
    requires forall j in 0..N { va[j] == s[(i + j) as int] && vb[j] == s[(i + 1 + j) as int] }
    requires forall j in 0..N { a[j] == O::to_key_spec(va[j]) && b[j] == O::to_key_spec(vb[j]) }
    requires forall j in 0..N { gt.get(j) == K::less(&b[j], &a[j]) }
    requires forall j in 0..N { !gt.get(j) }
    ensures forall q in lo as int..(i + N) as int { !T::less(&s[q + 1], &s[q]) }
{
    let mut j: usize = 0;
    while j < N
        invariant j <= N
        invariant forall q in lo as int..(i + j) as int { !T::less(&s[q + 1], &s[q]) }
        decreases N - j
    {
        ord.key_lt(vb[j], va[j], b[j], a[j]);
        j += 1;
    }
}

const fn simd_is_sorted_vec<T: SimdElement + Ord + Copy, K: SimdMax, const N: usize, O: SimdOrder<T, K, N>>(
    v: []T,
    lo: usize,
    hi: usize,
    ord: O,
) bool
    requires lo <= hi && hi <= v.len()
    ensures |r| r == seq_sorted_range::<T, OrdLess<T>>(v.view(), lo as int, hi as int)
    panics if false
{
    let mut i = lo;
    while hi - i > N
        invariant lo <= i && i <= hi
        invariant forall q in lo as int..i as int { !T::less(&v.view()[q + 1], &v.view()[q]) }
        decreases hi - i
    {
        let va = unsafe load_unaligned::<T, N>(v.ptr + i);
        let vb = unsafe load_unaligned::<T, N>(v.ptr + i + 1);
        let a = ord.v_to_key(va);
        let b = ord.v_to_key(vb);
        let gt = a.greater_than(b);
        if gt.any() {
            simd_sorted_vec_found_gt(v.view(), lo, hi, i, va, vb, a, b, gt, ord);
            return false;
        }
        simd_sorted_vec_step(v.view(), lo, hi, i, va, vb, a, b, gt, ord);
        i += N;
    }
    while hi - i > 1
        invariant lo <= i && i <= hi
        invariant forall q in lo as int..i as int { !T::less(&v.view()[q + 1], &v.view()[q]) }
        decreases hi - i
    {
        let a = unsafe v.ptr[i];
        let b = unsafe v.ptr[i + 1];
        let ka = ord.to_key(a);
        let kb = ord.to_key(b);
        ord.key_lt(b, a, kb, ka);
        if ka > kb {
            seq_sorted_range_not_at::<T>(v.view(), lo as int, hi as int, i as int);
            return false;
        }
        i += 1;
    }
    seq_sorted_range_from_adj::<T>(v.view(), lo as int, hi as int);
    return true;
}

@always_inline
const fn simd_is_sorted_mut_vec<T: SimdElement + Ord + Copy, K: SimdMax, const N: usize, O: SimdOrder<T, K, N>>(
    v: []mut T,
    lo: usize,
    hi: usize,
    ord: O,
) bool
    requires lo <= hi && hi <= v.len()
    ensures |r| v.view() == old(v.view()) && r == seq_sorted_range::<T, OrdLess<T>>(v.view(), lo as int, hi as int)
    panics if false
{
    return simd_is_sorted_vec::<T, K, N, O>(unsafe Slice::<T> { ptr: v.ptr, len: v.len }, lo, hi, ord);
}

spec fn simd_seq_rec<K: SimdElement, const N: usize>(v: Simd<K, N>, k: int) Seq<K>
    requires 0 <= k && k <= N as int
    decreases k
{
    if k <= 0 {
        return Seq::<K>::empty();
    }
    return simd_seq_rec(v, k - 1).push(v[(k - 1) as usize]);
}

spec fn simd_seq<K: SimdElement, const N: usize>(v: Simd<K, N>) Seq<K> {
    return simd_seq_rec(v, N as int);
}

lemma simd_seq_props<K: SimdElement, const N: usize>(v: Simd<K, N>)
    ensures simd_seq(v).len() == N as int
    ensures forall i in 0..N as int { simd_seq(v)[i] == v[i as usize] }
{
    let mut k: int = 0;
    while k < N as int
        invariant 0 <= k && k <= N as int
        invariant simd_seq_rec(v, k).len() == k
        invariant forall i in 0..k { simd_seq_rec(v, k)[i] == v[i as usize] }
        decreases N as int - k
    {
        assert simd_seq_rec(v, k + 1) == simd_seq_rec(v, k).push(v[k as usize]) by {};
        k += 1;
    }
}

spec fn seq_cx_pair<K: Ord>(a: Seq<K>, b: Seq<K>, lo: Seq<K>, hi: Seq<K>) bool {
    return a.len() == b.len() && lo.len() == a.len() && hi.len() == a.len() && forall i in 0..a.len() as int {
        lo[i] == a[i] && hi[i] == b[i] && !K::less(&b[i], &a[i]) || lo[i] == b[i] && hi[i] == a[i] && !K::less(
            &a[i],
            &b[i],
        )
    };
}

lemma simd_minmax_cx<K: SimdMax, const N: usize>(a: Simd<K, N>, b: Simd<K, N>, lo: Simd<K, N>, hi: Simd<K, N>)
    requires forall i in 0..N {
        lo[i] == if K::less(&a[i], &b[i]) {
            a[i]
        } else {
            b[i]
        } && hi[i] == if K::less(&a[i], &b[i]) {
            b[i]
        } else {
            a[i]
        }
    }
    ensures seq_cx_pair(simd_seq(a), simd_seq(b), simd_seq(lo), simd_seq(hi))
{
    simd_seq_props(a);
    simd_seq_props(b);
    simd_seq_props(lo);
    simd_seq_props(hi);
    let mut i: int = 0;
    while i < N as int
        invariant 0 <= i && i <= N as int
        invariant forall q in 0..i {
            simd_seq(lo)[q] == simd_seq(a)[q] && simd_seq(hi)[q] == simd_seq(b)[q] && !K::less(
                &simd_seq(b)[q],
                &simd_seq(a)[q],
            ) || simd_seq(lo)[q] == simd_seq(b)[q] && simd_seq(hi)[q] == simd_seq(a)[q] && !K::less(
                &simd_seq(a)[q],
                &simd_seq(b)[q],
            )
        }
        decreases N as int - i
    {
        let ai = a[i as usize];
        let bi = b[i as usize];
        if K::less(&ai, &bi) {
            K::less_irrefl(&ai);
            if K::less(&bi, &ai) {
                K::less_trans(&ai, &bi, &ai);
            }
        }
        i += 1;
    }
}

lemma seq_cx_pair_concat<K: Ord>(
    a1: Seq<K>,
    a2: Seq<K>,
    b1: Seq<K>,
    b2: Seq<K>,
    lo1: Seq<K>,
    lo2: Seq<K>,
    hi1: Seq<K>,
    hi2: Seq<K>,
)
    requires seq_cx_pair(a1, b1, lo1, hi1) && seq_cx_pair(a2, b2, lo2, hi2)
    ensures seq_cx_pair(a1.concat(a2), b1.concat(b2), lo1.concat(lo2), hi1.concat(hi2))
{
    let n1 = a1.len() as int;
    let n = n1 + a2.len() as int;
    let a = a1.concat(a2);
    let b = b1.concat(b2);
    let lo = lo1.concat(lo2);
    let hi = hi1.concat(hi2);
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n
        invariant forall q in 0..i {
            lo[q] == a[q] && hi[q] == b[q] && !K::less(&b[q], &a[q]) || lo[q] == b[q] && hi[q] == a[q] && !K::less(
                &a[q],
                &b[q],
            )
        }
        decreases n - i
    {
        if i < n1 {
            assert a[i] == a1[i] && b[i] == b1[i] && lo[i] == lo1[i] && hi[i] == hi1[i] by {};
        } else {
            assert a[i] == a2[i - n1] && b[i] == b2[i - n1] && lo[i] == lo2[i - n1] && hi[i] == hi2[i - n1] by {};
        }
        i += 1;
    }
}

lemma seq_cx_pair_count<K: Ord>(a: Seq<K>, b: Seq<K>, lo: Seq<K>, hi: Seq<K>, x: K)
    requires seq_cx_pair(a, b, lo, hi)
    ensures seq_count(lo, x) + seq_count(hi, x) == seq_count(a, x) + seq_count(b, x)
    decreases a.len()
{
    let n = a.len();
    if n > 0 {
        seq_cx_pair_count(a.take(n - 1), b.take(n - 1), lo.take(n - 1), hi.take(n - 1), x);
    }
}

lemma seq_cx_pair_perm<K: Ord>(a: Seq<K>, b: Seq<K>, lo: Seq<K>, hi: Seq<K>)
    requires seq_cx_pair(a, b, lo, hi)
    ensures seq_perm(lo.concat(hi), a.concat(b))
{
    let l = lo.concat(hi);
    let r = a.concat(b);
    let n = l.len();
    let mut k: int = 0;
    while k < n
        invariant 0 <= k && k <= n
        invariant forall q in 0..k {
            seq_count(l, l[q]) == seq_count(r, l[q]) && seq_count(l, r[q]) == seq_count(r, r[q])
        }
        decreases n - k
    {
        seq_count_concat(lo, hi, l[k]);
        seq_count_concat(a, b, l[k]);
        seq_cx_pair_count(a, b, lo, hi, l[k]);
        seq_count_concat(lo, hi, r[k]);
        seq_count_concat(a, b, r[k]);
        seq_cx_pair_count(a, b, lo, hi, r[k]);
        k += 1;
    }
    seq_perm_intro(l, r);
}

spec fn seq_is_rev<K>(r: Seq<K>, s: Seq<K>) bool {
    return r.len() == s.len() && forall i in 0..s.len() as int { r[i] == s[s.len() - 1 - i] };
}

lemma seq_is_rev_concat<K>(r1: Seq<K>, r2: Seq<K>, s1: Seq<K>, s2: Seq<K>)
    requires seq_is_rev(r1, s2) && seq_is_rev(r2, s1)
    ensures seq_is_rev(r1.concat(r2), s1.concat(s2))
{
    let n1 = s1.len() as int;
    let n2 = s2.len() as int;
    let r = r1.concat(r2);
    let s = s1.concat(s2);
    let mut i: int = 0;
    while i < n1 + n2
        invariant 0 <= i && i <= n1 + n2
        invariant forall q in 0..i { r[q] == s[n1 + n2 - 1 - q] }
        decreases n1 + n2 - i
    {
        if i < n2 {
            assert r[i] == r1[i] && r1[i] == s2[n2 - 1 - i] && s[n1 + n2 - 1 - i] == s2[n2 - 1 - i] by {};
        } else {
            assert r[i] == r2[i - n2] && r2[i - n2] == s1[n1 - 1 - (i - n2)] && s[n1 + n2 - 1 - i] == s1[n1 + n2 - 1 - i] by {};
        }
        i += 1;
    }
}

lemma seq_rev_count<K>(r: Seq<K>, s: Seq<K>, x: K)
    requires seq_is_rev(r, s)
    ensures seq_count(r, x) == seq_count(s, x)
    decreases s.len()
{
    let n = s.len();
    if n > 0 {
        let r0 = r.take(n - 1);
        let s1 = s.skip(1);
        assert seq_is_rev(r0, s1) by {};
        seq_rev_count(r0, s1, x);
        let h = s.take(1);
        assert s == h.concat(s1) by {};
        seq_count_concat(h, s1, x);
        assert h == Seq::<K>::empty().push(s[0]) by {};
        seq_count_push(Seq::<K>::empty(), s[0], x);
        assert r[n - 1] == s[0] by {};
    }
}

lemma seq_rev_perm<K>(r: Seq<K>, s: Seq<K>)
    requires seq_is_rev(r, s)
    ensures seq_perm(r, s)
{
    let n = s.len();
    let mut k: int = 0;
    while k < n
        invariant 0 <= k && k <= n
        invariant forall q in 0..k {
            seq_count(r, r[q]) == seq_count(s, r[q]) && seq_count(r, s[q]) == seq_count(s, s[q])
        }
        decreases n - k
    {
        seq_rev_count(r, s, r[k]);
        seq_rev_count(r, s, s[k]);
        k += 1;
    }
    seq_perm_intro(r, s);
}

lemma seq_perm_concat<K>(a1: Seq<K>, a2: Seq<K>, b1: Seq<K>, b2: Seq<K>)
    requires seq_perm(a1, b1) && seq_perm(a2, b2)
    ensures seq_perm(a1.concat(a2), b1.concat(b2))
{
    seq_perm_len(a1, b1);
    seq_perm_len(a2, b2);
    let a = a1.concat(a2);
    let b = b1.concat(b2);
    let n = a.len();
    let mut k: int = 0;
    while k < n
        invariant 0 <= k && k <= n
        invariant forall q in 0..k {
            seq_count(a, a[q]) == seq_count(b, a[q]) && seq_count(a, b[q]) == seq_count(b, b[q])
        }
        decreases n - k
    {
        seq_count_concat(a1, a2, a[k]);
        seq_count_concat(b1, b2, a[k]);
        seq_perm_count(a1, b1, a[k]);
        seq_perm_count(a2, b2, a[k]);
        seq_count_concat(a1, a2, b[k]);
        seq_count_concat(b1, b2, b[k]);
        seq_perm_count(a1, b1, b[k]);
        seq_perm_count(a2, b2, b[k]);
        k += 1;
    }
    seq_perm_intro(a, b);
}

lemma ord_le_lt<K: Ord>(a: &K, b: &K, c: &K)
    requires !K::less(b, a) && K::less(b, c)
    ensures K::less(a, c)
{
    K::less_total(a, b);
    if K::less(a, b) {
        K::less_trans(a, b, c);
    } else {
        K::less_equiv(a, b, c);
    }
}

spec fn bit_first_ne_rem<K: Ord>(s: Seq<K>, t: K, val: bool, rem: nat) nat
    decreases rem
{
    if rem == 0 || rem > s.len() {
        return s.len();
    }
    let i = s.len() - rem;
    if K::less(&s[i], &t) != val {
        return i;
    }
    return bit_first_ne_rem(s, t, val, rem - 1);
}

lemma bit_first_ne_spec<K: Ord>(s: Seq<K>, t: K, val: bool, rem: nat)
    requires rem <= s.len()
    ensures s.len() - rem <= bit_first_ne_rem(s, t, val, rem) && bit_first_ne_rem(s, t, val, rem) <= s.len()
    ensures forall j in s.len() - rem..bit_first_ne_rem(s, t, val, rem) { K::less(&s[j], &t) == val }
    ensures bit_first_ne_rem(s, t, val, rem) < s.len() ==> K::less(&s[bit_first_ne_rem(s, t, val, rem)], &t) != val
    decreases rem
{
    if rem > 0 && K::less(&s[s.len() - rem], &t) == val {
        bit_first_ne_spec(s, t, val, rem - 1);
    }
}

spec fn bit_in<K: Ord>(s: Seq<K>, t: K) bool {
    return s.len() == 0 || !K::less(&s[0], &t);
}

spec fn bit_p<K: Ord>(s: Seq<K>, t: K) int {
    if s.len() == 0 {
        return 0;
    }
    return bit_first_ne_rem(s, t, K::less(&s[0], &t), s.len());
}

spec fn bit_q<K: Ord>(s: Seq<K>, t: K) int {
    if s.len() == 0 {
        return 0;
    }
    let b0 = K::less(&s[0], &t);
    let p = bit_first_ne_rem(s, t, b0, s.len());
    let rem: nat = if p <= s.len() {
        s.len() - p
    } else {
        0
    };
    return bit_first_ne_rem(s, t, !b0, rem);
}

spec fn seq_bitonic_w<K: Ord>(s: Seq<K>, t: K, p: int, q: int, inner: bool) bool {
    let n = s.len() as int;
    return 0 <= p && p <= q && q <= n && (inner && forall i in 0..n { K::less(&s[i], &t) == (p <= i && i < q) } || !inner && forall i in 0..n {
        K::less(&s[i], &t) == (i < p || q <= i)
    });
}

spec fn seq_bitonic_at<K: Ord>(s: Seq<K>, t: K) bool {
    return seq_bitonic_w(s, t, bit_p(s, t), bit_q(s, t), bit_in(s, t));
}

lemma seq_bitonic_canon<K: Ord>(s: Seq<K>, t: K, p0: int, q0: int, inner0: bool)
    requires seq_bitonic_w(s, t, p0, q0, inner0)
    ensures seq_bitonic_at(s, t)
{
    let n = s.len() as int;
    if n == 0 {
        return;
    }
    let b0 = K::less(&s[0], &t);
    let p = bit_p(s, t);
    let q = bit_q(s, t);
    bit_first_ne_spec(s, t, b0, s.len());
    bit_first_ne_spec(s, t, !b0, (n - p) as nat);
    if q < n {
        assert 0 < p && p < q && q < n by {};
        assert K::less(&s[0], &t) == b0 && K::less(&s[p], &t) != b0 && K::less(&s[q], &t) == b0 by {};
        let mut j = q;
        while j < n
            invariant q <= j && j <= n
            invariant forall k in q..j { K::less(&s[k], &t) == b0 }
            decreases n - j
        {
            if inner0 {
                if !b0 {
                    assert 0 < p0 && p0 <= p && p < q0 && q0 <= q by {};
                } else {
                    assert p0 == 0 && q0 <= p && q >= q0 by {};
                }
            } else {
                if b0 {
                    assert 0 < p0 && p0 <= p && p < q0 && q0 <= q by {};
                } else {
                    assert p0 == 0 && q0 <= p && q >= q0 by {};
                }
            }
            j += 1;
        }
    }
}

spec fn seq_count_lt<K: Ord>(s: Seq<K>, t: K) int
    decreases s.len()
{
    if s.len() == 0 {
        return 0;
    }
    let last = s[s.len() - 1];
    return seq_count_lt(s.take(s.len() - 1), t) + if K::less(&last, &t) {
        1
    } else {
        0
    };
}

lemma seq_sorted_lt_prefix<K: Ord>(a: Seq<K>, t: K)
    requires seq_sorted(a)
    ensures 0 <= seq_count_lt(a, t) && seq_count_lt(a, t) <= a.len() as int
    ensures forall i in 0..a.len() as int { K::less(&a[i], &t) == i < seq_count_lt(a, t) }
    decreases a.len()
{
    let n = a.len() as int;
    if n == 0 {
        return;
    }
    let a0 = a.take(n - 1);
    seq_sorted_lt_prefix(a0, t);
    let p0 = seq_count_lt(a0, t);
    if K::less(&a[n - 1], &t) {
        if p0 < n - 1 {
            seq_sorted_pair(a, p0, n - 1);
            ord_le_lt(&a[p0], &a[n - 1], &t);
            assert a0[p0] == a[p0] by {};
        }
        assert p0 == n - 1 by {};
    }
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n
        invariant forall q in 0..i { K::less(&a[q], &t) == q < seq_count_lt(a, t) }
        decreases n - i
    {
        if i < n - 1 {
            assert a0[i] == a[i] by {};
        }
        i += 1;
    }
}

lemma bitonic_from_sorted_rev<K: Ord>(a: Seq<K>, b: Seq<K>, rb: Seq<K>, t: K)
    requires seq_sorted(a) && seq_sorted(b) && seq_is_rev(rb, b)
    ensures seq_bitonic_at(a.concat(rb), t)
{
    let na = a.len() as int;
    let nb = b.len() as int;
    seq_sorted_lt_prefix(a, t);
    seq_sorted_lt_prefix(b, t);
    let p = seq_count_lt(a, t);
    let r = seq_count_lt(b, t);
    let s = a.concat(rb);
    let q = na + nb - r;
    let mut k: int = 0;
    while k < na + nb
        invariant 0 <= k && k <= na + nb
        invariant forall j in 0..k { K::less(&s[j], &t) == (j < p || q <= j) }
        decreases na + nb - k
    {
        if k < na {
            assert s[k] == a[k] && k < q by {};
            assert K::less(&a[k], &t) == k < p by {};
            assert K::less(&s[k], &t) == (k < p || q <= k) by {};
        } else {
            let bi = nb - 1 - (k - na);
            assert 0 <= bi && bi < nb && s[k] == rb[k - na] && rb[k - na] == b[bi] && !(k < p) && bi < r == q <= k by {};
            assert K::less(&b[bi], &t) == bi < r by {};
            assert K::less(&s[k], &t) == (k < p || q <= k) by {};
        }
        k += 1;
    }
    seq_bitonic_canon(s, t, p, q, false);
}

lemma bitonic_half_clean_lanes<K: Ord>(a: Seq<K>, b: Seq<K>, lo: Seq<K>, hi: Seq<K>, t: K)
    requires seq_cx_pair(a, b, lo, hi)
    ensures forall i in 0..a.len() as int {
        K::less(&lo[i], &t) == (K::less(&a.concat(b)[i], &t) || K::less(&a.concat(b)[a.len() as int + i], &t)) && K::less(
            &hi[i],
            &t,
        ) == (K::less(&a.concat(b)[i], &t) && K::less(&a.concat(b)[a.len() as int + i], &t))
    }
{
    let m = a.len() as int;
    let s = a.concat(b);
    let mut i: int = 0;
    while i < m
        invariant 0 <= i && i <= m
        invariant forall j in 0..i {
            K::less(&lo[j], &t) == (K::less(&s[j], &t) || K::less(&s[m + j], &t)) && K::less(&hi[j], &t) == (K::less(
                &s[j],
                &t,
            ) && K::less(&s[m + j], &t))
        }
        decreases m - i
    {
        assert s[i] == a[i] && s[m + i] == b[i] by {};
        if lo[i] == a[i] && hi[i] == b[i] && !K::less(&b[i], &a[i]) {
            if K::less(&b[i], &t) {
                ord_le_lt(&a[i], &b[i], &t);
            }
        } else {
            assert lo[i] == b[i] && hi[i] == a[i] && !K::less(&a[i], &b[i]) by {};
            if K::less(&a[i], &t) {
                ord_le_lt(&b[i], &a[i], &t);
            }
        }
        i += 1;
    }
}

lemma bitonic_half_clean<K: Ord>(a: Seq<K>, b: Seq<K>, lo: Seq<K>, hi: Seq<K>, t: K)
    requires seq_cx_pair(a, b, lo, hi) && seq_bitonic_at(a.concat(b), t)
    ensures seq_bitonic_at(lo, t) && seq_bitonic_at(hi, t)
    ensures forall i in 0..lo.len() as int { K::less(&lo[i], &t) } || forall i in 0..hi.len() as int {
        !K::less(&hi[i], &t)
    }
{
    let m = a.len() as int;
    let s = a.concat(b);
    let p0 = bit_p(s, t);
    let q0 = bit_q(s, t);
    let inner = bit_in(s, t);
    bitonic_half_clean_lanes(a, b, lo, hi, t);
    if inner {
        if q0 <= m {
            assert forall i in 0..m {
                K::less(&lo[i], &t) == (p0 <= i && i < q0) && K::less(&hi[i], &t) == (0 <= i && i < 0)
            } by {};
            seq_bitonic_canon(lo, t, p0, q0, true);
            seq_bitonic_canon(hi, t, 0, 0, true);
        } else if p0 >= m {
            assert forall i in 0..m {
                K::less(&lo[i], &t) == (p0 - m <= i && i < q0 - m) && K::less(&hi[i], &t) == (0 <= i && i < 0)
            } by {};
            seq_bitonic_canon(lo, t, p0 - m, q0 - m, true);
            seq_bitonic_canon(hi, t, 0, 0, true);
        } else if q0 - m <= p0 {
            assert forall i in 0..m {
                K::less(&lo[i], &t) == (i < q0 - m || p0 <= i) && K::less(&hi[i], &t) == (0 <= i && i < 0)
            } by {};
            seq_bitonic_canon(lo, t, q0 - m, p0, false);
            seq_bitonic_canon(hi, t, 0, 0, true);
        } else {
            assert forall i in 0..m {
                K::less(&lo[i], &t) == (0 <= i && i < m) && K::less(&hi[i], &t) == (p0 <= i && i < q0 - m)
            } by {};
            seq_bitonic_canon(lo, t, 0, m, true);
            seq_bitonic_canon(hi, t, p0, q0 - m, true);
        }
    } else {
        if q0 <= m {
            assert forall i in 0..m {
                K::less(&lo[i], &t) == (0 <= i && i < m) && K::less(&hi[i], &t) == (i < p0 || q0 <= i)
            } by {};
            seq_bitonic_canon(lo, t, 0, m, true);
            seq_bitonic_canon(hi, t, p0, q0, false);
        } else if p0 >= m {
            assert forall i in 0..m {
                K::less(&lo[i], &t) == (0 <= i && i < m) && K::less(&hi[i], &t) == (i < p0 - m || q0 - m <= i)
            } by {};
            seq_bitonic_canon(lo, t, 0, m, true);
            seq_bitonic_canon(hi, t, p0 - m, q0 - m, false);
        } else if p0 <= q0 - m {
            assert forall i in 0..m {
                K::less(&lo[i], &t) == (i < p0 || q0 - m <= i) && K::less(&hi[i], &t) == (0 <= i && i < 0)
            } by {};
            seq_bitonic_canon(lo, t, p0, q0 - m, false);
            seq_bitonic_canon(hi, t, 0, 0, true);
        } else {
            assert forall i in 0..m {
                K::less(&lo[i], &t) == (0 <= i && i < m) && K::less(&hi[i], &t) == (q0 - m <= i && i < p0)
            } by {};
            seq_bitonic_canon(lo, t, 0, m, true);
            seq_bitonic_canon(hi, t, q0 - m, p0, true);
        }
    }
}

lemma bitonic_half_le_at<K: Ord>(a: Seq<K>, b: Seq<K>, lo: Seq<K>, hi: Seq<K>, idx: int)
    requires seq_cx_pair(a, b, lo, hi) && 0 <= idx && idx < lo.len() as int
    requires seq_bitonic_at(a.concat(b), lo[idx])
    ensures forall j in 0..hi.len() as int { !K::less(&hi[j], &lo[idx]) }
{
    bitonic_half_clean(a, b, lo, hi, lo[idx]);
    K::less_irrefl(&lo[idx]);
}

lemma bitonic_half_le_from_sorted<K: Ord>(sa: Seq<K>, sb: Seq<K>, srb: Seq<K>, lo: Seq<K>, hi: Seq<K>)
    requires seq_sorted(sa) && seq_sorted(sb) && seq_is_rev(srb, sb) && seq_cx_pair(sa, srb, lo, hi)
    ensures forall p in 0..lo.len() as int { forall j in 0..hi.len() as int { !K::less(&hi[j], &lo[p]) } }
{
    let m = lo.len() as int;
    let mut k: int = 0;
    while k < m
        invariant 0 <= k && k <= m
        invariant forall p in 0..k { forall j in 0..m { !K::less(&hi[j], &lo[p]) } }
        decreases m - k
    {
        bitonic_from_sorted_rev(sa, sb, srb, lo[k]);
        bitonic_half_le_at(sa, srb, lo, hi, k);
        k += 1;
    }
}

lemma bitonic_half_le_from_lvl1<K: Ord>(
    top_a: Seq<K>,
    top_b: Seq<K>,
    top_rb: Seq<K>,
    top_lo: Seq<K>,
    top_hi: Seq<K>,
    is_lo: bool,
    a: Seq<K>,
    b: Seq<K>,
    lo: Seq<K>,
    hi: Seq<K>,
)
    requires seq_sorted(top_a) && seq_sorted(top_b) && seq_is_rev(top_rb, top_b)
    requires seq_cx_pair(top_a, top_rb, top_lo, top_hi)
    requires if is_lo {
        top_lo == a.concat(b)
    } else {
        top_hi == a.concat(b)
    }
    requires seq_cx_pair(a, b, lo, hi)
    ensures forall p in 0..lo.len() as int { forall j in 0..hi.len() as int { !K::less(&hi[j], &lo[p]) } }
{
    let m = lo.len() as int;
    let mut k: int = 0;
    while k < m
        invariant 0 <= k && k <= m
        invariant forall p in 0..k { forall j in 0..m { !K::less(&hi[j], &lo[p]) } }
        decreases m - k
    {
        bitonic_from_sorted_rev(top_a, top_b, top_rb, lo[k]);
        bitonic_half_clean(top_a, top_rb, top_lo, top_hi, lo[k]);
        bitonic_half_le_at(a, b, lo, hi, k);
        k += 1;
    }
}

lemma bitonic_half_le_from_lvl2<K: Ord>(
    top_a: Seq<K>,
    top_b: Seq<K>,
    top_rb: Seq<K>,
    top_lo: Seq<K>,
    top_hi: Seq<K>,
    is_lo1: bool,
    m_a: Seq<K>,
    m_b: Seq<K>,
    m_lo: Seq<K>,
    m_hi: Seq<K>,
    is_lo2: bool,
    a: Seq<K>,
    b: Seq<K>,
    lo: Seq<K>,
    hi: Seq<K>,
)
    requires seq_sorted(top_a) && seq_sorted(top_b) && seq_is_rev(top_rb, top_b)
    requires seq_cx_pair(top_a, top_rb, top_lo, top_hi)
    requires if is_lo1 {
        top_lo == m_a.concat(m_b)
    } else {
        top_hi == m_a.concat(m_b)
    }
    requires seq_cx_pair(m_a, m_b, m_lo, m_hi)
    requires if is_lo2 {
        m_lo == a.concat(b)
    } else {
        m_hi == a.concat(b)
    }
    requires seq_cx_pair(a, b, lo, hi)
    ensures forall p in 0..lo.len() as int { forall j in 0..hi.len() as int { !K::less(&hi[j], &lo[p]) } }
{
    let m = lo.len() as int;
    let mut k: int = 0;
    while k < m
        invariant 0 <= k && k <= m
        invariant forall p in 0..k { forall j in 0..m { !K::less(&hi[j], &lo[p]) } }
        decreases m - k
    {
        bitonic_from_sorted_rev(top_a, top_b, top_rb, lo[k]);
        bitonic_half_clean(top_a, top_rb, top_lo, top_hi, lo[k]);
        bitonic_half_clean(m_a, m_b, m_lo, m_hi, lo[k]);
        bitonic_half_le_at(a, b, lo, hi, k);
        k += 1;
    }
}

lemma bitonic_merge2_lemma<K: Ord>(sa: Seq<K>, sb: Seq<K>, srb: Seq<K>, lo: Seq<K>, hi: Seq<K>, r0: Seq<K>, r1: Seq<K>)
    requires seq_sorted(sa) && seq_sorted(sb) && seq_is_rev(srb, sb) && seq_cx_pair(sa, srb, lo, hi)
    requires seq_perm(r0, lo) && seq_sorted(r0) && seq_perm(r1, hi) && seq_sorted(r1)
    ensures seq_perm(r0.concat(r1), sa.concat(sb)) && seq_sorted(r0.concat(r1))
{
    seq_rev_perm(srb, sb);
    seq_perm_refl(sa);
    seq_perm_concat(sa, srb, sa, sb);
    seq_cx_pair_perm(sa, srb, lo, hi);
    seq_perm_concat(r0, r1, lo, hi);
    perm_trans_cf(r0.concat(r1), lo.concat(hi), sa.concat(srb));
    perm_trans_cf(r0.concat(r1), sa.concat(srb), sa.concat(sb));
    bitonic_half_le_from_sorted(sa, sb, srb, lo, hi);
    seq_le_across_perms(lo, hi, r0, r1);
    seq_sorted_concat_le(r0, r1);
}

lemma bitonic_merge4_lemma<K: Ord>(
    sa: Seq<K>,
    sb: Seq<K>,
    srb: Seq<K>,
    x0: Seq<K>,
    x1: Seq<K>,
    y0: Seq<K>,
    y1: Seq<K>,
    u0: Seq<K>,
    u1: Seq<K>,
    u2: Seq<K>,
    u3: Seq<K>,
    r0: Seq<K>,
    r1: Seq<K>,
    r2: Seq<K>,
    r3: Seq<K>,
)
    requires seq_sorted(sa) && seq_sorted(sb) && seq_is_rev(srb, sb)
    requires seq_cx_pair(sa, srb, x0.concat(x1), y0.concat(y1))
    requires seq_cx_pair(x0, x1, u0, u1) && seq_cx_pair(y0, y1, u2, u3)
    requires seq_perm(r0, u0) && seq_sorted(r0) && seq_perm(r1, u1) && seq_sorted(r1)
    requires seq_perm(r2, u2) && seq_sorted(r2) && seq_perm(r3, u3) && seq_sorted(r3)
    ensures seq_perm(r0.concat(r1).concat(r2.concat(r3)), sa.concat(sb))
    ensures seq_sorted(r0.concat(r1).concat(r2.concat(r3)))
{
    let sx = x0.concat(x1);
    let sy = y0.concat(y1);
    let r01 = r0.concat(r1);
    let r23 = r2.concat(r3);
    seq_cx_pair_perm(x0, x1, u0, u1);
    seq_perm_concat(r0, r1, u0, u1);
    perm_trans_cf(r01, u0.concat(u1), sx);
    seq_cx_pair_perm(y0, y1, u2, u3);
    seq_perm_concat(r2, r3, u2, u3);
    perm_trans_cf(r23, u2.concat(u3), sy);
    seq_rev_perm(srb, sb);
    seq_perm_refl(sa);
    seq_perm_concat(sa, srb, sa, sb);
    seq_cx_pair_perm(sa, srb, sx, sy);
    seq_perm_concat(r01, r23, sx, sy);
    perm_trans_cf(r01.concat(r23), sx.concat(sy), sa.concat(srb));
    perm_trans_cf(r01.concat(r23), sa.concat(srb), sa.concat(sb));
    bitonic_half_le_from_sorted(sa, sb, srb, sx, sy);
    bitonic_half_le_from_lvl1(sa, sb, srb, sx, sy, true, x0, x1, u0, u1);
    seq_le_across_perms(u0, u1, r0, r1);
    seq_sorted_concat_le(r0, r1);
    bitonic_half_le_from_lvl1(sa, sb, srb, sx, sy, false, y0, y1, u2, u3);
    seq_le_across_perms(u2, u3, r2, r3);
    seq_sorted_concat_le(r2, r3);
    seq_le_across_perms(sx, sy, r01, r23);
    seq_sorted_concat_le(r01, r23);
}

lemma bitonic_clean4_from_lvl1<K: Ord>(
    top_a: Seq<K>,
    top_b: Seq<K>,
    top_rb: Seq<K>,
    top_lo: Seq<K>,
    top_hi: Seq<K>,
    is_lo: bool,
    a0: Seq<K>,
    a1: Seq<K>,
    b0: Seq<K>,
    b1: Seq<K>,
    p0: Seq<K>,
    p1: Seq<K>,
    p2: Seq<K>,
    p3: Seq<K>,
    u0: Seq<K>,
    u1: Seq<K>,
    u2: Seq<K>,
    u3: Seq<K>,
    r0: Seq<K>,
    r1: Seq<K>,
    r2: Seq<K>,
    r3: Seq<K>,
)
    requires seq_sorted(top_a) && seq_sorted(top_b) && seq_is_rev(top_rb, top_b)
    requires seq_cx_pair(top_a, top_rb, top_lo, top_hi)
    requires if is_lo {
        top_lo == a0.concat(a1).concat(b0.concat(b1))
    } else {
        top_hi == a0.concat(a1).concat(b0.concat(b1))
    }
    requires seq_cx_pair(a0.concat(a1), b0.concat(b1), p0.concat(p1), p2.concat(p3))
    requires seq_cx_pair(p0, p1, u0, u1) && seq_cx_pair(p2, p3, u2, u3)
    requires seq_perm(r0, u0) && seq_sorted(r0) && seq_perm(r1, u1) && seq_sorted(r1)
    requires seq_perm(r2, u2) && seq_sorted(r2) && seq_perm(r3, u3) && seq_sorted(r3)
    ensures seq_perm(r0.concat(r1).concat(r2.concat(r3)), a0.concat(a1).concat(b0.concat(b1)))
    ensures seq_sorted(r0.concat(r1).concat(r2.concat(r3)))
{
    let sa = a0.concat(a1);
    let sb = b0.concat(b1);
    let sp01 = p0.concat(p1);
    let sp23 = p2.concat(p3);
    let r01 = r0.concat(r1);
    let r23 = r2.concat(r3);
    seq_cx_pair_perm(p0, p1, u0, u1);
    seq_perm_concat(r0, r1, u0, u1);
    perm_trans_cf(r01, u0.concat(u1), sp01);
    seq_cx_pair_perm(p2, p3, u2, u3);
    seq_perm_concat(r2, r3, u2, u3);
    perm_trans_cf(r23, u2.concat(u3), sp23);
    seq_cx_pair_perm(sa, sb, sp01, sp23);
    seq_perm_concat(r01, r23, sp01, sp23);
    perm_trans_cf(r01.concat(r23), sp01.concat(sp23), sa.concat(sb));
    bitonic_half_le_from_lvl1(top_a, top_b, top_rb, top_lo, top_hi, is_lo, sa, sb, sp01, sp23);
    bitonic_half_le_from_lvl2(top_a, top_b, top_rb, top_lo, top_hi, is_lo, sa, sb, sp01, sp23, true, p0, p1, u0, u1);
    seq_le_across_perms(u0, u1, r0, r1);
    seq_sorted_concat_le(r0, r1);
    bitonic_half_le_from_lvl2(top_a, top_b, top_rb, top_lo, top_hi, is_lo, sa, sb, sp01, sp23, false, p2, p3, u2, u3);
    seq_le_across_perms(u2, u3, r2, r3);
    seq_sorted_concat_le(r2, r3);
    seq_le_across_perms(sp01, sp23, r01, r23);
    seq_sorted_concat_le(r01, r23);
}

lemma seq_sorted_concat_le<K: Ord>(a: Seq<K>, b: Seq<K>)
    requires seq_sorted(a) && seq_sorted(b)
    requires forall i in 0..a.len() as int { forall j in 0..b.len() as int { !K::less(&b[j], &a[i]) } }
    ensures seq_sorted(a.concat(b))
{
    let na = a.len() as int;
    let nb = b.len() as int;
    let s = a.concat(b);
    let mut k: int = 0;
    while k < na + nb - 1
        invariant 0 <= k && (na + nb - 1 < 0 || k <= na + nb - 1)
        invariant forall q in 0..k { !K::less(&s[q + 1], &s[q]) }
        decreases na + nb - k
    {
        if k + 1 < na {
            assert s[k] == a[k] && s[k + 1] == a[k + 1] by {};
        } else if k >= na {
            assert s[k] == b[k - na] && s[k + 1] == b[k + 1 - na] by {};
        } else {
            assert s[k] == a[na - 1] && s[k + 1] == b[0] by {};
        }
        k += 1;
    }
}

lemma seq_le_across_perms<K: Ord>(a0: Seq<K>, b0: Seq<K>, a1: Seq<K>, b1: Seq<K>)
    requires seq_perm(a1, a0) && seq_perm(b1, b0)
    requires forall i in 0..a0.len() as int { forall j in 0..b0.len() as int { !K::less(&b0[j], &a0[i]) } }
    ensures forall i in 0..a1.len() as int { forall j in 0..b1.len() as int { !K::less(&b1[j], &a1[i]) } }
{
    let na = a1.len();
    let nb = b1.len();
    let mut i: int = 0;
    while i < na
        invariant 0 <= i && i <= na
        invariant forall p in 0..i { forall j in 0..nb { !K::less(&b1[j], &a1[p]) } }
        decreases na - i
    {
        seq_perm_has(a1, a0, i);
        let mut j: int = 0;
        while j < nb
            invariant 0 <= j && j <= nb
            invariant forall q in 0..j { !K::less(&b1[q], &a1[i]) }
            decreases nb - j
        {
            seq_perm_has(b1, b0, j);
            j += 1;
        }
        i += 1;
    }
}

lemma seq_count_tail_pad<K>(orig: Seq<K>, padded: Seq<K>, max_k: K)
    requires orig.len() <= padded.len() && padded.take(orig.len()) == orig
    requires forall i in orig.len() as int..padded.len() as int { padded[i] == max_k }
    ensures seq_count(padded, max_k) as int >= padded.len() as int - orig.len() as int
{
    let n = orig.len() as int;
    let m = padded.len() as int;
    let mut k = n;
    while k < m
        invariant n <= k && k <= m
        invariant seq_count(padded.take(k), max_k) as int >= k - n
        decreases m - k
    {
        assert padded.take(k + 1) == padded.take(k).push(max_k) by {};
        seq_count_push(padded.take(k), max_k, max_k);
        k += 1;
    }
    assert padded.take(m) == padded by {};
}

lemma seq_count_zero_of_ne<K>(s: Seq<K>, x: K)
    requires forall i in 0..s.len() as int { s[i] != x }
    ensures seq_count(s, x) == 0
    decreases s.len()
{
    if s.len() > 0 {
        seq_count_zero_of_ne(s.take(s.len() - 1), x);
    }
}

lemma seq_sorted_tail_is_max<K: SimdMax>(sorted: Seq<K>, n: int, max_k: K)
    requires 0 <= n && n <= sorted.len() as int
    requires seq_sorted(sorted)
    requires forall i in 0..sorted.len() as int { !K::less(&max_k, &sorted[i]) }
    requires seq_count(sorted, max_k) as int >= sorted.len() as int - n
    ensures forall j in n..sorted.len() as int { sorted[j] == max_k }
{
    let m = sorted.len() as int;
    let mut j = n;
    while j < m
        invariant n <= j && j <= m
        invariant forall q in n..j { sorted[q] == max_k }
        decreases m - j
    {
        if K::less(&sorted[j], &max_k) {
            let pref = sorted.take(j + 1);
            let mut i: int = 0;
            while i <= j
                invariant 0 <= i && i <= j + 1
                invariant forall q in 0..i { pref[q] != max_k }
                decreases j + 1 - i
            {
                seq_sorted_pair(sorted, i, j);
                assert pref[i] == sorted[i] by {};
                i += 1;
            }
            seq_count_zero_of_ne(pref, max_k);
            assert sorted == pref.concat(sorted.skip(j + 1)) by {};
            seq_count_concat(pref, sorted.skip(j + 1), max_k);
            seq_count_le_len(sorted.skip(j + 1), max_k);
            assert false by {};
        }
        K::max_antisym(sorted[j], max_k);
        j += 1;
    }
}

lemma seq_sorted_unpad<K: SimdMax>(orig: Seq<K>, padded: Seq<K>, sorted: Seq<K>, max_k: K)
    requires orig.len() <= padded.len() && padded.take(orig.len()) == orig
    requires forall i in orig.len() as int..padded.len() as int { padded[i] == max_k }
    requires forall i in 0..orig.len() as int { !K::less(&max_k, &orig[i]) }
    requires seq_perm(sorted, padded) && seq_sorted(sorted)
    ensures seq_perm(sorted.take(orig.len()), orig) && seq_sorted(sorted.take(orig.len()))
{
    seq_perm_len(sorted, padded);
    let n = orig.len() as int;
    let m = padded.len() as int;
    let mut i: int = 0;
    while i < m
        invariant 0 <= i && i <= m
        invariant forall q in 0..i { !K::less(&max_k, &sorted[q]) }
        decreases m - i
    {
        seq_perm_has(sorted, padded, i);
        K::less_irrefl(&max_k);
        i += 1;
    }
    seq_count_tail_pad(orig, padded, max_k);
    seq_perm_count(sorted, padded, max_k);
    seq_sorted_tail_is_max(sorted, n, max_k);
    assert sorted.skip(n) == padded.skip(n) by {};
    seq_perm_prefix(sorted, padded, n);
}

lemma simd_val_eq_seq_eq<T>(a: T, b: T)
    requires simd_val_eq(a, b)
    ensures a == b
{
    assert Seq::<T>::empty().push(a)[0] == Seq::<T>::empty().push(b)[0] by {};
}

lemma simd_order_count_bijection<T: SimdElement + Ord + Copy, K: SimdMax, const N: usize, O: SimdOrder<T, K, N>>(
    ord: O,
    ts: Seq<T>,
    ks: Seq<K>,
    x: T,
)
    requires ts.len() == ks.len()
    requires forall i in 0..ts.len() as int { ks[i] == O::to_key_spec(ts[i]) }
    ensures seq_count(ts, x) == seq_count(ks, O::to_key_spec(x))
    decreases ts.len()
{
    let n = ts.len();
    if n > 0 {
        simd_order_count_bijection(ord, ts.take(n - 1), ks.take(n - 1), x);
        let y = ts[n - 1];
        if ks[n - 1] == O::to_key_spec(x) {
            ord.key_injective(y, x);
            simd_val_eq_seq_eq(y, x);
            assert y == x by {};
        }
    }
}

lemma simd_order_back_perm_sorted<T: SimdElement + Ord + Copy, K: SimdMax, const N: usize, O: SimdOrder<T, K, N>>(
    ord: O,
    orig_t: Seq<T>,
    orig_k: Seq<K>,
    sorted_k: Seq<K>,
    out_t: Seq<T>,
)
    requires orig_t.len() == orig_k.len() && sorted_k.len() == orig_t.len() && out_t.len() == orig_t.len()
    requires forall i in 0..orig_t.len() as int { orig_k[i] == O::to_key_spec(orig_t[i]) }
    requires forall i in 0..orig_t.len() as int { sorted_k[i] == O::to_key_spec(out_t[i]) }
    requires seq_perm(sorted_k, orig_k) && seq_sorted(sorted_k)
    ensures seq_perm(out_t, orig_t) && seq_sorted(out_t)
{
    let n = orig_t.len() as int;
    let mut i: int = 0;
    while i < n - 1
        invariant 0 <= i && (n - 1 < 0 || i <= n - 1)
        invariant forall q in 0..i { !T::less(&out_t[q + 1], &out_t[q]) }
        decreases n - i
    {
        ord.key_lt(out_t[i + 1], out_t[i], sorted_k[i + 1], sorted_k[i]);
        i += 1;
    }
    let mut k: int = 0;
    while k < n
        invariant 0 <= k && k <= n
        invariant forall q in 0..k {
            seq_count(out_t, out_t[q]) == seq_count(orig_t, out_t[q]) && seq_count(out_t, orig_t[q]) == seq_count(
                orig_t,
                orig_t[q],
            )
        }
        decreases n - k
    {
        simd_order_count_bijection(ord, out_t, sorted_k, out_t[k]);
        simd_order_count_bijection(ord, orig_t, orig_k, out_t[k]);
        seq_perm_count(sorted_k, orig_k, O::to_key_spec(out_t[k]));
        simd_order_count_bijection(ord, out_t, sorted_k, orig_t[k]);
        simd_order_count_bijection(ord, orig_t, orig_k, orig_t[k]);
        seq_perm_count(sorted_k, orig_k, O::to_key_spec(orig_t[k]));
        k += 1;
    }
    seq_perm_intro(out_t, orig_t);
}

lemma seq_sorted_range_from_subrange<T: Ord>(s1: Seq<T>, lo: int, hi: int)
    requires 0 <= lo && lo <= hi && hi <= s1.len() as int
    requires seq_sorted(s1.subrange(lo, hi))
    ensures seq_sorted_range::<T, OrdLess<T>>(s1, lo, hi)
{
    let sub = s1.subrange(lo, hi);
    let mut q = lo;
    while q < hi - 1
        invariant lo <= q && (hi - 1 < lo || q <= hi - 1)
        invariant forall t in lo..q { !T::less(&s1[t + 1], &s1[t]) }
        decreases hi - q
    {
        seq_sorted_pair(sub, q - lo, q - lo + 1);
        assert sub[q - lo] == s1[q] && sub[q - lo + 1] == s1[q + 1] by {};
        q += 1;
    }
    seq_sorted_range_from_adj::<T>(s1, lo, hi);
}

lemma seq_subrange_replace_perm_sorted<T: Ord>(s0: Seq<T>, s1: Seq<T>, lo: int, hi: int)
    requires 0 <= lo && lo <= hi && hi <= s0.len() && s1.len() == s0.len()
    requires s1.take(lo) == s0.take(lo) && s1.skip(hi) == s0.skip(hi)
    requires seq_perm(s1.subrange(lo, hi), s0.subrange(lo, hi)) && seq_sorted(s1.subrange(lo, hi))
    ensures seq_eq_outside(s1, s0, lo, hi)
    ensures seq_perm(s1, s0)
    ensures seq_sorted_range::<T, OrdLess<T>>(s1, lo, hi)
{
    seq_eq_outside_from_take_skip(s1, s0, lo, hi);
    assert s1 == s1.take(lo).concat(s1.subrange(lo, hi)).concat(s1.skip(hi)) by {};
    assert s0 == s0.take(lo).concat(s0.subrange(lo, hi)).concat(s0.skip(hi)) by {};
    seq_perm_refl(s0.take(lo));
    seq_perm_refl(s0.skip(hi));
    seq_perm_concat(s1.take(lo), s1.subrange(lo, hi), s0.take(lo), s0.subrange(lo, hi));
    seq_perm_concat(
        s1.take(lo).concat(s1.subrange(lo, hi)),
        s1.skip(hi),
        s0.take(lo).concat(s0.subrange(lo, hi)),
        s0.skip(hi),
    );
    seq_sorted_range_from_subrange(s1, lo, hi);
}

@always_inline
const fn simd_sort_v2<K: SimdMax>(v: Simd<K, 2>) Simd<K, 2>
    ensures |r| seq_perm(simd_seq(r), simd_seq(v)) && seq_sorted(simd_seq(r))
    panics if false
{
    let m1 = Mask::<2>::from_array([false, true]);
    let s1 = swizzle(v, [1, 0]);
    let r = m1.choose(v.max(s1), v.min(s1));
    assert seq_perm(simd_seq(r), simd_seq(v)) && seq_sorted(simd_seq(r)) by {
        simd_seq_props(v);
        simd_seq_props(r);
        let a = Seq::<K>::empty().push(v[0]);
        let b = Seq::<K>::empty().push(v[1]);
        let lo = Seq::<K>::empty().push(r[0]);
        let hi = Seq::<K>::empty().push(r[1]);
        assert a.concat(b) == simd_seq(v) && lo.concat(hi) == simd_seq(r) by {};
        if K::less(&v[0], &v[1]) {
            K::less_irrefl(&v[0]);
            if K::less(&v[1], &v[0]) {
                K::less_trans(&v[0], &v[1], &v[0]);
            }
            assert r[0] == v[0] && r[1] == v[1] by {};
        } else if K::less(&v[1], &v[0]) {
            assert r[0] == v[1] && r[1] == v[0] by {};
        } else {
            K::max_antisym(v[0], v[1]);
            assert r[0] == v[0] && r[1] == v[1] by {};
        }
        seq_cx_pair_perm(a, b, lo, hi);
    };
    return r;
}

lemma simd_rev2<K: SimdElement>(b: Simd<K, 2>, rb: Simd<K, 2>)
    requires rb[0] == b[1] && rb[1] == b[0]
    ensures seq_is_rev(simd_seq(rb), simd_seq(b))
{
    simd_seq_props(b);
    simd_seq_props(rb);
    assert simd_seq(rb)[0] == simd_seq(b)[1] && simd_seq(rb)[1] == simd_seq(b)[0] by {};
}

@always_inline
const fn simd_merge2_v2<K: SimdMax>(a: Simd<K, 2>, b: Simd<K, 2>) (Simd<K, 2>, Simd<K, 2>)
    requires seq_sorted(simd_seq(a)) && seq_sorted(simd_seq(b))
    ensures |r| seq_perm(simd_seq(r.0).concat(simd_seq(r.1)), simd_seq(a).concat(simd_seq(b)))
    ensures |r| seq_sorted(simd_seq(r.0).concat(simd_seq(r.1)))
    panics if false
{
    let br = swizzle(b, [1, 0]);
    let lo = a.min(br);
    let hi = a.max(br);
    let r0 = simd_sort_v2(lo);
    let r1 = simd_sort_v2(hi);

    assert seq_perm(simd_seq(r0).concat(simd_seq(r1)), simd_seq(a).concat(simd_seq(b))) && seq_sorted(
        simd_seq(r0).concat(simd_seq(r1)),
    ) by {
        simd_rev2(b, br);
        simd_minmax_cx(a, br, lo, hi);
        bitonic_merge2_lemma(
            simd_seq(a),
            simd_seq(b),
            simd_seq(br),
            simd_seq(lo),
            simd_seq(hi),
            simd_seq(r0),
            simd_seq(r1),
        );
    };
    return (r0, r1);
}

@always_inline
const fn simd_sort4_v2<K: SimdMax>(v0: Simd<K, 2>, v1: Simd<K, 2>) (Simd<K, 2>, Simd<K, 2>)
    ensures |r| seq_perm(simd_seq(r.0).concat(simd_seq(r.1)), simd_seq(v0).concat(simd_seq(v1)))
    ensures |r| seq_sorted(simd_seq(r.0).concat(simd_seq(r.1)))
    panics if false
{
    let a = simd_sort_v2(v0);
    let b = simd_sort_v2(v1);
    let (r0, r1) = simd_merge2_v2(a, b);
    assert seq_perm(simd_seq(r0).concat(simd_seq(r1)), simd_seq(v0).concat(simd_seq(v1))) by {
        seq_perm_concat(simd_seq(a), simd_seq(b), simd_seq(v0), simd_seq(v1));
        perm_trans_cf(
            simd_seq(r0).concat(simd_seq(r1)),
            simd_seq(a).concat(simd_seq(b)),
            simd_seq(v0).concat(simd_seq(v1)),
        );
    };
    return (r0, r1);
}

@always_inline
const fn simd_merge4_v2<K: SimdMax>(a0: Simd<K, 2>, a1: Simd<K, 2>, b0: Simd<K, 2>, b1: Simd<K, 2>) (
    Simd<K, 2>,
    Simd<K, 2>,
    Simd<K, 2>,
    Simd<K, 2>
)
    requires seq_sorted(simd_seq(a0).concat(simd_seq(a1))) && seq_sorted(simd_seq(b0).concat(simd_seq(b1)))
    ensures |r| seq_perm(
        simd_seq(r.0).concat(simd_seq(r.1)).concat(simd_seq(r.2).concat(simd_seq(r.3))),
        simd_seq(a0).concat(simd_seq(a1)).concat(simd_seq(b0).concat(simd_seq(b1))),
    )
    ensures |r| seq_sorted(simd_seq(r.0).concat(simd_seq(r.1)).concat(simd_seq(r.2).concat(simd_seq(r.3))))
    panics if false
{
    let rb0 = swizzle(b1, [1, 0]);
    let rb1 = swizzle(b0, [1, 0]);
    let x0 = a0.min(rb0);
    let y0 = a0.max(rb0);
    let x1 = a1.min(rb1);
    let y1 = a1.max(rb1);
    let u0 = x0.min(x1);
    let u1 = x0.max(x1);
    let u2 = y0.min(y1);
    let u3 = y0.max(y1);
    let r0 = simd_sort_v2(u0);
    let r1 = simd_sort_v2(u1);
    let r2 = simd_sort_v2(u2);
    let r3 = simd_sort_v2(u3);

    assert seq_perm(
        simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3))),
        simd_seq(a0).concat(simd_seq(a1)).concat(simd_seq(b0).concat(simd_seq(b1))),
    ) && seq_sorted(simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3)))) by {
        simd_rev2(b1, rb0);
        simd_rev2(b0, rb1);
        seq_is_rev_concat(simd_seq(rb0), simd_seq(rb1), simd_seq(b0), simd_seq(b1));
        simd_minmax_cx(a0, rb0, x0, y0);
        simd_minmax_cx(a1, rb1, x1, y1);
        simd_minmax_cx(x0, x1, u0, u1);
        simd_minmax_cx(y0, y1, u2, u3);
        let sa = simd_seq(a0).concat(simd_seq(a1));
        let sb = simd_seq(b0).concat(simd_seq(b1));
        let srb = simd_seq(rb0).concat(simd_seq(rb1));
        seq_cx_pair_concat(
            simd_seq(a0),
            simd_seq(a1),
            simd_seq(rb0),
            simd_seq(rb1),
            simd_seq(x0),
            simd_seq(x1),
            simd_seq(y0),
            simd_seq(y1),
        );
        bitonic_merge4_lemma(
            sa,
            sb,
            srb,
            simd_seq(x0),
            simd_seq(x1),
            simd_seq(y0),
            simd_seq(y1),
            simd_seq(u0),
            simd_seq(u1),
            simd_seq(u2),
            simd_seq(u3),
            simd_seq(r0),
            simd_seq(r1),
            simd_seq(r2),
            simd_seq(r3),
        );
    };
    return (r0, r1, r2, r3);
}

@always_inline
const fn simd_sort8_v2<K: SimdMax>(v0: Simd<K, 2>, v1: Simd<K, 2>, v2: Simd<K, 2>, v3: Simd<K, 2>) (
    Simd<K, 2>,
    Simd<K, 2>,
    Simd<K, 2>,
    Simd<K, 2>
)
    ensures |r| seq_perm(
        simd_seq(r.0).concat(simd_seq(r.1)).concat(simd_seq(r.2).concat(simd_seq(r.3))),
        simd_seq(v0).concat(simd_seq(v1)).concat(simd_seq(v2).concat(simd_seq(v3))),
    )
    ensures |r| seq_sorted(simd_seq(r.0).concat(simd_seq(r.1)).concat(simd_seq(r.2).concat(simd_seq(r.3))))
    panics if false
{
    let (a0, a1) = simd_sort4_v2(v0, v1);
    let (b0, b1) = simd_sort4_v2(v2, v3);
    let (r0, r1, r2, r3) = simd_merge4_v2(a0, a1, b0, b1);

    assert seq_perm(
        simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3))),
        simd_seq(v0).concat(simd_seq(v1)).concat(simd_seq(v2).concat(simd_seq(v3))),
    ) by {
        seq_perm_concat(
            simd_seq(a0).concat(simd_seq(a1)),
            simd_seq(b0).concat(simd_seq(b1)),
            simd_seq(v0).concat(simd_seq(v1)),
            simd_seq(v2).concat(simd_seq(v3)),
        );
        perm_trans_cf(
            simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3))),
            simd_seq(a0).concat(simd_seq(a1)).concat(simd_seq(b0).concat(simd_seq(b1))),
            simd_seq(v0).concat(simd_seq(v1)).concat(simd_seq(v2).concat(simd_seq(v3))),
        );
    };
    return (r0, r1, r2, r3);
}

// Verified 2-lane SIMD bitonic merge network combining two sorted 8-element halves (`a0..a3`, `b0..b3`)
// into 8 sorted `Simd<K, 2>` vectors (16 elements total) using reverse + compare-exchange stages.
@always_inline
const fn simd_merge8_v2<K: SimdMax>(
    a0: Simd<K, 2>,
    a1: Simd<K, 2>,
    a2: Simd<K, 2>,
    a3: Simd<K, 2>,
    b0: Simd<K, 2>,
    b1: Simd<K, 2>,
    b2: Simd<K, 2>,
    b3: Simd<K, 2>,
) (Simd<K, 2>, Simd<K, 2>, Simd<K, 2>, Simd<K, 2>, Simd<K, 2>, Simd<K, 2>, Simd<K, 2>, Simd<K, 2>)
    requires seq_sorted(simd_seq(a0).concat(simd_seq(a1)).concat(simd_seq(a2).concat(simd_seq(a3))))
    requires seq_sorted(simd_seq(b0).concat(simd_seq(b1)).concat(simd_seq(b2).concat(simd_seq(b3))))
    ensures |r| seq_perm(
        simd_seq(r.0).concat(simd_seq(r.1)).concat(simd_seq(r.2).concat(simd_seq(r.3))).concat(
            simd_seq(r.4).concat(simd_seq(r.5)).concat(simd_seq(r.6).concat(simd_seq(r.7))),
        ),
        simd_seq(a0).concat(simd_seq(a1)).concat(simd_seq(a2).concat(simd_seq(a3))).concat(
            simd_seq(b0).concat(simd_seq(b1)).concat(simd_seq(b2).concat(simd_seq(b3))),
        ),
    )
    ensures |r| seq_sorted(
        simd_seq(r.0).concat(simd_seq(r.1)).concat(simd_seq(r.2).concat(simd_seq(r.3))).concat(
            simd_seq(r.4).concat(simd_seq(r.5)).concat(simd_seq(r.6).concat(simd_seq(r.7))),
        ),
    )
    panics if false
{
    let rb0 = swizzle(b3, [1, 0]);
    let rb1 = swizzle(b2, [1, 0]);
    let rb2 = swizzle(b1, [1, 0]);
    let rb3 = swizzle(b0, [1, 0]);
    let x0 = a0.min(rb0);
    let y0 = a0.max(rb0);
    let x1 = a1.min(rb1);
    let y1 = a1.max(rb1);
    let x2 = a2.min(rb2);
    let y2 = a2.max(rb2);
    let x3 = a3.min(rb3);
    let y3 = a3.max(rb3);
    let p0 = x0.min(x2);
    let p2 = x0.max(x2);
    let p1 = x1.min(x3);
    let p3 = x1.max(x3);
    let q0 = y0.min(y2);
    let q2 = y0.max(y2);
    let q1 = y1.min(y3);
    let q3 = y1.max(y3);
    let u0 = p0.min(p1);
    let u1 = p0.max(p1);
    let u2 = p2.min(p3);
    let u3 = p2.max(p3);
    let u4 = q0.min(q1);
    let u5 = q0.max(q1);
    let u6 = q2.min(q3);
    let u7 = q2.max(q3);
    let r0 = simd_sort_v2(u0);
    let r1 = simd_sort_v2(u1);
    let r2 = simd_sort_v2(u2);
    let r3 = simd_sort_v2(u3);
    let r4 = simd_sort_v2(u4);
    let r5 = simd_sort_v2(u5);
    let r6 = simd_sort_v2(u6);
    let r7 = simd_sort_v2(u7);

    assert seq_perm(
        simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3))).concat(
            simd_seq(r4).concat(simd_seq(r5)).concat(simd_seq(r6).concat(simd_seq(r7))),
        ),
        simd_seq(a0).concat(simd_seq(a1)).concat(simd_seq(a2).concat(simd_seq(a3))).concat(
            simd_seq(b0).concat(simd_seq(b1)).concat(simd_seq(b2).concat(simd_seq(b3))),
        ),
    ) && seq_sorted(
        simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3))).concat(
            simd_seq(r4).concat(simd_seq(r5)).concat(simd_seq(r6).concat(simd_seq(r7))),
        ),
    ) by {
        simd_rev2(b3, rb0);
        simd_rev2(b2, rb1);
        simd_rev2(b1, rb2);
        simd_rev2(b0, rb3);
        let sa01 = simd_seq(a0).concat(simd_seq(a1));
        let sa23 = simd_seq(a2).concat(simd_seq(a3));
        let sb01 = simd_seq(b0).concat(simd_seq(b1));
        let sb23 = simd_seq(b2).concat(simd_seq(b3));
        let srb01 = simd_seq(rb0).concat(simd_seq(rb1));
        let srb23 = simd_seq(rb2).concat(simd_seq(rb3));
        seq_is_rev_concat(simd_seq(rb0), simd_seq(rb1), simd_seq(b2), simd_seq(b3));
        seq_is_rev_concat(simd_seq(rb2), simd_seq(rb3), simd_seq(b0), simd_seq(b1));
        seq_is_rev_concat(srb01, srb23, sb01, sb23);
        simd_minmax_cx(a0, rb0, x0, y0);
        simd_minmax_cx(a1, rb1, x1, y1);
        simd_minmax_cx(a2, rb2, x2, y2);
        simd_minmax_cx(a3, rb3, x3, y3);
        simd_minmax_cx(x0, x2, p0, p2);
        simd_minmax_cx(x1, x3, p1, p3);
        simd_minmax_cx(y0, y2, q0, q2);
        simd_minmax_cx(y1, y3, q1, q3);
        simd_minmax_cx(p0, p1, u0, u1);
        simd_minmax_cx(p2, p3, u2, u3);
        simd_minmax_cx(q0, q1, u4, u5);
        simd_minmax_cx(q2, q3, u6, u7);
        let sa = sa01.concat(sa23);
        let sb = sb01.concat(sb23);
        let srb = srb01.concat(srb23);
        let sx01 = simd_seq(x0).concat(simd_seq(x1));
        let sx23 = simd_seq(x2).concat(simd_seq(x3));
        let sy01 = simd_seq(y0).concat(simd_seq(y1));
        let sy23 = simd_seq(y2).concat(simd_seq(y3));
        let sx = sx01.concat(sx23);
        let sy = sy01.concat(sy23);
        seq_cx_pair_concat(
            simd_seq(a0),
            simd_seq(a1),
            simd_seq(rb0),
            simd_seq(rb1),
            simd_seq(x0),
            simd_seq(x1),
            simd_seq(y0),
            simd_seq(y1),
        );
        seq_cx_pair_concat(
            simd_seq(a2),
            simd_seq(a3),
            simd_seq(rb2),
            simd_seq(rb3),
            simd_seq(x2),
            simd_seq(x3),
            simd_seq(y2),
            simd_seq(y3),
        );
        seq_cx_pair_concat(sa01, sa23, srb01, srb23, sx01, sx23, sy01, sy23);
        seq_cx_pair_concat(
            simd_seq(x0),
            simd_seq(x1),
            simd_seq(x2),
            simd_seq(x3),
            simd_seq(p0),
            simd_seq(p1),
            simd_seq(p2),
            simd_seq(p3),
        );
        seq_cx_pair_concat(
            simd_seq(y0),
            simd_seq(y1),
            simd_seq(y2),
            simd_seq(y3),
            simd_seq(q0),
            simd_seq(q1),
            simd_seq(q2),
            simd_seq(q3),
        );
        bitonic_clean4_from_lvl1(
            sa,
            sb,
            srb,
            sx,
            sy,
            true,
            simd_seq(x0),
            simd_seq(x1),
            simd_seq(x2),
            simd_seq(x3),
            simd_seq(p0),
            simd_seq(p1),
            simd_seq(p2),
            simd_seq(p3),
            simd_seq(u0),
            simd_seq(u1),
            simd_seq(u2),
            simd_seq(u3),
            simd_seq(r0),
            simd_seq(r1),
            simd_seq(r2),
            simd_seq(r3),
        );
        bitonic_clean4_from_lvl1(
            sa,
            sb,
            srb,
            sx,
            sy,
            false,
            simd_seq(y0),
            simd_seq(y1),
            simd_seq(y2),
            simd_seq(y3),
            simd_seq(q0),
            simd_seq(q1),
            simd_seq(q2),
            simd_seq(q3),
            simd_seq(u4),
            simd_seq(u5),
            simd_seq(u6),
            simd_seq(u7),
            simd_seq(r4),
            simd_seq(r5),
            simd_seq(r6),
            simd_seq(r7),
        );
        let r03 = simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3)));
        let r47 = simd_seq(r4).concat(simd_seq(r5)).concat(simd_seq(r6).concat(simd_seq(r7)));
        bitonic_merge2_lemma(sa, sb, srb, sx, sy, r03, r47);
    };
    return (r0, r1, r2, r3, r4, r5, r6, r7);
}

lemma simd_v2_key_match<T, K: SimdMax, O: SimdOrder<T, K, 2>>(v: Simd<K, 2>, s: Seq<T>, base: int, lim: int)
    requires 0 <= base && base + lim <= s.len()
    requires 0 < lim ==> v[0] == O::to_key_spec(s[base])
    requires 1 < lim ==> v[1] == O::to_key_spec(s[base + 1])
    ensures simd_seq(v).len() == 2
    ensures forall q in 0..simd_seq(v).len() { q < lim ==> simd_seq(v)[q] == O::to_key_spec(s[base + q]) }
{
    simd_seq_props(v);
    assert simd_seq(v)[0] == v[0] && simd_seq(v)[1] == v[1] by {};
}

lemma simd_v2_pad_match<K: SimdElement>(v: Simd<K, 2>, lim: int, max_k: K)
    requires lim <= 0 ==> v[0] == max_k
    requires lim <= 1 ==> v[1] == max_k
    ensures simd_seq(v).len() == 2
    ensures forall q in 0..simd_seq(v).len() { lim <= q ==> simd_seq(v)[q] == max_k }
{
    simd_seq_props(v);
    assert simd_seq(v)[0] == v[0] && simd_seq(v)[1] == v[1] by {};
}

lemma seq_cat2_key_match<T, K: SimdMax, const N: usize, O: SimdOrder<T, K, N>>(
    a: Seq<K>,
    b: Seq<K>,
    s: Seq<T>,
    base: int,
    lim: int,
)
    requires 0 <= base && base + lim <= s.len()
    requires forall q in 0..a.len() { q < lim ==> a[q] == O::to_key_spec(s[base + q]) }
    requires forall j in 0..b.len() { a.len() + j < lim ==> b[j] == O::to_key_spec(s[base + a.len() + j]) }
    ensures forall q in 0..a.len() + b.len() { q < lim ==> a.concat(b)[q] == O::to_key_spec(s[base + q]) }
{
    let c = a.concat(b);
    let mut k: int = 0;
    while k < c.len()
        invariant 0 <= k && k <= c.len()
        invariant forall q in 0..k { q < lim ==> c[q] == O::to_key_spec(s[base + q]) }
        decreases c.len() - k
    {
        if k < a.len() {
            assert c[k] == a[k] by {};
        } else {
            let j = k - a.len();
            assert 0 <= j && j < b.len() && c[k] == b[j] && base + a.len() + j == base + k by {};
        }
        k += 1;
    }
}

lemma seq_cat2_pad_match<K>(a: Seq<K>, b: Seq<K>, lim: int, max_k: K)
    requires forall q in 0..a.len() { lim <= q ==> a[q] == max_k }
    requires forall j in 0..b.len() { lim <= a.len() + j ==> b[j] == max_k }
    ensures forall q in 0..a.len() + b.len() { lim <= q ==> a.concat(b)[q] == max_k }
{
    let c = a.concat(b);
    let mut k: int = 0;
    while k < c.len()
        invariant 0 <= k && k <= c.len()
        invariant forall q in 0..k { lim <= q ==> c[q] == max_k }
        decreases c.len() - k
    {
        if k < a.len() {
            assert c[k] == a[k] by {};
        } else {
            let j = k - a.len();
            assert 0 <= j && j < b.len() && c[k] == b[j] by {};
        }
        k += 1;
    }
}

lemma seq_cat4_key_match<T, K: SimdMax, const N: usize, O: SimdOrder<T, K, N>>(
    a0: Seq<K>,
    a1: Seq<K>,
    a2: Seq<K>,
    a3: Seq<K>,
    s: Seq<T>,
    base: int,
    lim: int,
)
    requires 0 <= base && base + lim <= s.len()
    requires forall j in 0..a0.len() { j < lim ==> a0[j] == O::to_key_spec(s[base + j]) }
    requires forall j in 0..a1.len() { a0.len() + j < lim ==> a1[j] == O::to_key_spec(s[base + a0.len() + j]) }
    requires forall j in 0..a2.len() {
        a0.len() + a1.len() + j < lim ==> a2[j] == O::to_key_spec(s[base + a0.len() + a1.len() + j])
    }
    requires forall j in 0..a3.len() {
        a0.len() + a1.len() + a2.len() + j < lim ==> a3[j] == O::to_key_spec(
            s[base + a0.len() + a1.len() + a2.len() + j],
        )
    }
    ensures forall q in 0..a0.len() + a1.len() + a2.len() + a3.len() {
        q < lim ==> a0.concat(a1).concat(a2.concat(a3))[q] == O::to_key_spec(s[base + q])
    }
{
    let ab = a0.concat(a1);
    let cd = a2.concat(a3);
    seq_cat2_key_match::<T, K, N, O>(a0, a1, s, base, lim);
    seq_cat2_key_match::<T, K, N, O>(a2, a3, s, base + ab.len(), lim - ab.len());
    assert forall j in 0..cd.len() { ab.len() + j < lim ==> cd[j] == O::to_key_spec(s[base + ab.len() + j]) } by {};
    seq_cat2_key_match::<T, K, N, O>(ab, cd, s, base, lim);
}

lemma seq_cat4_pad_match<K>(a0: Seq<K>, a1: Seq<K>, a2: Seq<K>, a3: Seq<K>, lim: int, max_k: K)
    requires forall j in 0..a0.len() { lim <= j ==> a0[j] == max_k }
    requires forall j in 0..a1.len() { lim <= a0.len() + j ==> a1[j] == max_k }
    requires forall j in 0..a2.len() { lim <= a0.len() + a1.len() + j ==> a2[j] == max_k }
    requires forall j in 0..a3.len() { lim <= a0.len() + a1.len() + a2.len() + j ==> a3[j] == max_k }
    ensures forall q in 0..a0.len() + a1.len() + a2.len() + a3.len() {
        lim <= q ==> a0.concat(a1).concat(a2.concat(a3))[q] == max_k
    }
{
    let ab = a0.concat(a1);
    let cd = a2.concat(a3);
    seq_cat2_pad_match(a0, a1, lim, max_k);
    seq_cat2_pad_match(a2, a3, lim - ab.len(), max_k);
    assert forall j in 0..cd.len() { lim <= ab.len() + j ==> cd[j] == max_k } by {};
    seq_cat2_pad_match(ab, cd, lim, max_k);
}

lemma simd_sort_finish_padded<T: SimdElement + Ord + Copy, K: SimdMax, const N: usize, O: SimdOrder<T, K, N>>(
    ord: O,
    s0: Seq<T>,
    s1: Seq<T>,
    lo: int,
    hi: int,
    padded: Seq<K>,
    sorted_k: Seq<K>,
    max_k: K,
)
    requires 0 <= lo && lo <= hi && hi <= s0.len() && s1.len() == s0.len()
    requires s1.take(lo) == s0.take(lo) && s1.skip(hi) == s0.skip(hi)
    requires max_k == O::key_max_spec()
    requires hi - lo <= padded.len() && sorted_k.len() == padded.len()
    requires seq_perm(sorted_k, padded) && seq_sorted(sorted_k)
    requires forall q in 0..padded.len() { q < hi - lo ==> padded[q] == O::to_key_spec(s0[lo + q]) }
    requires forall q in 0..padded.len() { hi - lo <= q ==> padded[q] == max_k }
    requires forall q in 0..sorted_k.len() { q < hi - lo ==> sorted_k[q] == O::to_key_spec(s1[lo + q]) }
    ensures seq_eq_outside(s1, s0, lo, hi)
    ensures seq_perm(s1, s0)
    ensures seq_sorted_range::<T, OrdLess<T>>(s1, lo, hi)
{
    let n = hi - lo;
    let orig_t = s0.subrange(lo, hi);
    let out_t = s1.subrange(lo, hi);
    let orig_k = padded.take(n);
    let sorted_n = sorted_k.take(n);
    let mut k: int = 0;
    while k < n
        invariant 0 <= k && k <= n
        invariant forall q in 0..k {
            orig_k[q] == O::to_key_spec(orig_t[q]) && !K::less(&max_k, &orig_k[q]) && sorted_n[q] == O::to_key_spec(
                out_t[q],
            )
        }
        decreases n - k
    {
        assert orig_k[k] == padded[k] && sorted_n[k] == sorted_k[k] && orig_t[k] == s0[lo + k] && out_t[k] == s1[lo + k] by {};
        ord.key_is_max(orig_t[k], max_k, orig_k[k]);
        k += 1;
    }
    assert forall q in n..padded.len() as int { padded[q] == max_k } by {};
    seq_sorted_unpad(orig_k, padded, sorted_k, max_k);
    simd_order_back_perm_sorted(ord, orig_t, orig_k, sorted_n, out_t);
    seq_subrange_replace_perm_sorted(s0, s1, lo, hi);
}

@always_inline
const fn simd_store_v2_16<T: SimdElement + Ord + Copy, K: SimdMax, O: SimdOrder<T, K, 2>>(
    v: []mut T,
    lo: usize,
    hi: usize,
    ord: O,
    r0: Simd<K, 2>,
    r1: Simd<K, 2>,
    r2: Simd<K, 2>,
    r3: Simd<K, 2>,
    r4: Simd<K, 2>,
    r5: Simd<K, 2>,
    r6: Simd<K, 2>,
    r7: Simd<K, 2>,
)
    requires lo <= hi && hi <= v.len() && hi - lo > 8 && hi - lo <= 16
    ensures v.view().len() == old(v.view()).len()
    ensures v.view().take(lo as int) == old(v.view()).take(lo as int)
    ensures v.view().skip(hi as int) == old(v.view()).skip(hi as int)
    ensures forall q in 0..16 as int {
        q < hi as int - lo as int ==> simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3))).concat(
            simd_seq(r4).concat(simd_seq(r5)).concat(simd_seq(r6).concat(simd_seq(r7))),
        )[q] == O::to_key_spec(v.view()[lo as int + q])
    }
    panics if false
{
    ghost let s0 = v.view();
    let n = hi.wrapping_sub(lo);
    let t0 = ord.v_from_key(r0);
    let t1 = ord.v_from_key(r1);
    let t2 = ord.v_from_key(r2);
    let t3 = ord.v_from_key(r3);
    let t4 = ord.v_from_key(r4);
    let t5 = ord.v_from_key(r5);
    let t6 = ord.v_from_key(r6);
    let t7 = ord.v_from_key(r7);

    assert O::to_key_spec(t0[0]) == r0[0] && O::to_key_spec(t0[1]) == r0[1] && O::to_key_spec(t1[0]) == r1[0] && O::to_key_spec(
        t1[1],
    ) == r1[1] && O::to_key_spec(t2[0]) == r2[0] && O::to_key_spec(t2[1]) == r2[1] && O::to_key_spec(t3[0]) == r3[0] && O::to_key_spec(
        t3[1],
    ) == r3[1] && O::to_key_spec(t4[0]) == r4[0] && O::to_key_spec(t4[1]) == r4[1] && O::to_key_spec(t5[0]) == r5[0] && O::to_key_spec(
        t5[1],
    ) == r5[1] && O::to_key_spec(t6[0]) == r6[0] && O::to_key_spec(t6[1]) == r6[1] && O::to_key_spec(t7[0]) == r7[0] && O::to_key_spec(
        t7[1],
    ) == r7[1] by {};
    unsafe store_unaligned(v.ptr + lo, t0);
    unsafe store_unaligned(v.ptr + lo + 2, t1);
    unsafe store_unaligned(v.ptr + lo + 4, t2);
    unsafe store_unaligned(v.ptr + lo + 6, t3);
    let out: [T; 8] = [t4[0], t4[1], t5[0], t5[1], t6[0], t6[1], t7[0], t7[1]];
    let mut j: usize = 8;
    while j < n
        invariant 8 <= j && j <= n && v.view().len() == s0.len()
        invariant v.view().take(lo as int) == s0.take(lo as int) && v.view().skip(hi as int) == s0.skip(hi as int)
        invariant O::to_key_spec(v.view()[lo as int]) == r0[0]
        invariant O::to_key_spec(v.view()[lo as int + 1]) == r0[1]
        invariant O::to_key_spec(v.view()[lo as int + 2]) == r1[0]
        invariant O::to_key_spec(v.view()[lo as int + 3]) == r1[1]
        invariant O::to_key_spec(v.view()[lo as int + 4]) == r2[0]
        invariant O::to_key_spec(v.view()[lo as int + 5]) == r2[1]
        invariant O::to_key_spec(v.view()[lo as int + 6]) == r3[0]
        invariant O::to_key_spec(v.view()[lo as int + 7]) == r3[1]
        invariant forall q in 8..j as int { v.view()[lo as int + q] == out[(q - 8) as usize] }
        decreases n - j
    {
        ghost let sb = v.view();
        unsafe v.ptr[lo + j] = out[j.wrapping_sub(8)];
        assert v.view().take(lo as int) == sb.take(lo as int) && v.view().skip(hi as int) == sb.skip(hi as int) by {};
        j += 1;
    }
    simd_v2_key_match::<T, K, O>(r0, v.view(), lo as int, n as int);
    simd_v2_key_match::<T, K, O>(r1, v.view(), lo as int + 2, n as int - 2);
    simd_v2_key_match::<T, K, O>(r2, v.view(), lo as int + 4, n as int - 4);
    simd_v2_key_match::<T, K, O>(r3, v.view(), lo as int + 6, n as int - 6);
    simd_v2_key_match::<T, K, O>(r4, v.view(), lo as int + 8, n as int - 8);
    simd_v2_key_match::<T, K, O>(r5, v.view(), lo as int + 10, n as int - 10);
    simd_v2_key_match::<T, K, O>(r6, v.view(), lo as int + 12, n as int - 12);
    simd_v2_key_match::<T, K, O>(r7, v.view(), lo as int + 14, n as int - 14);
    ghost let sr_lo = simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3)));
    ghost let sr_hi = simd_seq(r4).concat(simd_seq(r5)).concat(simd_seq(r6).concat(simd_seq(r7)));
    seq_cat4_key_match::<T, K, 2, O>(
        simd_seq(r0),
        simd_seq(r1),
        simd_seq(r2),
        simd_seq(r3),
        v.view(),
        lo as int,
        n as int,
    );
    seq_cat4_key_match::<T, K, 2, O>(
        simd_seq(r4),
        simd_seq(r5),
        simd_seq(r6),
        simd_seq(r7),
        v.view(),
        lo as int + 8,
        n as int - 8,
    );
    seq_cat2_key_match::<T, K, 2, O>(sr_lo, sr_hi, v.view(), lo as int, n as int);
}

@always_inline
const fn simd_load_v2_8_full<T: SimdElement + Ord + Copy, K: SimdMax, O: SimdOrder<T, K, 2>>(
    v: []mut T,
    lo: usize,
    ord: O,
) (Simd<K, 2>, Simd<K, 2>, Simd<K, 2>, Simd<K, 2>)
    requires lo <= v.len() && 8 <= v.len() - lo
    ensures |res| forall q in 0..8 as int {
        simd_seq(res.0).concat(simd_seq(res.1)).concat(simd_seq(res.2).concat(simd_seq(res.3)))[q] == O::to_key_spec(
            v.view()[lo as int + q],
        )
    }
    panics if false
{
    ghost let s0 = v.view();
    let a0 = ord.v_to_key(unsafe load_unaligned::<T, 2>(v.ptr + lo));
    let a1 = ord.v_to_key(unsafe load_unaligned::<T, 2>(v.ptr + lo + 2));
    let a2 = ord.v_to_key(unsafe load_unaligned::<T, 2>(v.ptr + lo + 4));
    let a3 = ord.v_to_key(unsafe load_unaligned::<T, 2>(v.ptr + lo + 6));
    simd_v2_key_match::<T, K, O>(a0, s0, lo as int, 8);
    simd_v2_key_match::<T, K, O>(a1, s0, lo as int + 2, 6);
    simd_v2_key_match::<T, K, O>(a2, s0, lo as int + 4, 4);
    simd_v2_key_match::<T, K, O>(a3, s0, lo as int + 6, 2);
    seq_cat4_key_match::<T, K, 2, O>(simd_seq(a0), simd_seq(a1), simd_seq(a2), simd_seq(a3), s0, lo as int, 8);
    return (a0, a1, a2, a3);
}

@always_inline
const fn simd_load_v2_8_tail<T: SimdElement + Ord + Copy, K: SimdMax, O: SimdOrder<T, K, 2>>(
    v: []mut T,
    base: usize,
    hi: usize,
    ord: O,
    max_k: K,
) (Simd<K, 2>, Simd<K, 2>, Simd<K, 2>, Simd<K, 2>)
    requires base <= hi && hi <= v.len() && hi - base <= 8
    ensures |res| forall q in 0..8 as int {
        q < hi as int - base as int ==> simd_seq(res.0).concat(simd_seq(res.1)).concat(
            simd_seq(res.2).concat(simd_seq(res.3)),
        )[q] == O::to_key_spec(v.view()[base as int + q])
    }
    ensures |res| forall q in 0..8 as int {
        q >= hi as int - base as int ==> simd_seq(res.0).concat(simd_seq(res.1)).concat(
            simd_seq(res.2).concat(simd_seq(res.3)),
        )[q] == max_k
    }
    panics if false
{
    ghost let s0 = v.view();
    let count = hi.wrapping_sub(base);
    let mut b_buf: [K; 8] = [max_k; 8];
    let mut i: usize = 0;
    while i < count
        invariant 0 <= i && i <= count && v.view() == s0
        invariant forall q in 0..i as int { b_buf[q as usize] == O::to_key_spec(s0[base as int + q]) }
        invariant forall q in i as int..8 { b_buf[q as usize] == max_k }
        decreases count - i
    {
        b_buf[i] = ord.to_key(unsafe v.ptr[base + i]);
        i += 1;
    }
    let b0 = Simd::<K, 2>::from_array([b_buf[0], b_buf[1]]);
    let b1 = Simd::<K, 2>::from_array([b_buf[2], b_buf[3]]);
    let b2 = Simd::<K, 2>::from_array([b_buf[4], b_buf[5]]);
    let b3 = Simd::<K, 2>::from_array([b_buf[6], b_buf[7]]);
    simd_v2_key_match::<T, K, O>(b0, s0, base as int, count as int);
    simd_v2_key_match::<T, K, O>(b1, s0, base as int + 2, count as int - 2);
    simd_v2_key_match::<T, K, O>(b2, s0, base as int + 4, count as int - 4);
    simd_v2_key_match::<T, K, O>(b3, s0, base as int + 6, count as int - 6);
    simd_v2_pad_match(b0, count as int, max_k);
    simd_v2_pad_match(b1, count as int - 2, max_k);
    simd_v2_pad_match(b2, count as int - 4, max_k);
    simd_v2_pad_match(b3, count as int - 6, max_k);
    seq_cat4_key_match::<T, K, 2, O>(
        simd_seq(b0),
        simd_seq(b1),
        simd_seq(b2),
        simd_seq(b3),
        s0,
        base as int,
        count as int,
    );
    seq_cat4_pad_match(simd_seq(b0), simd_seq(b1), simd_seq(b2), simd_seq(b3), count as int, max_k);
    return (b0, b1, b2, b3);
}

const fn simd_sort_small_v2_16<T: SimdElement + Ord + Copy, K: SimdMax, O: SimdOrder<T, K, 2>>(
    v: []mut T,
    lo: usize,
    hi: usize,
    ord: O,
    max_k: K,
)
    requires lo <= hi && hi <= v.len() && hi - lo > 8 && hi - lo <= 16
    requires max_k == O::key_max_spec()
    ensures v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures seq_perm(v.view(), old(v.view()))
    ensures seq_sorted_range::<T, OrdLess<T>>(v.view(), lo as int, hi as int)
    panics if false
{
    ghost let s0 = v.view();
    let n = hi.wrapping_sub(lo);
    let (a_in0, a_in1, a_in2, a_in3) = simd_load_v2_8_full(v, lo, ord);
    let (a0, a1, a2, a3) = simd_sort8_v2(a_in0, a_in1, a_in2, a_in3);
    let (b_in0, b_in1, b_in2, b_in3) = simd_load_v2_8_tail(v, lo + 8, hi, ord, max_k);
    let (b0, b1, b2, b3) = simd_sort8_v2(b_in0, b_in1, b_in2, b_in3);
    let (r0, r1, r2, r3, r4, r5, r6, r7) = simd_merge8_v2(a0, a1, a2, a3, b0, b1, b2, b3);
    simd_store_v2_16(v, lo, hi, ord, r0, r1, r2, r3, r4, r5, r6, r7);

    assert seq_eq_outside(v.view(), s0, lo as int, hi as int) && seq_perm(v.view(), s0) && seq_sorted_range::<
        T,
        OrdLess<T>
    >(v.view(), lo as int, hi as int) by {
        simd_seq_props(a_in0);
        simd_seq_props(a_in1);
        simd_seq_props(a_in2);
        simd_seq_props(a_in3);
        simd_seq_props(b_in0);
        simd_seq_props(b_in1);
        simd_seq_props(b_in2);
        simd_seq_props(b_in3);
        simd_seq_props(r0);
        simd_seq_props(r1);
        simd_seq_props(r2);
        simd_seq_props(r3);
        simd_seq_props(r4);
        simd_seq_props(r5);
        simd_seq_props(r6);
        simd_seq_props(r7);
        let sa_in = simd_seq(a_in0).concat(simd_seq(a_in1)).concat(simd_seq(a_in2).concat(simd_seq(a_in3)));
        let sb_in = simd_seq(b_in0).concat(simd_seq(b_in1)).concat(simd_seq(b_in2).concat(simd_seq(b_in3)));
        let sa = simd_seq(a0).concat(simd_seq(a1)).concat(simd_seq(a2).concat(simd_seq(a3)));
        let sb = simd_seq(b0).concat(simd_seq(b1)).concat(simd_seq(b2).concat(simd_seq(b3)));
        let padded = sa_in.concat(sb_in);
        let sr_lo = simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3)));
        let sr_hi = simd_seq(r4).concat(simd_seq(r5)).concat(simd_seq(r6).concat(simd_seq(r7)));
        let sorted_k = sr_lo.concat(sr_hi);
        seq_perm_concat(sa, sb, sa_in, sb_in);
        perm_trans_cf(sorted_k, sa.concat(sb), padded);
        seq_cat2_key_match::<T, K, 2, O>(sa_in, sb_in, s0, lo as int, n as int);
        seq_cat2_pad_match(sa_in, sb_in, n as int, max_k);
        simd_sort_finish_padded(ord, s0, v.view(), lo as int, hi as int, padded, sorted_k, max_k);
    };
}

@always_inline
const fn simd_load_v2_8<T: SimdElement + Ord + Copy, K: SimdMax, O: SimdOrder<T, K, 2>>(
    v: []mut T,
    lo: usize,
    hi: usize,
    ord: O,
    max_k: K,
) (Simd<K, 2>, Simd<K, 2>, Simd<K, 2>, Simd<K, 2>)
    requires lo <= hi && hi <= v.len() && hi - lo > 4 && hi - lo <= 8
    ensures |res| forall q in 0..8 as int {
        q < hi as int - lo as int ==> simd_seq(res.0).concat(simd_seq(res.1)).concat(
            simd_seq(res.2).concat(simd_seq(res.3)),
        )[q] == O::to_key_spec(v.view()[lo as int + q])
    }
    ensures |res| forall q in 0..8 as int {
        q >= hi as int - lo as int ==> simd_seq(res.0).concat(simd_seq(res.1)).concat(
            simd_seq(res.2).concat(simd_seq(res.3)),
        )[q] == max_k
    }
    panics if false
{
    ghost let s0 = v.view();
    let n = hi.wrapping_sub(lo);
    let v0 = ord.v_to_key(unsafe load_unaligned::<T, 2>(v.ptr + lo));
    let v1 = ord.v_to_key(unsafe load_unaligned::<T, 2>(v.ptr + lo + 2));
    let mut buf: [K; 4] = [max_k; 4];
    let mut i: usize = 4;
    while i < n
        invariant 4 <= i && i <= n && v.view() == s0
        invariant forall q in 4..i as int { buf[(q - 4) as usize] == O::to_key_spec(s0[lo as int + q]) }
        invariant forall q in i as int..8 { buf[(q - 4) as usize] == max_k }
        decreases n - i
    {
        buf[i.wrapping_sub(4)] = ord.to_key(unsafe v.ptr[lo + i]);
        i += 1;
    }
    let v2 = Simd::<K, 2>::from_array([buf[0], buf[1]]);
    let v3 = Simd::<K, 2>::from_array([buf[2], buf[3]]);
    assert (n <= 5 ==> buf[1] == max_k) && (n <= 6 ==> buf[2] == max_k) && (n <= 7 ==> buf[3] == max_k) by {};
    simd_v2_key_match::<T, K, O>(v0, s0, lo as int, n as int);
    simd_v2_key_match::<T, K, O>(v1, s0, lo as int + 2, n as int - 2);
    simd_v2_key_match::<T, K, O>(v2, s0, lo as int + 4, n as int - 4);
    simd_v2_key_match::<T, K, O>(v3, s0, lo as int + 6, n as int - 6);
    simd_v2_pad_match(v0, n as int, max_k);
    simd_v2_pad_match(v1, n as int - 2, max_k);
    simd_v2_pad_match(v2, n as int - 4, max_k);
    simd_v2_pad_match(v3, n as int - 6, max_k);
    seq_cat4_key_match::<T, K, 2, O>(simd_seq(v0), simd_seq(v1), simd_seq(v2), simd_seq(v3), s0, lo as int, n as int);
    seq_cat4_pad_match(simd_seq(v0), simd_seq(v1), simd_seq(v2), simd_seq(v3), n as int, max_k);
    return (v0, v1, v2, v3);
}

@always_inline
const fn simd_store_v2_8<T: SimdElement + Ord + Copy, K: SimdMax, O: SimdOrder<T, K, 2>>(
    v: []mut T,
    lo: usize,
    hi: usize,
    ord: O,
    r0: Simd<K, 2>,
    r1: Simd<K, 2>,
    r2: Simd<K, 2>,
    r3: Simd<K, 2>,
)
    requires lo <= hi && hi <= v.len() && hi - lo > 4 && hi - lo <= 8
    ensures v.view().len() == old(v.view()).len()
    ensures v.view().take(lo as int) == old(v.view()).take(lo as int)
    ensures v.view().skip(hi as int) == old(v.view()).skip(hi as int)
    ensures forall q in 0..8 as int {
        q < hi as int - lo as int ==> simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3)))[q] == O::to_key_spec(
            v.view()[lo as int + q],
        )
    }
    panics if false
{
    ghost let s0 = v.view();
    let n = hi.wrapping_sub(lo);
    let t0 = ord.v_from_key(r0);
    let t1 = ord.v_from_key(r1);
    let t2 = ord.v_from_key(r2);
    let t3 = ord.v_from_key(r3);

    assert O::to_key_spec(t0[0]) == r0[0] && O::to_key_spec(t0[1]) == r0[1] && O::to_key_spec(t1[0]) == r1[0] && O::to_key_spec(
        t1[1],
    ) == r1[1] && O::to_key_spec(t2[0]) == r2[0] && O::to_key_spec(t2[1]) == r2[1] && O::to_key_spec(t3[0]) == r3[0] && O::to_key_spec(
        t3[1],
    ) == r3[1] by {};
    unsafe store_unaligned(v.ptr + lo, t0);
    unsafe store_unaligned(v.ptr + lo + 2, t1);
    let out: [T; 4] = [t2[0], t2[1], t3[0], t3[1]];
    let mut j: usize = 4;
    while j < n
        invariant 4 <= j && j <= n && v.view().len() == s0.len()
        invariant v.view().take(lo as int) == s0.take(lo as int) && v.view().skip(hi as int) == s0.skip(hi as int)
        invariant O::to_key_spec(v.view()[lo as int]) == r0[0]
        invariant O::to_key_spec(v.view()[lo as int + 1]) == r0[1]
        invariant O::to_key_spec(v.view()[lo as int + 2]) == r1[0]
        invariant O::to_key_spec(v.view()[lo as int + 3]) == r1[1]
        invariant forall q in 4..j as int { v.view()[lo as int + q] == out[(q - 4) as usize] }
        decreases n - j
    {
        ghost let sb = v.view();
        unsafe v.ptr[lo + j] = out[j.wrapping_sub(4)];
        assert v.view().take(lo as int) == sb.take(lo as int) && v.view().skip(hi as int) == sb.skip(hi as int) by {};
        j += 1;
    }
    simd_v2_key_match::<T, K, O>(r0, v.view(), lo as int, n as int);
    simd_v2_key_match::<T, K, O>(r1, v.view(), lo as int + 2, n as int - 2);
    simd_v2_key_match::<T, K, O>(r2, v.view(), lo as int + 4, n as int - 4);
    simd_v2_key_match::<T, K, O>(r3, v.view(), lo as int + 6, n as int - 6);
    seq_cat4_key_match::<T, K, 2, O>(
        simd_seq(r0),
        simd_seq(r1),
        simd_seq(r2),
        simd_seq(r3),
        v.view(),
        lo as int,
        n as int,
    );
}

const fn simd_sort_small_v2_8<T: SimdElement + Ord + Copy, K: SimdMax, O: SimdOrder<T, K, 2>>(
    v: []mut T,
    lo: usize,
    hi: usize,
    ord: O,
    max_k: K,
)
    requires lo <= hi && hi <= v.len() && hi - lo > 4 && hi - lo <= 8
    requires max_k == O::key_max_spec()
    ensures v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures seq_perm(v.view(), old(v.view()))
    ensures seq_sorted_range::<T, OrdLess<T>>(v.view(), lo as int, hi as int)
    panics if false
{
    ghost let s0 = v.view();
    let (v0, v1, v2, v3) = simd_load_v2_8(v, lo, hi, ord, max_k);
    let (r0, r1, r2, r3) = simd_sort8_v2(v0, v1, v2, v3);
    simd_store_v2_8(v, lo, hi, ord, r0, r1, r2, r3);

    assert seq_eq_outside(v.view(), s0, lo as int, hi as int) && seq_perm(v.view(), s0) && seq_sorted_range::<
        T,
        OrdLess<T>
    >(v.view(), lo as int, hi as int) by {
        simd_seq_props(v0);
        simd_seq_props(v1);
        simd_seq_props(v2);
        simd_seq_props(v3);
        simd_seq_props(r0);
        simd_seq_props(r1);
        simd_seq_props(r2);
        simd_seq_props(r3);
        let padded = simd_seq(v0).concat(simd_seq(v1)).concat(simd_seq(v2).concat(simd_seq(v3)));
        let sorted_k = simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3)));
        simd_sort_finish_padded(ord, s0, v.view(), lo as int, hi as int, padded, sorted_k, max_k);
    };
}

@always_inline
const fn simd_sort_small_v2_4<T: SimdElement + Ord + Copy, K: SimdMax, O: SimdOrder<T, K, 2>>(
    v: []mut T,
    lo: usize,
    hi: usize,
    ord: O,
    max_k: K,
)
    requires lo <= hi && hi <= v.len() && hi - lo > 2 && hi - lo <= 4 && max_k == O::key_max_spec()
    ensures v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures seq_perm(v.view(), old(v.view()))
    ensures seq_sorted_range::<T, OrdLess<T>>(v.view(), lo as int, hi as int)
    panics if false
{
    ghost let s0 = v.view();
    let n = hi.wrapping_sub(lo);
    let v0 = ord.v_to_key(unsafe load_unaligned::<T, 2>(v.ptr + lo));
    let mut buf: [K; 2] = [max_k; 2];
    let mut i: usize = 2;
    while i < n
        invariant 2 <= i && i <= n && v.view() == s0
        invariant forall q in 2..i as int { buf[(q - 2) as usize] == O::to_key_spec(s0[lo as int + q]) }
        invariant forall q in i as int..4 { buf[(q - 2) as usize] == max_k }
        decreases n - i
    {
        buf[i.wrapping_sub(2)] = ord.to_key(unsafe v.ptr[lo + i]);
        i += 1;
    }
    let v1 = Simd::<K, 2>::from_array(buf);
    let (r0, r1) = simd_sort4_v2(v0, v1);
    let t0 = ord.v_from_key(r0);
    let t1 = ord.v_from_key(r1);

    assert O::to_key_spec(t0[0]) == r0[0] && O::to_key_spec(t0[1]) == r0[1] && O::to_key_spec(t1[0]) == r1[0] && O::to_key_spec(
        t1[1],
    ) == r1[1] by {};
    unsafe store_unaligned(v.ptr + lo, t0);
    let s1 = t1.to_array();
    let mut j: usize = 2;
    while j < n
        invariant 2 <= j && j <= n && v.view().len() == s0.len()
        invariant v.view().take(lo as int) == s0.take(lo as int) && v.view().skip(hi as int) == s0.skip(hi as int)
        invariant O::to_key_spec(v.view()[lo as int]) == r0[0]
        invariant O::to_key_spec(v.view()[lo as int + 1]) == r0[1]
        invariant forall q in 2..j as int { O::to_key_spec(v.view()[lo as int + q]) == r1[(q - 2) as usize] }
        decreases n - j
    {
        unsafe v.ptr[lo + j] = s1[j.wrapping_sub(2)];
        j += 1;
    }

    assert seq_eq_outside(v.view(), s0, lo as int, hi as int) && seq_perm(v.view(), s0) && seq_sorted_range::<
        T,
        OrdLess<T>
    >(v.view(), lo as int, hi as int) by {
        simd_v2_key_match::<T, K, O>(v0, s0, lo as int, n as int);
        simd_v2_key_match::<T, K, O>(v1, s0, lo as int + 2, n as int - 2);
        simd_v2_pad_match(v0, n as int, max_k);
        simd_v2_pad_match(v1, n as int - 2, max_k);
        simd_v2_key_match::<T, K, O>(r0, v.view(), lo as int, n as int);
        simd_v2_key_match::<T, K, O>(r1, v.view(), lo as int + 2, n as int - 2);
        let padded = simd_seq(v0).concat(simd_seq(v1));
        let sorted_k = simd_seq(r0).concat(simd_seq(r1));
        seq_cat2_key_match::<T, K, 2, O>(simd_seq(v0), simd_seq(v1), s0, lo as int, n as int);
        seq_cat2_pad_match(simd_seq(v0), simd_seq(v1), n as int, max_k);
        seq_cat2_key_match::<T, K, 2, O>(simd_seq(r0), simd_seq(r1), v.view(), lo as int, n as int);
        simd_sort_finish_padded(ord, s0, v.view(), lo as int, hi as int, padded, sorted_k, max_k);
    };
}

const fn simd_sort_small_v2<T: SimdElement + Ord + Copy, K: SimdMax, O: SimdOrder<T, K, 2>>(
    v: []mut T,
    lo: usize,
    hi: usize,
    ord: O,
)
    requires lo <= hi && hi <= v.len() && hi - lo <= 16
    ensures v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures seq_perm(v.view(), old(v.view()))
    ensures seq_sorted_range::<T, OrdLess<T>>(v.view(), lo as int, hi as int)
    panics if false
{
    ghost let s0 = v.view();
    seq_perm_refl(s0);
    seq_eq_outside_refl(s0, lo as int, hi as int);
    let n = hi.wrapping_sub(lo);
    if n < 2 {
        seq_sorted_range_from_adj::<T>(s0, lo as int, hi as int);
        return;
    }
    if n == 2 {
        let a = unsafe v.ptr[lo];
        let b = unsafe v.ptr[lo + 1];
        let ka = ord.to_key(a);
        let kb = ord.to_key(b);
        ord.key_lt(b, a, kb, ka);
        ord.key_lt(a, b, ka, kb);
        if ka > kb {
            unsafe v.ptr[lo] = b;
            unsafe v.ptr[lo + 1] = a;
            assert v.view() == s0.update(lo as int, b).update(lo as int + 1, a) by {};
            seq_perm_swap(s0, lo as int, lo as int + 1);
            seq_eq_outside_from_take_skip(v.view(), s0, lo as int, hi as int);
            assert !T::less(&a, &b) by {
                T::less_irrefl(&a);
                if T::less(&a, &b) {
                    T::less_trans(&a, &b, &a);
                }
            };
        }
        seq_sorted_range_from_adj::<T>(v.view(), lo as int, hi as int);
        return;
    }
    let max_k = ord.key_max();
    if n <= 4 {
        simd_sort_small_v2_4(v, lo, hi, ord, max_k);
        return;
    }
    if n <= 8 {
        simd_sort_small_v2_8(v, lo, hi, ord, max_k);
        return;
    }
    simd_sort_small_v2_16(v, lo, hi, ord, max_k);
}

spec fn seq_bitonic_up_to<K: SimdMax>(s: Seq<K>, k: nat) bool
    decreases k
{
    return if k == 0 {
        true
    } else {
        seq_bitonic_up_to(s, k - 1) && (k as int - 1 < s.len() ==> seq_bitonic_at(s, s[k as int - 1]))
    };
}

lemma seq_bitonic_up_to_get<K: SimdMax>(s: Seq<K>, m: nat, j: int)
    requires seq_bitonic_up_to(s, m) && 0 <= j && j < m as int && j < s.len()
    ensures seq_bitonic_at(s, s[j])
    decreases m
{
    if j < m as int - 1 {
        seq_bitonic_up_to_get(s, m - 1, j);
    }
}

lemma bitonic_up_to_from_sorted_rev<K: SimdMax>(a: Seq<K>, b: Seq<K>, rb: Seq<K>)
    requires seq_sorted(a) && seq_sorted(b) && seq_is_rev(rb, b)
    ensures seq_bitonic_up_to(a.concat(rb), a.len() + rb.len())
{
    let s = a.concat(rb);
    let tot = s.len() as int;
    let mut k: int = 0;
    while k < tot
        invariant 0 <= k && k <= tot
        invariant seq_bitonic_up_to(s, k as nat)
        decreases tot - k
    {
        bitonic_from_sorted_rev(a, b, rb, s[k]);
        k += 1;
    }
}

lemma bitonic_half_clean_le_all<K: SimdMax>(a: Seq<K>, b: Seq<K>, lo: Seq<K>, hi: Seq<K>)
    requires a.len() == b.len() && lo.len() == a.len() && hi.len() == a.len()
    requires seq_bitonic_up_to(a.concat(b), a.len() + b.len())
    requires seq_cx_pair(a, b, lo, hi)
    ensures forall i in 0..lo.len() as int { forall j in 0..hi.len() as int { !K::less(&hi[j], &lo[i]) } }
{
    let m = a.len() as int;
    let s = a.concat(b);
    let mut k: int = 0;
    while k < m
        invariant 0 <= k && k <= m
        invariant forall i in 0..k { forall j in 0..m { !K::less(&hi[j], &lo[i]) } }
        decreases m - k
    {
        if K::less(&a[k], &b[k]) {
            assert lo[k] == a[k] && s[k] == a[k] by {};
            seq_bitonic_up_to_get(s, (2 * m) as nat, k);
        } else {
            if !K::less(&b[k], &a[k]) {
                K::max_antisym(a[k], b[k]);
            }
            assert lo[k] == b[k] && s[m + k] == b[k] by {};
            seq_bitonic_up_to_get(s, (2 * m) as nat, m + k);
        }
        bitonic_half_le_at(a, b, lo, hi, k);
        k += 1;
    }
}

lemma bitonic_half_clean_up_to<K: SimdMax>(a: Seq<K>, b: Seq<K>, lo: Seq<K>, hi: Seq<K>)
    requires a.len() == b.len() && lo.len() == a.len() && hi.len() == a.len()
    requires seq_bitonic_up_to(a.concat(b), a.len() + b.len())
    requires seq_cx_pair(a, b, lo, hi)
    ensures seq_bitonic_up_to(lo, lo.len())
    ensures seq_bitonic_up_to(hi, hi.len())
    ensures seq_perm(lo.concat(hi), a.concat(b))
    ensures forall i in 0..lo.len() as int { forall j in 0..hi.len() as int { !K::less(&hi[j], &lo[i]) } }
{
    let m = a.len() as int;
    let s = a.concat(b);
    seq_cx_pair_perm(a, b, lo, hi);
    bitonic_half_clean_le_all(a, b, lo, hi);
    let mut k: int = 0;
    while k < m
        invariant 0 <= k && k <= m
        invariant seq_bitonic_up_to(lo, k as nat)
        invariant seq_bitonic_up_to(hi, k as nat)
        decreases m - k
    {
        if K::less(&a[k], &b[k]) {
            assert lo[k] == a[k] && hi[k] == b[k] && s[k] == a[k] && s[m + k] == b[k] by {};
            seq_bitonic_up_to_get(s, (2 * m) as nat, k);
            seq_bitonic_up_to_get(s, (2 * m) as nat, m + k);
        } else {
            if !K::less(&b[k], &a[k]) {
                K::max_antisym(a[k], b[k]);
            }
            assert lo[k] == b[k] && hi[k] == a[k] && s[k] == a[k] && s[m + k] == b[k] by {};
            seq_bitonic_up_to_get(s, (2 * m) as nat, m + k);
            seq_bitonic_up_to_get(s, (2 * m) as nat, k);
        }
        bitonic_half_clean(a, b, lo, hi, lo[k]);
        bitonic_half_clean(a, b, lo, hi, hi[k]);
        k += 1;
    }
}

lemma bitonic_combine_cleaned<K: SimdMax>(a: Seq<K>, b: Seq<K>, lo: Seq<K>, hi: Seq<K>, r_lo: Seq<K>, r_hi: Seq<K>)
    requires a.len() == b.len() && lo.len() == a.len() && hi.len() == a.len()
    requires seq_perm(lo.concat(hi), a.concat(b))
    requires forall i in 0..lo.len() as int { forall j in 0..hi.len() as int { !K::less(&hi[j], &lo[i]) } }
    requires seq_perm(r_lo, lo) && seq_sorted(r_lo)
    requires seq_perm(r_hi, hi) && seq_sorted(r_hi)
    ensures seq_perm(r_lo.concat(r_hi), a.concat(b))
    ensures seq_sorted(r_lo.concat(r_hi))
{
    seq_perm_concat(r_lo, r_hi, lo, hi);
    perm_trans_cf(r_lo.concat(r_hi), lo.concat(hi), a.concat(b));
    seq_le_across_perms(lo, hi, r_lo, r_hi);
    seq_sorted_concat_le(r_lo, r_hi);
}

lemma ord_le_trans<K: Ord>(a: &K, b: &K, c: &K)
    requires !K::less(b, a) && !K::less(c, b)
    ensures !K::less(c, a)
{
    if K::less(c, a) {
        K::less_total(a, b);
        if K::less(a, b) {
            K::less_trans(c, a, b);
        } else {
            K::less_equiv(a, b, c);
        }
    }
}

lemma cx2_pair_ok<K: SimdMax>(x: K, y: K, lo: K, hi: K)
    requires lo == if K::less(&x, &y) {
        x
    } else {
        y
    }
    requires hi == if K::less(&y, &x) {
        x
    } else {
        y
    } || hi == if K::less(&x, &y) {
        y
    } else {
        x
    }
    ensures hi == if K::less(&x, &y) {
        y
    } else {
        x
    }
    ensures !K::less(&hi, &lo)
    ensures seq_perm(Seq::<K>::empty().push(lo).push(hi), Seq::<K>::empty().push(x).push(y))
    ensures seq_sorted(Seq::<K>::empty().push(lo).push(hi))
{
    let s0 = Seq::<K>::empty().push(x).push(y);
    let s1 = Seq::<K>::empty().push(lo).push(hi);
    if K::less(&x, &y) {
        K::less_irrefl(&x);
        if K::less(&y, &x) {
            K::less_trans(&x, &y, &x);
        }
        assert hi == y && s1 == s0 by {};
        seq_perm_refl(s0);
    } else if K::less(&y, &x) {
        assert hi == x && s1 == s0.update(0, y).update(1, x) by {};
        seq_perm_swap(s0, 0, 1);
    } else {
        K::max_antisym(x, y);
        assert hi == x && s1 == s0 by {};
        seq_perm_refl(s0);
    }
}

lemma seq_count_4<K>(x0: K, x1: K, x2: K, x3: K, t: K)
    ensures seq_count(Seq::<K>::empty().push(x0).push(x1).push(x2).push(x3), t) as int == if x0 == t {
        1 as int
    } else {
        0 as int
    } + if x1 == t {
        1
    } else {
        0
    } + if x2 == t {
        1
    } else {
        0
    } + if x3 == t {
        1
    } else {
        0
    }
{
    let e = Seq::<K>::empty();
    seq_count_push(e, x0, t);
    seq_count_push(e.push(x0), x1, t);
    seq_count_push(e.push(x0).push(x1), x2, t);
    seq_count_push(e.push(x0).push(x1).push(x2), x3, t);
}

lemma sort4_step_counts<K: SimdMax>(
    x0: K,
    x1: K,
    x2: K,
    x3: K,
    a0: K,
    a1: K,
    a2: K,
    a3: K,
    b0: K,
    b1: K,
    b2: K,
    b3: K,
    c1: K,
    c2: K,
    t: K,
)
    requires a0 == if K::less(&x0, &x1) {
        x0
    } else {
        x1
    } && a1 == if K::less(&x0, &x1) {
        x1
    } else {
        x0
    }
    requires a2 == if K::less(&x2, &x3) {
        x2
    } else {
        x3
    } && a3 == if K::less(&x2, &x3) {
        x3
    } else {
        x2
    }
    requires b0 == if K::less(&a0, &a2) {
        a0
    } else {
        a2
    } && b2 == if K::less(&a0, &a2) {
        a2
    } else {
        a0
    }
    requires b1 == if K::less(&a1, &a3) {
        a1
    } else {
        a3
    } && b3 == if K::less(&a1, &a3) {
        a3
    } else {
        a1
    }
    requires c1 == if K::less(&b1, &b2) {
        b1
    } else {
        b2
    } && c2 == if K::less(&b1, &b2) {
        b2
    } else {
        b1
    }
    ensures seq_count(Seq::<K>::empty().push(b0).push(c1).push(c2).push(b3), t) == seq_count(
        Seq::<K>::empty().push(x0).push(x1).push(x2).push(x3),
        t,
    )
{
    seq_count_4(x0, x1, x2, x3, t);
    seq_count_4(b0, c1, c2, b3, t);
}

lemma sort4_net_lane<K: SimdMax>(
    x0: K,
    x1: K,
    x2: K,
    x3: K,
    a0: K,
    a1: K,
    a2: K,
    a3: K,
    b0: K,
    b1: K,
    b2: K,
    b3: K,
    c1: K,
    c2: K,
)
    requires a0 == if K::less(&x0, &x1) {
        x0
    } else {
        x1
    } && a1 == if K::less(&x0, &x1) {
        x1
    } else {
        x0
    }
    requires a2 == if K::less(&x2, &x3) {
        x2
    } else {
        x3
    } && a3 == if K::less(&x2, &x3) {
        x3
    } else {
        x2
    }
    requires b0 == if K::less(&a0, &a2) {
        a0
    } else {
        a2
    } && b2 == if K::less(&a0, &a2) {
        a2
    } else {
        a0
    }
    requires b1 == if K::less(&a1, &a3) {
        a1
    } else {
        a3
    } && b3 == if K::less(&a1, &a3) {
        a3
    } else {
        a1
    }
    requires c1 == if K::less(&b1, &b2) {
        b1
    } else {
        b2
    } && c2 == if K::less(&b1, &b2) {
        b2
    } else {
        b1
    }
    ensures seq_sorted(Seq::<K>::empty().push(b0).push(c1).push(c2).push(b3))
    ensures seq_perm(
        Seq::<K>::empty().push(b0).push(c1).push(c2).push(b3),
        Seq::<K>::empty().push(x0).push(x1).push(x2).push(x3),
    )
{
    cx2_pair_ok(x0, x1, a0, a1);
    cx2_pair_ok(x2, x3, a2, a3);
    cx2_pair_ok(a0, a2, b0, b2);
    cx2_pair_ok(a1, a3, b1, b3);
    cx2_pair_ok(b1, b2, c1, c2);
    assert !K::less(&a0, &b0) && !K::less(&a2, &b0) by {
        if K::less(&a0, &a2) {
            K::less_irrefl(&a0);
        } else {
            K::less_irrefl(&a2);
        }
    };
    ord_le_trans(&b0, &a0, &a1);
    ord_le_trans(&b0, &a2, &a3);
    assert !K::less(&b1, &b0) && !K::less(&b2, &b0) by {};
    assert !K::less(&c1, &b0) by {};
    assert !K::less(&b3, &a1) && !K::less(&b3, &a3) by {
        if K::less(&a1, &a3) {
            K::less_irrefl(&a3);
        } else {
            K::less_irrefl(&a1);
        }
    };
    ord_le_trans(&a0, &a1, &b3);
    ord_le_trans(&a2, &a3, &b3);
    assert !K::less(&b3, &b1) && !K::less(&b3, &b2) by {};
    assert !K::less(&b3, &c2) by {};
    ord_le_trans(&b0, &c1, &c2);
    ord_le_trans(&b0, &c2, &b3);
    ord_le_trans(&c1, &c2, &b3);
    let sx = Seq::<K>::empty().push(x0).push(x1).push(x2).push(x3);
    let sr = Seq::<K>::empty().push(b0).push(c1).push(c2).push(b3);
    assert seq_sorted(sr) by {};
    let mut k: int = 0;
    while k < 4
        invariant 0 <= k && k <= 4
        invariant forall q in 0..k {
            seq_count(sr, sr[q]) == seq_count(sx, sr[q]) && seq_count(sr, sx[q]) == seq_count(sx, sx[q])
        }
        decreases 4 - k
    {
        sort4_step_counts(x0, x1, x2, x3, a0, a1, a2, a3, b0, b1, b2, b3, c1, c2, sr[k]);
        sort4_step_counts(x0, x1, x2, x3, a0, a1, a2, a3, b0, b1, b2, b3, c1, c2, sx[k]);
        k += 1;
    }
}

lemma seq_count_v4<K: SimdElement>(v: Simd<K, 4>, t: K)
    ensures seq_count(simd_seq(v), t) as int == if v[0] == t {
        1 as int
    } else {
        0 as int
    } + if v[1] == t {
        1
    } else {
        0
    } + if v[2] == t {
        1
    } else {
        0
    } + if v[3] == t {
        1
    } else {
        0
    }
{
    simd_seq_props(v);
    assert simd_seq(v) == Seq::<K>::empty().push(v[0]).push(v[1]).push(v[2]).push(v[3]) by {};
    seq_count_4(v[0], v[1], v[2], v[3], t);
}

spec fn eq_bit<T>(a: T, b: T) int {
    return if a == b {
        1
    } else {
        0
    };
}

lemma eq_bit_sum4<K>(a: K, b: K, c: K, d: K, t: K)
    ensures seq_count(Seq::<K>::empty().push(a).push(b).push(c).push(d), t) as int == eq_bit(a, t) + eq_bit(b, t) + eq_bit(
        c,
        t,
    ) + eq_bit(d, t)
{
    seq_count_4(a, b, c, d, t);
}

lemma eq_bit_sum_v4<K: SimdElement>(v: Simd<K, 4>, t: K)
    ensures seq_count(simd_seq(v), t) as int == eq_bit(v[0], t) + eq_bit(v[1], t) + eq_bit(v[2], t) + eq_bit(v[3], t)
{
    seq_count_v4(v, t);
}

lemma transpose4_count<K: SimdMax>(
    v0: Simd<K, 4>,
    v1: Simd<K, 4>,
    v2: Simd<K, 4>,
    v3: Simd<K, 4>,
    s0: Simd<K, 4>,
    s1: Simd<K, 4>,
    s2: Simd<K, 4>,
    s3: Simd<K, 4>,
    t: K,
)
    requires seq_perm(simd_seq(s0), Seq::<K>::empty().push(v0[0]).push(v1[0]).push(v2[0]).push(v3[0]))
    requires seq_perm(simd_seq(s1), Seq::<K>::empty().push(v0[1]).push(v1[1]).push(v2[1]).push(v3[1]))
    requires seq_perm(simd_seq(s2), Seq::<K>::empty().push(v0[2]).push(v1[2]).push(v2[2]).push(v3[2]))
    requires seq_perm(simd_seq(s3), Seq::<K>::empty().push(v0[3]).push(v1[3]).push(v2[3]).push(v3[3]))
    ensures seq_count(simd_seq(s0).concat(simd_seq(s1)).concat(simd_seq(s2).concat(simd_seq(s3))), t) == seq_count(
        simd_seq(v0).concat(simd_seq(v1)).concat(simd_seq(v2).concat(simd_seq(v3))),
        t,
    )
{
    let sv0 = simd_seq(v0);
    let sv1 = simd_seq(v1);
    let sv2 = simd_seq(v2);
    let sv3 = simd_seq(v3);
    let ss0 = simd_seq(s0);
    let ss1 = simd_seq(s1);
    let ss2 = simd_seq(s2);
    let ss3 = simd_seq(s3);
    seq_count_concat(ss0, ss1, t);
    seq_count_concat(ss2, ss3, t);
    seq_count_concat(ss0.concat(ss1), ss2.concat(ss3), t);
    seq_count_concat(sv0, sv1, t);
    seq_count_concat(sv2, sv3, t);
    seq_count_concat(sv0.concat(sv1), sv2.concat(sv3), t);
    eq_bit_sum_v4(v0, t);
    eq_bit_sum_v4(v1, t);
    eq_bit_sum_v4(v2, t);
    eq_bit_sum_v4(v3, t);
    let e = Seq::<K>::empty();
    let c0 = e.push(v0[0]).push(v1[0]).push(v2[0]).push(v3[0]);
    let c1 = e.push(v0[1]).push(v1[1]).push(v2[1]).push(v3[1]);
    let c2 = e.push(v0[2]).push(v1[2]).push(v2[2]).push(v3[2]);
    let c3 = e.push(v0[3]).push(v1[3]).push(v2[3]).push(v3[3]);
    seq_perm_count(ss0, c0, t);
    seq_perm_count(ss1, c1, t);
    seq_perm_count(ss2, c2, t);
    seq_perm_count(ss3, c3, t);
    eq_bit_sum4(v0[0], v1[0], v2[0], v3[0], t);
    eq_bit_sum4(v0[1], v1[1], v2[1], v3[1], t);
    eq_bit_sum4(v0[2], v1[2], v2[2], v3[2], t);
    eq_bit_sum4(v0[3], v1[3], v2[3], v3[3], t);
}

lemma simd_rev4<K: SimdElement>(br: Simd<K, 4>, b: Simd<K, 4>)
    requires br[0] == b[3] && br[1] == b[2] && br[2] == b[1] && br[3] == b[0]
    ensures seq_is_rev(simd_seq(br), simd_seq(b))
{
    simd_seq_props(b);
    simd_seq_props(br);
    let sb = simd_seq(b);
    let sbr = simd_seq(br);
    assert sbr[0] == sb[3] && sbr[1] == sb[2] && sbr[2] == sb[1] && sbr[3] == sb[0] by {};
    let mut k: int = 0;
    while k < 4
        invariant 0 <= k && k <= 4
        invariant forall q in 0..k { sbr[q] == sb[3 - q] }
        decreases 4 - k
    {
        if k == 0 {
            assert sbr[0] == sb[3] by {};
        } else if k == 1 {
            assert sbr[1] == sb[2] by {};
        } else if k == 2 {
            assert sbr[2] == sb[1] by {};
        } else {
            assert sbr[3] == sb[0] by {};
        }
        k += 1;
    }
}

lemma transpose4_perm<K: SimdMax>(
    v0: Simd<K, 4>,
    v1: Simd<K, 4>,
    v2: Simd<K, 4>,
    v3: Simd<K, 4>,
    s0: Simd<K, 4>,
    s1: Simd<K, 4>,
    s2: Simd<K, 4>,
    s3: Simd<K, 4>,
)
    requires seq_perm(simd_seq(s0), Seq::<K>::empty().push(v0[0]).push(v1[0]).push(v2[0]).push(v3[0]))
    requires seq_perm(simd_seq(s1), Seq::<K>::empty().push(v0[1]).push(v1[1]).push(v2[1]).push(v3[1]))
    requires seq_perm(simd_seq(s2), Seq::<K>::empty().push(v0[2]).push(v1[2]).push(v2[2]).push(v3[2]))
    requires seq_perm(simd_seq(s3), Seq::<K>::empty().push(v0[3]).push(v1[3]).push(v2[3]).push(v3[3]))
    ensures seq_perm(
        simd_seq(s0).concat(simd_seq(s1)).concat(simd_seq(s2).concat(simd_seq(s3))),
        simd_seq(v0).concat(simd_seq(v1)).concat(simd_seq(v2).concat(simd_seq(v3))),
    )
{
    simd_seq_props(v0);
    simd_seq_props(v1);
    simd_seq_props(v2);
    simd_seq_props(v3);
    simd_seq_props(s0);
    simd_seq_props(s1);
    simd_seq_props(s2);
    simd_seq_props(s3);
    let lhs = simd_seq(s0).concat(simd_seq(s1)).concat(simd_seq(s2).concat(simd_seq(s3)));
    let rhs = simd_seq(v0).concat(simd_seq(v1)).concat(simd_seq(v2).concat(simd_seq(v3)));
    let mut k: int = 0;
    while k < 16
        invariant 0 <= k && k <= 16
        invariant forall q in 0..k {
            seq_count(lhs, lhs[q]) == seq_count(rhs, lhs[q]) && seq_count(lhs, rhs[q]) == seq_count(rhs, rhs[q])
        }
        decreases 16 - k
    {
        transpose4_count(v0, v1, v2, v3, s0, s1, s2, s3, lhs[k]);
        transpose4_count(v0, v1, v2, v3, s0, s1, s2, s3, rhs[k]);
        k += 1;
    }
    seq_perm_intro(lhs, rhs);
}

lemma seq_count_eq<T>(a: Seq<T>, b: Seq<T>, x: T)
    requires a == b
    ensures seq_count(a, x) == seq_count(b, x)
    decreases a.len()
{
    if a.len() > 0 {
        assert a.take(a.len() - 1) == b.take(b.len() - 1) by {};
        seq_count_eq(a.take(a.len() - 1), b.take(b.len() - 1), x);
    }
}

lemma seq_eq_sorted_perm<K: Ord>(a: Seq<K>, b: Seq<K>, oa: Seq<K>, ob: Seq<K>)
    requires a == b
    requires oa == ob
    requires seq_sorted(b)
    requires seq_perm(b, ob)
    ensures seq_sorted(a)
    ensures seq_perm(a, oa)
{
    assert forall i in 0..a.len() as int { a[i] == b[i] } by {};
    assert forall i in 0..oa.len() as int { oa[i] == ob[i] } by {};
    let mut k: int = 0;
    while k < a.len() as int
        invariant 0 <= k && k <= a.len() as int
        invariant forall q in 0..k {
            seq_count(a, a[q]) == seq_count(oa, a[q]) && seq_count(a, oa[q]) == seq_count(oa, oa[q])
        }
        decreases a.len() as int - k
    {
        seq_count_eq(a, b, a[k]);
        seq_count_eq(oa, ob, a[k]);
        seq_perm_count(b, ob, a[k]);
        seq_count_eq(a, b, oa[k]);
        seq_count_eq(oa, ob, oa[k]);
        seq_perm_count(b, ob, oa[k]);
        k += 1;
    }
    seq_perm_intro(a, oa);
}

lemma seq_eq_outside_preserve4<T>(a: Seq<T>, b: Seq<T>, lo: int, hi: int, k: int)
    requires seq_eq_outside(a, b, lo, hi) && 0 <= k && k + 4 <= lo
    ensures a[k] == b[k] && a[k + 1] == b[k + 1] && a[k + 2] == b[k + 2] && a[k + 3] == b[k + 3]
{
    seq_eq_outside_at(a, b, lo, hi, k);
    seq_eq_outside_at(a, b, lo, hi, k + 1);
    seq_eq_outside_at(a, b, lo, hi, k + 2);
    seq_eq_outside_at(a, b, lo, hi, k + 3);
}

lemma simd_v4_cat2_sorted_perm<K: SimdElement + Ord>(
    r: Simd<K, 4>,
    v: Simd<K, 4>,
    r_lo: Seq<K>,
    r_hi: Seq<K>,
    v_lo: Seq<K>,
    v_hi: Seq<K>,
)
    requires r_lo.len() == 2 && r_hi.len() == 2 && v_lo.len() == 2 && v_hi.len() == 2
    requires r_lo[0] == r[0] && r_lo[1] == r[1] && r_hi[0] == r[2] && r_hi[1] == r[3]
    requires v_lo[0] == v[0] && v_lo[1] == v[1] && v_hi[0] == v[2] && v_hi[1] == v[3]
    requires seq_sorted(r_lo.concat(r_hi))
    requires seq_perm(r_lo.concat(r_hi), v_lo.concat(v_hi))
    ensures seq_sorted(simd_seq(r))
    ensures seq_perm(simd_seq(r), simd_seq(v))
{
    simd_seq_props(r);
    simd_seq_props(v);
    let sr = simd_seq(r);
    let sv = simd_seq(v);
    let rr = r_lo.concat(r_hi);
    let vv = v_lo.concat(v_hi);
    assert sr.len() == 4 && rr.len() == 4 && sv.len() == 4 && vv.len() == 4 by {};
    assert sr[0] == rr[0] && sr[1] == rr[1] && sr[2] == rr[2] && sr[3] == rr[3] by {};
    assert sv[0] == vv[0] && sv[1] == vv[1] && sv[2] == vv[2] && sv[3] == vv[3] by {};
    let mut k: int = 0;
    while k < 4
        invariant 0 <= k && k <= 4
        invariant forall q in 0..k { sr[q] == rr[q] && sv[q] == vv[q] }
        decreases 4 - k
    {
        if k == 0 {
            assert sr[0] == rr[0] && sv[0] == vv[0] by {};
        } else if k == 1 {
            assert sr[1] == rr[1] && sv[1] == vv[1] by {};
        } else if k == 2 {
            assert sr[2] == rr[2] && sv[2] == vv[2] by {};
        } else {
            assert sr[3] == rr[3] && sv[3] == vv[3] by {};
        }
        k += 1;
    }
    assert sr == rr by {};
    assert sv == vv by {};
    seq_eq_sorted_perm(sr, rr, sv, vv);
}

lemma seq_bitonic_up_to_eq<K: SimdMax>(s1: Seq<K>, s2: Seq<K>, k: nat)
    requires s1 == s2
    requires seq_bitonic_up_to(s1, k)
    ensures seq_bitonic_up_to(s2, k)
{}

lemma seq_take_skip_from_eq_outside<T>(a: Seq<T>, b: Seq<T>, lo: int, hi: int)
    requires seq_eq_outside(a, b, lo, hi) && 0 <= lo && lo <= hi && hi <= a.len()
    ensures a.take(lo) == b.take(lo) && a.skip(hi) == b.skip(hi)
{
    assert a.take(lo) == b.take(lo) by {
        assert a.take(lo).len() == b.take(lo).len() by {};
        assert forall k in 0..lo { a.take(lo)[k] == b.take(lo)[k] } by {};
    };
    assert a.skip(hi) == b.skip(hi) by {
        assert a.skip(hi).len() == b.skip(hi).len() by {};
        assert forall k in 0..a.len() - hi { a.skip(hi)[k] == b.skip(hi)[k] } by {};
    };
}

@always_inline
const fn simd_clean_v4<K: SimdMax>(v: Simd<K, 4>) Simd<K, 4>
    requires seq_bitonic_up_to(simd_seq(v), 4)
    ensures |r| seq_perm(simd_seq(r), simd_seq(v)) && seq_sorted(simd_seq(r))
    panics if false
{
    let m2 = Mask::<4>::from_array([false, false, true, true]);
    let m1 = Mask::<4>::from_array([false, true, false, true]);
    let s2 = swizzle(v, [2, 3, 0, 1]);
    let v1 = m2.choose(v.max(s2), v.min(s2));
    let s1 = swizzle(v1, [1, 0, 3, 2]);
    let r = m1.choose(v1.max(s1), v1.min(s1));
    assert seq_perm(simd_seq(r), simd_seq(v)) && seq_sorted(simd_seq(r)) by {
        simd_seq_props(v);
        simd_seq_props(v1);
        simd_seq_props(r);
        let a = Seq::<K>::empty().push(v[0]).push(v[1]);
        let b = Seq::<K>::empty().push(v[2]).push(v[3]);
        let lo = Seq::<K>::empty().push(v1[0]).push(v1[1]);
        let hi = Seq::<K>::empty().push(v1[2]).push(v1[3]);
        let r_lo = Seq::<K>::empty().push(r[0]).push(r[1]);
        let r_hi = Seq::<K>::empty().push(r[2]).push(r[3]);
        assert simd_seq(v) == a.concat(b) by {};
        assert simd_seq(r) == r_lo.concat(r_hi) by {};
        assert a.len() + b.len() == 4 by {};
        seq_bitonic_up_to_eq(simd_seq(v), a.concat(b), 4);
        cx2_pair_ok(v[0], v[2], v1[0], v1[2]);
        cx2_pair_ok(v[1], v[3], v1[1], v1[3]);
        assert seq_cx_pair(a, b, lo, hi) by {};
        bitonic_half_clean_up_to(a, b, lo, hi);
        cx2_pair_ok(v1[0], v1[1], r[0], r[1]);
        cx2_pair_ok(v1[2], v1[3], r[2], r[3]);
        bitonic_combine_cleaned(a, b, lo, hi, r_lo, r_hi);
        simd_v4_cat2_sorted_perm(r, v, r_lo, r_hi, a, b);
    };
    return r;
}

@always_inline
const fn simd_sort_v4<K: SimdMax>(v: Simd<K, 4>) Simd<K, 4>
    ensures |r| seq_perm(simd_seq(r), simd_seq(v)) && seq_sorted(simd_seq(r))
    panics if false
{
    let m1 = Mask::<4>::from_array([false, true, false, true]);
    let m2 = Mask::<4>::from_array([false, false, true, true]);
    let s1 = swizzle(v, [1, 0, 3, 2]);
    let v1 = m1.choose(v.max(s1), v.min(s1));
    let s2 = swizzle(v1, [3, 2, 1, 0]);
    let v2 = m2.choose(v1.max(s2), v1.min(s2));
    let s3 = swizzle(v2, [1, 0, 3, 2]);
    let r = m1.choose(v2.max(s3), v2.min(s3));
    assert seq_perm(simd_seq(r), simd_seq(v)) && seq_sorted(simd_seq(r)) by {
        simd_seq_props(v);
        simd_seq_props(v1);
        simd_seq_props(v2);
        simd_seq_props(r);
        let p0 = Seq::<K>::empty().push(v[0]).push(v[1]);
        let p1 = Seq::<K>::empty().push(v[2]).push(v[3]);
        let a = Seq::<K>::empty().push(v1[0]).push(v1[1]);
        let b = Seq::<K>::empty().push(v1[2]).push(v1[3]);
        let rb = Seq::<K>::empty().push(v1[3]).push(v1[2]);
        let lo = Seq::<K>::empty().push(v2[0]).push(v2[1]);
        let hi = Seq::<K>::empty().push(v2[3]).push(v2[2]);
        let hi_sw = Seq::<K>::empty().push(v2[2]).push(v2[3]);
        let r_lo = Seq::<K>::empty().push(r[0]).push(r[1]);
        let r_hi = Seq::<K>::empty().push(r[2]).push(r[3]);
        assert simd_seq(v) == p0.concat(p1) by {};
        assert simd_seq(r) == r_lo.concat(r_hi) by {};
        cx2_pair_ok(v[0], v[1], v1[0], v1[1]);
        cx2_pair_ok(v[2], v[3], v1[2], v1[3]);
        assert seq_is_rev(rb, b) by {};
        seq_rev_perm(rb, b);
        perm_trans_cf(rb, b, p1);
        seq_perm_concat(a, rb, p0, p1);
        cx2_pair_ok(v1[0], v1[3], v2[0], v2[3]);
        cx2_pair_ok(v1[1], v1[2], v2[1], v2[2]);
        assert seq_cx_pair(a, rb, lo, hi) by {};
        bitonic_up_to_from_sorted_rev(a, b, rb);
        bitonic_half_clean_up_to(a, rb, lo, hi);
        cx2_pair_ok(v2[0], v2[1], r[0], r[1]);
        cx2_pair_ok(v2[2], v2[3], r[2], r[3]);
        assert seq_is_rev(hi_sw, hi) by {};
        seq_rev_perm(hi_sw, hi);
        perm_trans_cf(r_hi, hi_sw, hi);
        bitonic_combine_cleaned(a, rb, lo, hi, r_lo, r_hi);
        perm_trans_cf(r_lo.concat(r_hi), a.concat(rb), p0.concat(p1));
        simd_v4_cat2_sorted_perm(r, v, r_lo, r_hi, p0, p1);
    };
    return r;
}

interface SimdBitonic<K: SimdMax, const N: usize> {
    const fn rev(v: Simd<K, N>) Simd<K, N>
        ensures |r| seq_is_rev(simd_seq(r), simd_seq(v))
        panics if false;

    const fn clean(v: Simd<K, N>) Simd<K, N>
        requires seq_bitonic_up_to(simd_seq(v), N as nat)
        ensures |r| seq_perm(simd_seq(r), simd_seq(v)) && seq_sorted(simd_seq(r))
        panics if false;
}

// 4-lane `SimdBitonic` lane-reversal and intra-vector bitonic sort primitives.
struct SimdBitonic4 {}

extend<K: SimdMax> SimdBitonic4 as SimdBitonic<K, 4> {
    @always_inline
    pub const fn rev(v: Simd<K, 4>) Simd<K, 4> {
        let r = swizzle(v, [3, 2, 1, 0]);
        simd_rev4(r, v);
        return r;
    }

    @always_inline
    pub const fn clean(v: Simd<K, 4>) Simd<K, 4> {
        return simd_clean_v4(v);
    }
}

@always_inline
const fn simd_merge2<K: SimdMax, const N: usize, B: SimdBitonic<K, N>>(a: Simd<K, N>, b: Simd<K, N>) (
    Simd<K, N>,
    Simd<K, N>
)
    requires seq_sorted(simd_seq(a)) && seq_sorted(simd_seq(b))
    ensures |r| seq_perm(simd_seq(r.0).concat(simd_seq(r.1)), simd_seq(a).concat(simd_seq(b)))
    ensures |r| seq_sorted(simd_seq(r.0).concat(simd_seq(r.1)))
    panics if false
{
    let br = B::rev(b);
    let x = a.min(br);
    let y = a.max(br);

    assert seq_bitonic_up_to(simd_seq(x), N as nat) && seq_bitonic_up_to(simd_seq(y), N as nat) && seq_perm(
        simd_seq(x).concat(simd_seq(y)),
        simd_seq(a).concat(simd_seq(br)),
    ) && seq_perm(simd_seq(a).concat(simd_seq(br)), simd_seq(a).concat(simd_seq(b))) && forall i in 0..N as int {
        forall j in 0..N as int { !K::less(&simd_seq(y)[j], &simd_seq(x)[i]) }
    } by {
        simd_seq_props(a);
        simd_seq_props(b);
        simd_seq_props(br);
        simd_seq_props(x);
        simd_seq_props(y);
        seq_rev_perm(simd_seq(br), simd_seq(b));
        seq_perm_refl(simd_seq(a));
        seq_perm_concat(simd_seq(a), simd_seq(br), simd_seq(a), simd_seq(b));
        simd_minmax_cx(a, br, x, y);
        bitonic_up_to_from_sorted_rev(simd_seq(a), simd_seq(b), simd_seq(br));
        bitonic_half_clean_up_to(simd_seq(a), simd_seq(br), simd_seq(x), simd_seq(y));
    };
    let r0 = B::clean(x);
    let r1 = B::clean(y);

    assert seq_perm(simd_seq(r0).concat(simd_seq(r1)), simd_seq(a).concat(simd_seq(b))) && seq_sorted(
        simd_seq(r0).concat(simd_seq(r1)),
    ) by {
        bitonic_combine_cleaned(simd_seq(a), simd_seq(br), simd_seq(x), simd_seq(y), simd_seq(r0), simd_seq(r1));
        perm_trans_cf(
            simd_seq(r0).concat(simd_seq(r1)),
            simd_seq(a).concat(simd_seq(br)),
            simd_seq(a).concat(simd_seq(b)),
        );
    };
    return (r0, r1);
}

// Verified generic `N`-lane SIMD bitonic merge combining two sorted 2-vector sequences `(a0, a1)` and
// `(b0, b1)` into 4 sorted vectors via cross-vector compare-exchange and `B::clean2`.
@always_inline
const fn simd_merge4<K: SimdMax, const N: usize, B: SimdBitonic<K, N>>(
    a0: Simd<K, N>,
    a1: Simd<K, N>,
    b0: Simd<K, N>,
    b1: Simd<K, N>,
) (Simd<K, N>, Simd<K, N>, Simd<K, N>, Simd<K, N>)
    requires seq_sorted(simd_seq(a0).concat(simd_seq(a1)))
    requires seq_sorted(simd_seq(b0).concat(simd_seq(b1)))
    ensures |r| seq_perm(
        simd_seq(r.0).concat(simd_seq(r.1)).concat(simd_seq(r.2).concat(simd_seq(r.3))),
        simd_seq(a0).concat(simd_seq(a1)).concat(simd_seq(b0).concat(simd_seq(b1))),
    )
    ensures |r| seq_sorted(simd_seq(r.0).concat(simd_seq(r.1)).concat(simd_seq(r.2).concat(simd_seq(r.3))))
    panics if false
{
    let rb0 = B::rev(b1);
    let rb1 = B::rev(b0);
    let x0 = a0.min(rb0);
    let y0 = a0.max(rb0);
    let x1 = a1.min(rb1);
    let y1 = a1.max(rb1);
    let u0 = x0.min(x1);
    let u1 = x0.max(x1);
    let u2 = y0.min(y1);
    let u3 = y0.max(y1);

    assert seq_bitonic_up_to(simd_seq(u0), N as nat) && seq_bitonic_up_to(simd_seq(u1), N as nat) && seq_bitonic_up_to(
        simd_seq(u2),
        N as nat,
    ) && seq_bitonic_up_to(simd_seq(u3), N as nat) && seq_perm(
        simd_seq(x0).concat(simd_seq(x1)).concat(simd_seq(y0).concat(simd_seq(y1))),
        simd_seq(a0).concat(simd_seq(a1)).concat(simd_seq(b0).concat(simd_seq(b1))),
    ) && seq_perm(simd_seq(u0).concat(simd_seq(u1)), simd_seq(x0).concat(simd_seq(x1))) && seq_perm(
        simd_seq(u2).concat(simd_seq(u3)),
        simd_seq(y0).concat(simd_seq(y1)),
    ) && forall i in 0..simd_seq(x0).concat(simd_seq(x1)).len() as int {
        forall j in 0..simd_seq(y0).concat(simd_seq(y1)).len() as int {
            !K::less(&simd_seq(y0).concat(simd_seq(y1))[j], &simd_seq(x0).concat(simd_seq(x1))[i])
        }
    } && forall i in 0..N as int { forall j in 0..N as int { !K::less(&simd_seq(u1)[j], &simd_seq(u0)[i]) } } && forall i in 0..N as int {
        forall j in 0..N as int { !K::less(&simd_seq(u3)[j], &simd_seq(u2)[i]) }
    } by {
        simd_seq_props(a0);
        simd_seq_props(a1);
        simd_seq_props(b0);
        simd_seq_props(b1);
        simd_seq_props(rb0);
        simd_seq_props(rb1);
        simd_seq_props(x0);
        simd_seq_props(x1);
        simd_seq_props(y0);
        simd_seq_props(y1);
        simd_seq_props(u0);
        simd_seq_props(u1);
        simd_seq_props(u2);
        simd_seq_props(u3);
        let sa = simd_seq(a0).concat(simd_seq(a1));
        let sb = simd_seq(b0).concat(simd_seq(b1));
        let srb = simd_seq(rb0).concat(simd_seq(rb1));
        let sx = simd_seq(x0).concat(simd_seq(x1));
        let sy = simd_seq(y0).concat(simd_seq(y1));
        seq_is_rev_concat(simd_seq(rb0), simd_seq(rb1), simd_seq(b0), simd_seq(b1));
        seq_rev_perm(srb, sb);
        seq_perm_refl(sa);
        seq_perm_concat(sa, srb, sa, sb);
        simd_minmax_cx(a0, rb0, x0, y0);
        simd_minmax_cx(a1, rb1, x1, y1);
        seq_cx_pair_concat(
            simd_seq(a0),
            simd_seq(a1),
            simd_seq(rb0),
            simd_seq(rb1),
            simd_seq(x0),
            simd_seq(x1),
            simd_seq(y0),
            simd_seq(y1),
        );
        bitonic_up_to_from_sorted_rev(sa, sb, srb);
        bitonic_half_clean_up_to(sa, srb, sx, sy);
        perm_trans_cf(sx.concat(sy), sa.concat(srb), sa.concat(sb));
        simd_minmax_cx(x0, x1, u0, u1);
        simd_minmax_cx(y0, y1, u2, u3);
        bitonic_half_clean_up_to(simd_seq(x0), simd_seq(x1), simd_seq(u0), simd_seq(u1));
        bitonic_half_clean_up_to(simd_seq(y0), simd_seq(y1), simd_seq(u2), simd_seq(u3));
    };
    let r0 = B::clean(u0);
    let r1 = B::clean(u1);
    let r2 = B::clean(u2);
    let r3 = B::clean(u3);

    assert seq_perm(
        simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3))),
        simd_seq(a0).concat(simd_seq(a1)).concat(simd_seq(b0).concat(simd_seq(b1))),
    ) && seq_sorted(simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3)))) by {
        let sx = simd_seq(x0).concat(simd_seq(x1));
        let sy = simd_seq(y0).concat(simd_seq(y1));
        let sr01 = simd_seq(r0).concat(simd_seq(r1));
        let sr23 = simd_seq(r2).concat(simd_seq(r3));
        bitonic_combine_cleaned(simd_seq(x0), simd_seq(x1), simd_seq(u0), simd_seq(u1), simd_seq(r0), simd_seq(r1));
        bitonic_combine_cleaned(simd_seq(y0), simd_seq(y1), simd_seq(u2), simd_seq(u3), simd_seq(r2), simd_seq(r3));
        seq_perm_concat(sr01, sr23, sx, sy);
        perm_trans_cf(
            sr01.concat(sr23),
            sx.concat(sy),
            simd_seq(a0).concat(simd_seq(a1)).concat(simd_seq(b0).concat(simd_seq(b1))),
        );
        seq_le_across_perms(sx, sy, sr01, sr23);
        seq_sorted_concat_le(sr01, sr23);
    };
    return (r0, r1, r2, r3);
}

@always_inline
const fn simd_sort16_v4_cols<K: SimdMax>(v0: Simd<K, 4>, v1: Simd<K, 4>, v2: Simd<K, 4>, v3: Simd<K, 4>) (
    Simd<K, 4>,
    Simd<K, 4>,
    Simd<K, 4>,
    Simd<K, 4>
)
    ensures |r| seq_sorted(simd_seq(r.0)) && seq_sorted(simd_seq(r.1)) && seq_sorted(simd_seq(r.2)) && seq_sorted(
        simd_seq(r.3),
    )
    ensures |r| seq_perm(
        simd_seq(r.0).concat(simd_seq(r.1)).concat(simd_seq(r.2).concat(simd_seq(r.3))),
        simd_seq(v0).concat(simd_seq(v1)).concat(simd_seq(v2).concat(simd_seq(v3))),
    )
    panics if false
{
    let a0 = v0.min(v1);
    let a1 = v0.max(v1);
    let a2 = v2.min(v3);
    let a3 = v2.max(v3);
    let b0 = a0.min(a2);
    let b2 = a0.max(a2);
    let b1 = a1.min(a3);
    let b3 = a1.max(a3);
    let c1 = b1.min(b2);
    let c2 = b1.max(b2);
    let t0 = shuffle(b0, c1, [0, 4, 1, 5]);
    let t1 = shuffle(b0, c1, [2, 6, 3, 7]);
    let t2 = shuffle(c2, b3, [0, 4, 1, 5]);
    let t3 = shuffle(c2, b3, [2, 6, 3, 7]);
    let s0 = shuffle(t0, t2, [0, 1, 4, 5]);
    let s1 = shuffle(t0, t2, [2, 3, 6, 7]);
    let s2 = shuffle(t1, t3, [0, 1, 4, 5]);
    let s3 = shuffle(t1, t3, [2, 3, 6, 7]);

    assert seq_sorted(simd_seq(s0)) && seq_perm(
        simd_seq(s0),
        Seq::<K>::empty().push(v0[0]).push(v1[0]).push(v2[0]).push(v3[0]),
    ) by {
        simd_seq_props(s0);
        let c0 = Seq::<K>::empty().push(v0[0]).push(v1[0]).push(v2[0]).push(v3[0]);
        let r0 = Seq::<K>::empty().push(b0[0]).push(c1[0]).push(c2[0]).push(b3[0]);
        assert simd_seq(s0) == r0 by {};
        sort4_net_lane(v0[0], v1[0], v2[0], v3[0], a0[0], a1[0], a2[0], a3[0], b0[0], b1[0], b2[0], b3[0], c1[0], c2[0]);
        seq_eq_sorted_perm(simd_seq(s0), r0, c0, c0);
    };

    assert seq_sorted(simd_seq(s1)) && seq_perm(
        simd_seq(s1),
        Seq::<K>::empty().push(v0[1]).push(v1[1]).push(v2[1]).push(v3[1]),
    ) by {
        simd_seq_props(s1);
        let c1_in = Seq::<K>::empty().push(v0[1]).push(v1[1]).push(v2[1]).push(v3[1]);
        let r1 = Seq::<K>::empty().push(b0[1]).push(c1[1]).push(c2[1]).push(b3[1]);
        assert simd_seq(s1) == r1 by {};
        sort4_net_lane(v0[1], v1[1], v2[1], v3[1], a0[1], a1[1], a2[1], a3[1], b0[1], b1[1], b2[1], b3[1], c1[1], c2[1]);
        seq_eq_sorted_perm(simd_seq(s1), r1, c1_in, c1_in);
    };

    assert seq_sorted(simd_seq(s2)) && seq_perm(
        simd_seq(s2),
        Seq::<K>::empty().push(v0[2]).push(v1[2]).push(v2[2]).push(v3[2]),
    ) by {
        simd_seq_props(s2);
        let c2_in = Seq::<K>::empty().push(v0[2]).push(v1[2]).push(v2[2]).push(v3[2]);
        let r2 = Seq::<K>::empty().push(b0[2]).push(c1[2]).push(c2[2]).push(b3[2]);
        assert simd_seq(s2) == r2 by {};
        sort4_net_lane(v0[2], v1[2], v2[2], v3[2], a0[2], a1[2], a2[2], a3[2], b0[2], b1[2], b2[2], b3[2], c1[2], c2[2]);
        seq_eq_sorted_perm(simd_seq(s2), r2, c2_in, c2_in);
    };

    assert seq_sorted(simd_seq(s3)) && seq_perm(
        simd_seq(s3),
        Seq::<K>::empty().push(v0[3]).push(v1[3]).push(v2[3]).push(v3[3]),
    ) by {
        simd_seq_props(s3);
        let c3_in = Seq::<K>::empty().push(v0[3]).push(v1[3]).push(v2[3]).push(v3[3]);
        let r3 = Seq::<K>::empty().push(b0[3]).push(c1[3]).push(c2[3]).push(b3[3]);
        assert simd_seq(s3) == r3 by {};
        sort4_net_lane(v0[3], v1[3], v2[3], v3[3], a0[3], a1[3], a2[3], a3[3], b0[3], b1[3], b2[3], b3[3], c1[3], c2[3]);
        seq_eq_sorted_perm(simd_seq(s3), r3, c3_in, c3_in);
    };

    assert seq_perm(
        simd_seq(s0).concat(simd_seq(s1)).concat(simd_seq(s2).concat(simd_seq(s3))),
        simd_seq(v0).concat(simd_seq(v1)).concat(simd_seq(v2).concat(simd_seq(v3))),
    ) by {
        transpose4_perm(v0, v1, v2, v3, s0, s1, s2, s3);
    };
    return (s0, s1, s2, s3);
}

@always_inline
const fn simd_sort16_v4<K: SimdMax>(v0: Simd<K, 4>, v1: Simd<K, 4>, v2: Simd<K, 4>, v3: Simd<K, 4>) (
    Simd<K, 4>,
    Simd<K, 4>,
    Simd<K, 4>,
    Simd<K, 4>
)
    ensures |r| seq_perm(
        simd_seq(r.0).concat(simd_seq(r.1)).concat(simd_seq(r.2).concat(simd_seq(r.3))),
        simd_seq(v0).concat(simd_seq(v1)).concat(simd_seq(v2).concat(simd_seq(v3))),
    )
    ensures |r| seq_sorted(simd_seq(r.0).concat(simd_seq(r.1)).concat(simd_seq(r.2).concat(simd_seq(r.3))))
    panics if false
{
    let (s0, s1, s2, s3) = simd_sort16_v4_cols(v0, v1, v2, v3);
    let (m0, m1) = simd_merge2::<K, 4, SimdBitonic4>(s0, s1);
    let (m2, m3) = simd_merge2::<K, 4, SimdBitonic4>(s2, s3);
    let (r0, r1, r2, r3) = simd_merge4::<K, 4, SimdBitonic4>(m0, m1, m2, m3);

    assert seq_perm(
        simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3))),
        simd_seq(v0).concat(simd_seq(v1)).concat(simd_seq(v2).concat(simd_seq(v3))),
    ) by {
        let sm01 = simd_seq(m0).concat(simd_seq(m1));
        let sm23 = simd_seq(m2).concat(simd_seq(m3));
        let ss01 = simd_seq(s0).concat(simd_seq(s1));
        let ss23 = simd_seq(s2).concat(simd_seq(s3));
        seq_perm_concat(sm01, sm23, ss01, ss23);
        perm_trans_cf(
            simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3))),
            sm01.concat(sm23),
            ss01.concat(ss23),
        );
        perm_trans_cf(
            simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3))),
            ss01.concat(ss23),
            simd_seq(v0).concat(simd_seq(v1)).concat(simd_seq(v2).concat(simd_seq(v3))),
        );
    };
    return (r0, r1, r2, r3);
}

// Verified 4-vector bitonic cleaner: sorts a bitonic 4-vector sequence `(x0..x3)` into ascending order
// via stride-2 and stride-1 vector compare-exchanges followed by intra-vector `B::clean1`.
@always_inline
const fn simd_clean4<K: SimdMax, const N: usize, B: SimdBitonic<K, N>>(
    x0: Simd<K, N>,
    x1: Simd<K, N>,
    x2: Simd<K, N>,
    x3: Simd<K, N>,
) (Simd<K, N>, Simd<K, N>, Simd<K, N>, Simd<K, N>)
    requires seq_bitonic_up_to(
        simd_seq(x0).concat(simd_seq(x1)).concat(simd_seq(x2).concat(simd_seq(x3))),
        simd_seq(x0).concat(simd_seq(x1)).concat(simd_seq(x2).concat(simd_seq(x3))).len(),
    )
    ensures |r| seq_perm(
        simd_seq(r.0).concat(simd_seq(r.1)).concat(simd_seq(r.2).concat(simd_seq(r.3))),
        simd_seq(x0).concat(simd_seq(x1)).concat(simd_seq(x2).concat(simd_seq(x3))),
    )
    ensures |r| seq_sorted(simd_seq(r.0).concat(simd_seq(r.1)).concat(simd_seq(r.2).concat(simd_seq(r.3))))
    panics if false
{
    let p0 = x0.min(x2);
    let p2 = x0.max(x2);
    let p1 = x1.min(x3);
    let p3 = x1.max(x3);
    let u0 = p0.min(p1);
    let u1 = p0.max(p1);
    let u2 = p2.min(p3);
    let u3 = p2.max(p3);

    assert seq_bitonic_up_to(simd_seq(u0), N as nat) && seq_bitonic_up_to(simd_seq(u1), N as nat) && seq_bitonic_up_to(
        simd_seq(u2),
        N as nat,
    ) && seq_bitonic_up_to(simd_seq(u3), N as nat) && seq_perm(
        simd_seq(p0).concat(simd_seq(p1)).concat(simd_seq(p2).concat(simd_seq(p3))),
        simd_seq(x0).concat(simd_seq(x1)).concat(simd_seq(x2).concat(simd_seq(x3))),
    ) && seq_perm(simd_seq(u0).concat(simd_seq(u1)), simd_seq(p0).concat(simd_seq(p1))) && seq_perm(
        simd_seq(u2).concat(simd_seq(u3)),
        simd_seq(p2).concat(simd_seq(p3)),
    ) && forall i in 0..simd_seq(p0).concat(simd_seq(p1)).len() as int {
        forall j in 0..simd_seq(p2).concat(simd_seq(p3)).len() as int {
            !K::less(&simd_seq(p2).concat(simd_seq(p3))[j], &simd_seq(p0).concat(simd_seq(p1))[i])
        }
    } && forall i in 0..N as int { forall j in 0..N as int { !K::less(&simd_seq(u1)[j], &simd_seq(u0)[i]) } } && forall i in 0..N as int {
        forall j in 0..N as int { !K::less(&simd_seq(u3)[j], &simd_seq(u2)[i]) }
    } by {
        simd_seq_props(x0);
        simd_seq_props(x1);
        simd_seq_props(x2);
        simd_seq_props(x3);
        simd_seq_props(p0);
        simd_seq_props(p1);
        simd_seq_props(p2);
        simd_seq_props(p3);
        simd_seq_props(u0);
        simd_seq_props(u1);
        simd_seq_props(u2);
        simd_seq_props(u3);
        let sx01 = simd_seq(x0).concat(simd_seq(x1));
        let sx23 = simd_seq(x2).concat(simd_seq(x3));
        let sp01 = simd_seq(p0).concat(simd_seq(p1));
        let sp23 = simd_seq(p2).concat(simd_seq(p3));
        simd_minmax_cx(x0, x2, p0, p2);
        simd_minmax_cx(x1, x3, p1, p3);
        seq_cx_pair_concat(
            simd_seq(x0),
            simd_seq(x1),
            simd_seq(x2),
            simd_seq(x3),
            simd_seq(p0),
            simd_seq(p1),
            simd_seq(p2),
            simd_seq(p3),
        );
        bitonic_half_clean_up_to(sx01, sx23, sp01, sp23);
        simd_minmax_cx(p0, p1, u0, u1);
        simd_minmax_cx(p2, p3, u2, u3);
        bitonic_half_clean_up_to(simd_seq(p0), simd_seq(p1), simd_seq(u0), simd_seq(u1));
        bitonic_half_clean_up_to(simd_seq(p2), simd_seq(p3), simd_seq(u2), simd_seq(u3));
    };
    let r0 = B::clean(u0);
    let r1 = B::clean(u1);
    let r2 = B::clean(u2);
    let r3 = B::clean(u3);

    assert seq_perm(
        simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3))),
        simd_seq(x0).concat(simd_seq(x1)).concat(simd_seq(x2).concat(simd_seq(x3))),
    ) && seq_sorted(simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3)))) by {
        let sp01 = simd_seq(p0).concat(simd_seq(p1));
        let sp23 = simd_seq(p2).concat(simd_seq(p3));
        let sr01 = simd_seq(r0).concat(simd_seq(r1));
        let sr23 = simd_seq(r2).concat(simd_seq(r3));
        bitonic_combine_cleaned(simd_seq(p0), simd_seq(p1), simd_seq(u0), simd_seq(u1), simd_seq(r0), simd_seq(r1));
        bitonic_combine_cleaned(simd_seq(p2), simd_seq(p3), simd_seq(u2), simd_seq(u3), simd_seq(r2), simd_seq(r3));
        bitonic_combine_cleaned(
            simd_seq(x0).concat(simd_seq(x1)),
            simd_seq(x2).concat(simd_seq(x3)),
            sp01,
            sp23,
            sr01,
            sr23,
        );
    };
    return (r0, r1, r2, r3);
}

// Verified generic `N`-lane SIMD bitonic merge combining two sorted 4-vector halves (`a0..a3`, `b0..b3`)
// into 8 sorted vectors via reversal of `b`, stride-4 compare-exchange, and two `simd_clean4` passes.
@always_inline
const fn simd_merge8<K: SimdMax, const N: usize, B: SimdBitonic<K, N>>(
    a0: Simd<K, N>,
    a1: Simd<K, N>,
    a2: Simd<K, N>,
    a3: Simd<K, N>,
    b0: Simd<K, N>,
    b1: Simd<K, N>,
    b2: Simd<K, N>,
    b3: Simd<K, N>,
) (Simd<K, N>, Simd<K, N>, Simd<K, N>, Simd<K, N>, Simd<K, N>, Simd<K, N>, Simd<K, N>, Simd<K, N>)
    requires seq_sorted(simd_seq(a0).concat(simd_seq(a1)).concat(simd_seq(a2).concat(simd_seq(a3))))
    requires seq_sorted(simd_seq(b0).concat(simd_seq(b1)).concat(simd_seq(b2).concat(simd_seq(b3))))
    ensures |r| seq_perm(
        simd_seq(r.0).concat(simd_seq(r.1)).concat(simd_seq(r.2).concat(simd_seq(r.3))).concat(
            simd_seq(r.4).concat(simd_seq(r.5)).concat(simd_seq(r.6).concat(simd_seq(r.7))),
        ),
        simd_seq(a0).concat(simd_seq(a1)).concat(simd_seq(a2).concat(simd_seq(a3))).concat(
            simd_seq(b0).concat(simd_seq(b1)).concat(simd_seq(b2).concat(simd_seq(b3))),
        ),
    )
    ensures |r| seq_sorted(
        simd_seq(r.0).concat(simd_seq(r.1)).concat(simd_seq(r.2).concat(simd_seq(r.3))).concat(
            simd_seq(r.4).concat(simd_seq(r.5)).concat(simd_seq(r.6).concat(simd_seq(r.7))),
        ),
    )
    panics if false
{
    let rb0 = B::rev(b3);
    let rb1 = B::rev(b2);
    let rb2 = B::rev(b1);
    let rb3 = B::rev(b0);
    let x0 = a0.min(rb0);
    let y0 = a0.max(rb0);
    let x1 = a1.min(rb1);
    let y1 = a1.max(rb1);
    let x2 = a2.min(rb2);
    let y2 = a2.max(rb2);
    let x3 = a3.min(rb3);
    let y3 = a3.max(rb3);

    assert seq_bitonic_up_to(
        simd_seq(x0).concat(simd_seq(x1)).concat(simd_seq(x2).concat(simd_seq(x3))),
        simd_seq(x0).concat(simd_seq(x1)).concat(simd_seq(x2).concat(simd_seq(x3))).len(),
    ) && seq_bitonic_up_to(
        simd_seq(y0).concat(simd_seq(y1)).concat(simd_seq(y2).concat(simd_seq(y3))),
        simd_seq(y0).concat(simd_seq(y1)).concat(simd_seq(y2).concat(simd_seq(y3))).len(),
    ) && seq_perm(
        simd_seq(x0).concat(simd_seq(x1)).concat(simd_seq(x2).concat(simd_seq(x3))).concat(
            simd_seq(y0).concat(simd_seq(y1)).concat(simd_seq(y2).concat(simd_seq(y3))),
        ),
        simd_seq(a0).concat(simd_seq(a1)).concat(simd_seq(a2).concat(simd_seq(a3))).concat(
            simd_seq(b0).concat(simd_seq(b1)).concat(simd_seq(b2).concat(simd_seq(b3))),
        ),
    ) && forall i in 0..simd_seq(x0).concat(simd_seq(x1)).concat(simd_seq(x2).concat(simd_seq(x3))).len() as int {
        forall j in 0..simd_seq(y0).concat(simd_seq(y1)).concat(simd_seq(y2).concat(simd_seq(y3))).len() as int {
            !K::less(
                &simd_seq(y0).concat(simd_seq(y1)).concat(simd_seq(y2).concat(simd_seq(y3)))[j],
                &simd_seq(x0).concat(simd_seq(x1)).concat(simd_seq(x2).concat(simd_seq(x3)))[i],
            )
        }
    } by {
        simd_seq_props(a0);
        simd_seq_props(a1);
        simd_seq_props(a2);
        simd_seq_props(a3);
        simd_seq_props(b0);
        simd_seq_props(b1);
        simd_seq_props(b2);
        simd_seq_props(b3);
        simd_seq_props(rb0);
        simd_seq_props(rb1);
        simd_seq_props(rb2);
        simd_seq_props(rb3);
        simd_seq_props(x0);
        simd_seq_props(x1);
        simd_seq_props(x2);
        simd_seq_props(x3);
        simd_seq_props(y0);
        simd_seq_props(y1);
        simd_seq_props(y2);
        simd_seq_props(y3);
        let sa01 = simd_seq(a0).concat(simd_seq(a1));
        let sa23 = simd_seq(a2).concat(simd_seq(a3));
        let sb01 = simd_seq(b0).concat(simd_seq(b1));
        let sb23 = simd_seq(b2).concat(simd_seq(b3));
        let srb01 = simd_seq(rb0).concat(simd_seq(rb1));
        let srb23 = simd_seq(rb2).concat(simd_seq(rb3));
        let sa = sa01.concat(sa23);
        let sb = sb01.concat(sb23);
        let srb = srb01.concat(srb23);
        seq_is_rev_concat(simd_seq(rb0), simd_seq(rb1), simd_seq(b2), simd_seq(b3));
        seq_is_rev_concat(simd_seq(rb2), simd_seq(rb3), simd_seq(b0), simd_seq(b1));
        seq_is_rev_concat(srb01, srb23, sb01, sb23);
        seq_rev_perm(srb, sb);
        seq_perm_refl(sa);
        seq_perm_concat(sa, srb, sa, sb);
        let sx01 = simd_seq(x0).concat(simd_seq(x1));
        let sx23 = simd_seq(x2).concat(simd_seq(x3));
        let sy01 = simd_seq(y0).concat(simd_seq(y1));
        let sy23 = simd_seq(y2).concat(simd_seq(y3));
        let sx = sx01.concat(sx23);
        let sy = sy01.concat(sy23);
        simd_minmax_cx(a0, rb0, x0, y0);
        simd_minmax_cx(a1, rb1, x1, y1);
        simd_minmax_cx(a2, rb2, x2, y2);
        simd_minmax_cx(a3, rb3, x3, y3);
        seq_cx_pair_concat(
            simd_seq(a0),
            simd_seq(a1),
            simd_seq(rb0),
            simd_seq(rb1),
            simd_seq(x0),
            simd_seq(x1),
            simd_seq(y0),
            simd_seq(y1),
        );
        seq_cx_pair_concat(
            simd_seq(a2),
            simd_seq(a3),
            simd_seq(rb2),
            simd_seq(rb3),
            simd_seq(x2),
            simd_seq(x3),
            simd_seq(y2),
            simd_seq(y3),
        );
        seq_cx_pair_concat(sa01, sa23, srb01, srb23, sx01, sx23, sy01, sy23);
        bitonic_up_to_from_sorted_rev(sa, sb, srb);
        bitonic_half_clean_up_to(sa, srb, sx, sy);
        perm_trans_cf(sx.concat(sy), sa.concat(srb), sa.concat(sb));
    };
    let (r0, r1, r2, r3) = simd_clean4::<K, N, B>(x0, x1, x2, x3);
    let (r4, r5, r6, r7) = simd_clean4::<K, N, B>(y0, y1, y2, y3);

    assert seq_perm(
        simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3))).concat(
            simd_seq(r4).concat(simd_seq(r5)).concat(simd_seq(r6).concat(simd_seq(r7))),
        ),
        simd_seq(a0).concat(simd_seq(a1)).concat(simd_seq(a2).concat(simd_seq(a3))).concat(
            simd_seq(b0).concat(simd_seq(b1)).concat(simd_seq(b2).concat(simd_seq(b3))),
        ),
    ) && seq_sorted(
        simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3))).concat(
            simd_seq(r4).concat(simd_seq(r5)).concat(simd_seq(r6).concat(simd_seq(r7))),
        ),
    ) by {
        let sx = simd_seq(x0).concat(simd_seq(x1)).concat(simd_seq(x2).concat(simd_seq(x3)));
        let sy = simd_seq(y0).concat(simd_seq(y1)).concat(simd_seq(y2).concat(simd_seq(y3)));
        let sr03 = simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3)));
        let sr47 = simd_seq(r4).concat(simd_seq(r5)).concat(simd_seq(r6).concat(simd_seq(r7)));
        seq_perm_concat(sr03, sr47, sx, sy);
        perm_trans_cf(
            sr03.concat(sr47),
            sx.concat(sy),
            simd_seq(a0).concat(simd_seq(a1)).concat(simd_seq(a2).concat(simd_seq(a3))).concat(
                simd_seq(b0).concat(simd_seq(b1)).concat(simd_seq(b2).concat(simd_seq(b3))),
            ),
        );
        seq_le_across_perms(sx, sy, sr03, sr47);
        seq_sorted_concat_le(sr03, sr47);
    };
    return (r0, r1, r2, r3, r4, r5, r6, r7);
}

lemma simd_v4_key_match<T, K: SimdMax, O: SimdOrder<T, K, 4>>(v: Simd<K, 4>, s: Seq<T>, base: int, lim: int)
    requires 0 <= base && base + lim <= s.len()
    requires 0 < lim ==> v[0] == O::to_key_spec(s[base])
    requires 1 < lim ==> v[1] == O::to_key_spec(s[base + 1])
    requires 2 < lim ==> v[2] == O::to_key_spec(s[base + 2])
    requires 3 < lim ==> v[3] == O::to_key_spec(s[base + 3])
    ensures simd_seq(v).len() == 4
    ensures forall q in 0..simd_seq(v).len() { q < lim ==> simd_seq(v)[q] == O::to_key_spec(s[base + q]) }
{
    simd_seq_props(v);
    let sv = simd_seq(v);
    assert sv[0] == v[0] && sv[1] == v[1] && sv[2] == v[2] && sv[3] == v[3] by {};
    let mut k: int = 0;
    while k < 4
        invariant 0 <= k && k <= 4
        invariant forall q in 0..k { q < lim ==> sv[q] == O::to_key_spec(s[base + q]) }
        decreases 4 - k
    {
        if k == 0 {
            assert 0 < lim ==> sv[0] == O::to_key_spec(s[base]) by {};
        } else if k == 1 {
            assert 1 < lim ==> sv[1] == O::to_key_spec(s[base + 1]) by {};
        } else if k == 2 {
            assert 2 < lim ==> sv[2] == O::to_key_spec(s[base + 2]) by {};
        } else {
            assert 3 < lim ==> sv[3] == O::to_key_spec(s[base + 3]) by {};
        }
        k += 1;
    }
}

lemma simd_v4_pad_match<K: SimdElement>(v: Simd<K, 4>, lim: int, max_k: K)
    requires lim <= 0 ==> v[0] == max_k
    requires lim <= 1 ==> v[1] == max_k
    requires lim <= 2 ==> v[2] == max_k
    requires lim <= 3 ==> v[3] == max_k
    ensures simd_seq(v).len() == 4
    ensures forall q in 0..simd_seq(v).len() { lim <= q ==> simd_seq(v)[q] == max_k }
{
    simd_seq_props(v);
    let sv = simd_seq(v);
    assert sv[0] == v[0] && sv[1] == v[1] && sv[2] == v[2] && sv[3] == v[3] by {};
    let mut k: int = 0;
    while k < 4
        invariant 0 <= k && k <= 4
        invariant forall q in 0..k { lim <= q ==> sv[q] == max_k }
        decreases 4 - k
    {
        if k == 0 {
            assert lim <= 0 ==> sv[0] == max_k by {};
        } else if k == 1 {
            assert lim <= 1 ==> sv[1] == max_k by {};
        } else if k == 2 {
            assert lim <= 2 ==> sv[2] == max_k by {};
        } else {
            assert lim <= 3 ==> sv[3] == max_k by {};
        }
        k += 1;
    }
}

@always_inline
const fn simd_store_v4_at<T: SimdElement + Copy>(v: []mut T, off: usize, t: Simd<T, 4>)
    requires off <= v.len() && 4 <= v.len() - off
    ensures v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), off as int, off as int + 4)
    ensures v.view()[off as int] == t[0] && v.view()[off as int + 1] == t[1] && v.view()[off as int + 2] == t[2] && v.view()[off as int + 3] == t[3]
    panics if false
{
    ghost let s0 = v.view();
    unsafe store_unaligned(v.ptr + off, t);
    seq_eq_outside_from_take_skip(v.view(), s0, off as int, off as int + 4);
}

@always_inline
const fn simd_store_tail<T: Copy, const M: usize>(v: []mut T, base: usize, hi: usize, out: [T; M])
    requires base <= hi && hi <= v.len() && hi - base <= M
    ensures v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), base as int, hi as int)
    ensures forall q in 0..hi as int - base as int { v.view()[base as int + q] == out[q as usize] }
    panics if false
{
    ghost let s0 = v.view();
    seq_eq_outside_refl(s0, base as int, hi as int);
    let count = hi.wrapping_sub(base);
    let mut j: usize = 0;
    while j < count
        invariant 0 <= j && j <= count && v.view().len() == s0.len()
        invariant seq_eq_outside(v.view(), s0, base as int, hi as int)
        invariant forall q in 0..j as int { v.view()[base as int + q] == out[q as usize] }
        decreases count - j
    {
        ghost let sb = v.view();
        unsafe v.ptr[base + j] = out[j];
        seq_eq_outside_update(sb, s0, base as int, hi as int, (base + j) as int, out[j]);
        j += 1;
    }
}

@always_inline
const fn simd_load_key_tail4<T: SimdElement + Ord + Copy, K: SimdMax, O: SimdOrder<T, K, 4>>(
    v: []mut T,
    base: usize,
    hi: usize,
    ord: O,
    max_k: K,
) [K; 4]
    requires base <= hi && hi <= v.len() && hi - base <= 4
    ensures |buf| forall q in 0..hi as int - base as int {
        buf[q as usize] == O::to_key_spec(v.view()[base as int + q])
    }
    ensures |buf| forall q in hi as int - base as int..4 { buf[q as usize] == max_k }
    panics if false
{
    let count = hi.wrapping_sub(base);
    let mut buf: [K; 4] = [max_k; 4];
    let mut i: usize = 0;
    while i < count
        invariant 0 <= i && i <= count
        invariant forall q in 0..i as int { buf[q as usize] == O::to_key_spec(v.view()[base as int + q]) }
        invariant forall q in i as int..4 { buf[q as usize] == max_k }
        decreases count - i
    {
        buf[i] = ord.to_key(unsafe v.ptr[base + i]);
        i += 1;
    }
    return buf;
}

lemma seq_eq_outside_preserve_key_match<T: SimdElement + Ord + Copy, K: SimdMax, const W: usize, O: SimdOrder<T, K, W>>(
    sv: Seq<K>,
    s1: Seq<T>,
    s2: Seq<T>,
    mod_lo: int,
    mod_hi: int,
    base: int,
    lim: int,
)
    requires seq_eq_outside(s2, s1, mod_lo, mod_hi)
    requires 0 <= base && base + sv.len() <= mod_lo && base + lim <= s1.len()
    requires forall q in 0..sv.len() { q < lim ==> sv[q] == O::to_key_spec(s1[base + q]) }
    ensures forall q in 0..sv.len() { q < lim ==> sv[q] == O::to_key_spec(s2[base + q]) }
{
    let n = sv.len();
    let mut k: int = 0;
    while k < n
        invariant 0 <= k && k <= n
        invariant forall q in 0..k { q < lim ==> sv[q] == O::to_key_spec(s2[base + q]) }
        decreases n - k
    {
        if k < lim {
            let _ = sv[k];
            seq_eq_outside_at(s2, s1, mod_lo, mod_hi, base + k);
        }
        k += 1;
    }
}

@always_inline
const fn simd_store_v4_16_full<T: SimdElement + Ord + Copy, K: SimdMax, O: SimdOrder<T, K, 4>>(
    v: []mut T,
    lo: usize,
    ord: O,
    r0: Simd<K, 4>,
    r1: Simd<K, 4>,
    r2: Simd<K, 4>,
    r3: Simd<K, 4>,
)
    requires lo <= v.len() && 16 <= v.len() - lo
    ensures v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), lo as int, lo as int + 16)
    ensures forall q in 0..16 as int {
        simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3)))[q] == O::to_key_spec(
            v.view()[lo as int + q],
        )
    }
    panics if false
{
    ghost let s0 = v.view();
    let t0 = ord.v_from_key(r0);
    let t1 = ord.v_from_key(r1);
    let t2 = ord.v_from_key(r2);
    let t3 = ord.v_from_key(r3);

    assert O::to_key_spec(t0[0]) == r0[0] && O::to_key_spec(t0[1]) == r0[1] && O::to_key_spec(t0[2]) == r0[2] && O::to_key_spec(
        t0[3],
    ) == r0[3] && O::to_key_spec(t1[0]) == r1[0] && O::to_key_spec(t1[1]) == r1[1] && O::to_key_spec(t1[2]) == r1[2] && O::to_key_spec(
        t1[3],
    ) == r1[3] && O::to_key_spec(t2[0]) == r2[0] && O::to_key_spec(t2[1]) == r2[1] && O::to_key_spec(t2[2]) == r2[2] && O::to_key_spec(
        t2[3],
    ) == r2[3] && O::to_key_spec(t3[0]) == r3[0] && O::to_key_spec(t3[1]) == r3[1] && O::to_key_spec(t3[2]) == r3[2] && O::to_key_spec(
        t3[3],
    ) == r3[3] by {};
    simd_store_v4_at(v, lo, t0);
    ghost let s1 = v.view();
    seq_eq_outside_widen(s1, s0, lo as int, lo as int + 4, lo as int, lo as int + 16);
    simd_store_v4_at(v, lo + 4, t1);
    ghost let s2 = v.view();
    seq_eq_outside_widen(s2, s1, lo as int + 4, lo as int + 8, lo as int, lo as int + 16);
    seq_eq_outside_trans(s2, s1, s0, lo as int, lo as int + 16);
    simd_store_v4_at(v, lo + 8, t2);
    ghost let s3 = v.view();
    seq_eq_outside_widen(s3, s2, lo as int + 8, lo as int + 12, lo as int, lo as int + 16);
    seq_eq_outside_trans(s3, s2, s0, lo as int, lo as int + 16);
    simd_store_v4_at(v, lo + 12, t3);
    ghost let s4 = v.view();
    seq_eq_outside_widen(s4, s3, lo as int + 12, lo as int + 16, lo as int, lo as int + 16);
    seq_eq_outside_trans(s4, s3, s0, lo as int, lo as int + 16);
    seq_eq_outside_preserve4(s4, s3, lo as int + 12, lo as int + 16, lo as int + 8);
    seq_eq_outside_widen(s4, s3, lo as int + 12, lo as int + 16, lo as int + 8, lo as int + 16);
    seq_eq_outside_widen(s3, s2, lo as int + 8, lo as int + 12, lo as int + 8, lo as int + 16);
    seq_eq_outside_trans(s4, s3, s2, lo as int + 8, lo as int + 16);
    seq_eq_outside_preserve4(s4, s2, lo as int + 8, lo as int + 16, lo as int + 4);
    seq_eq_outside_widen(s4, s2, lo as int + 8, lo as int + 16, lo as int + 4, lo as int + 16);
    seq_eq_outside_widen(s2, s1, lo as int + 4, lo as int + 8, lo as int + 4, lo as int + 16);
    seq_eq_outside_trans(s4, s2, s1, lo as int + 4, lo as int + 16);
    seq_eq_outside_preserve4(s4, s1, lo as int + 4, lo as int + 16, lo as int);
    simd_v4_key_match::<T, K, O>(r0, s4, lo as int, 16);
    simd_v4_key_match::<T, K, O>(r1, s4, lo as int + 4, 12);
    simd_v4_key_match::<T, K, O>(r2, s4, lo as int + 8, 8);
    simd_v4_key_match::<T, K, O>(r3, s4, lo as int + 12, 4);
    seq_cat4_key_match::<T, K, 4, O>(simd_seq(r0), simd_seq(r1), simd_seq(r2), simd_seq(r3), s4, lo as int, 16);
}

@always_inline
const fn simd_store_v4_16_tail<T: SimdElement + Ord + Copy, K: SimdMax, O: SimdOrder<T, K, 4>>(
    v: []mut T,
    base: usize,
    hi: usize,
    ord: O,
    r0: Simd<K, 4>,
    r1: Simd<K, 4>,
    r2: Simd<K, 4>,
    r3: Simd<K, 4>,
)
    requires base <= hi && hi <= v.len() && hi - base <= 16
    ensures v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), base as int, hi as int)
    ensures forall q in 0..16 as int {
        q < hi as int - base as int ==> simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3)))[q] == O::to_key_spec(
            v.view()[base as int + q],
        )
    }
    panics if false
{
    let n = hi.wrapping_sub(base);
    let t0 = ord.v_from_key(r0);
    let t1 = ord.v_from_key(r1);
    let t2 = ord.v_from_key(r2);
    let t3 = ord.v_from_key(r3);

    assert O::to_key_spec(t0[0]) == r0[0] && O::to_key_spec(t0[1]) == r0[1] && O::to_key_spec(t0[2]) == r0[2] && O::to_key_spec(
        t0[3],
    ) == r0[3] && O::to_key_spec(t1[0]) == r1[0] && O::to_key_spec(t1[1]) == r1[1] && O::to_key_spec(t1[2]) == r1[2] && O::to_key_spec(
        t1[3],
    ) == r1[3] && O::to_key_spec(t2[0]) == r2[0] && O::to_key_spec(t2[1]) == r2[1] && O::to_key_spec(t2[2]) == r2[2] && O::to_key_spec(
        t2[3],
    ) == r2[3] && O::to_key_spec(t3[0]) == r3[0] && O::to_key_spec(t3[1]) == r3[1] && O::to_key_spec(t3[2]) == r3[2] && O::to_key_spec(
        t3[3],
    ) == r3[3] by {};
    let out: [T; 16] = [
        t0[0],
        t0[1],
        t0[2],
        t0[3],
        t1[0],
        t1[1],
        t1[2],
        t1[3],
        t2[0],
        t2[1],
        t2[2],
        t2[3],
        t3[0],
        t3[1],
        t3[2],
        t3[3],
    ];
    simd_store_tail::<T, 16>(v, base, hi, out);
    simd_v4_key_match::<T, K, O>(r0, v.view(), base as int, n as int);
    simd_v4_key_match::<T, K, O>(r1, v.view(), base as int + 4, n as int - 4);
    simd_v4_key_match::<T, K, O>(r2, v.view(), base as int + 8, n as int - 8);
    simd_v4_key_match::<T, K, O>(r3, v.view(), base as int + 12, n as int - 12);
    seq_cat4_key_match::<T, K, 4, O>(
        simd_seq(r0),
        simd_seq(r1),
        simd_seq(r2),
        simd_seq(r3),
        v.view(),
        base as int,
        n as int,
    );
}

@always_inline
const fn simd_store_v4_32<T: SimdElement + Ord + Copy, K: SimdMax, O: SimdOrder<T, K, 4>>(
    v: []mut T,
    lo: usize,
    hi: usize,
    ord: O,
    r0: Simd<K, 4>,
    r1: Simd<K, 4>,
    r2: Simd<K, 4>,
    r3: Simd<K, 4>,
    r4: Simd<K, 4>,
    r5: Simd<K, 4>,
    r6: Simd<K, 4>,
    r7: Simd<K, 4>,
)
    requires lo <= hi && hi <= v.len() && hi - lo > 16 && hi - lo <= 32
    ensures v.view().len() == old(v.view()).len()
    ensures v.view().take(lo as int) == old(v.view()).take(lo as int)
    ensures v.view().skip(hi as int) == old(v.view()).skip(hi as int)
    ensures forall q in 0..32 as int {
        q < hi as int - lo as int ==> simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3))).concat(
            simd_seq(r4).concat(simd_seq(r5)).concat(simd_seq(r6).concat(simd_seq(r7))),
        )[q] == O::to_key_spec(v.view()[lo as int + q])
    }
    panics if false
{
    ghost let s0 = v.view();
    let n = hi.wrapping_sub(lo);
    simd_store_v4_16_full(v, lo, ord, r0, r1, r2, r3);
    ghost let s4 = v.view();
    seq_eq_outside_widen(s4, s0, lo as int, lo as int + 16, lo as int, hi as int);
    simd_store_v4_16_tail(v, lo + 16, hi, ord, r4, r5, r6, r7);
    ghost let sf = v.view();
    seq_eq_outside_widen(sf, s4, lo as int + 16, hi as int, lo as int, hi as int);
    seq_eq_outside_trans(sf, s4, s0, lo as int, hi as int);
    seq_take_skip_from_eq_outside(sf, s0, lo as int, hi as int);
    simd_seq_props(r0);
    simd_seq_props(r1);
    simd_seq_props(r2);
    simd_seq_props(r3);
    simd_seq_props(r4);
    simd_seq_props(r5);
    simd_seq_props(r6);
    simd_seq_props(r7);
    ghost let sr_lo = simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3)));
    ghost let sr_hi = simd_seq(r4).concat(simd_seq(r5)).concat(simd_seq(r6).concat(simd_seq(r7)));
    seq_eq_outside_preserve_key_match::<T, K, 4, O>(sr_lo, s4, sf, lo as int + 16, hi as int, lo as int, 16);
    seq_cat2_key_match::<T, K, 4, O>(sr_lo, sr_hi, sf, lo as int, n as int);
}

@always_inline
const fn simd_load_v4_16_full<T: SimdElement + Ord + Copy, K: SimdMax, O: SimdOrder<T, K, 4>>(
    v: []mut T,
    lo: usize,
    ord: O,
) (Simd<K, 4>, Simd<K, 4>, Simd<K, 4>, Simd<K, 4>)
    requires lo <= v.len() && 16 <= v.len() - lo
    ensures |res| forall q in 0..16 as int {
        simd_seq(res.0).concat(simd_seq(res.1)).concat(simd_seq(res.2).concat(simd_seq(res.3)))[q] == O::to_key_spec(
            v.view()[lo as int + q],
        )
    }
    panics if false
{
    ghost let s0 = v.view();
    let a0 = ord.v_to_key(unsafe load_unaligned::<T, 4>(v.ptr + lo));
    let a1 = ord.v_to_key(unsafe load_unaligned::<T, 4>(v.ptr + lo + 4));
    let a2 = ord.v_to_key(unsafe load_unaligned::<T, 4>(v.ptr + lo + 8));
    let a3 = ord.v_to_key(unsafe load_unaligned::<T, 4>(v.ptr + lo + 12));
    simd_v4_key_match::<T, K, O>(a0, s0, lo as int, 16);
    simd_v4_key_match::<T, K, O>(a1, s0, lo as int + 4, 12);
    simd_v4_key_match::<T, K, O>(a2, s0, lo as int + 8, 8);
    simd_v4_key_match::<T, K, O>(a3, s0, lo as int + 12, 4);
    seq_cat4_key_match::<T, K, 4, O>(simd_seq(a0), simd_seq(a1), simd_seq(a2), simd_seq(a3), s0, lo as int, 16);
    return (a0, a1, a2, a3);
}

@always_inline
const fn simd_load_v4_16_tail<T: SimdElement + Ord + Copy, K: SimdMax, O: SimdOrder<T, K, 4>>(
    v: []mut T,
    base: usize,
    hi: usize,
    ord: O,
    max_k: K,
) (Simd<K, 4>, Simd<K, 4>, Simd<K, 4>, Simd<K, 4>)
    requires base <= hi && hi <= v.len() && hi - base <= 16
    ensures |res| forall q in 0..16 as int {
        q < hi as int - base as int ==> simd_seq(res.0).concat(simd_seq(res.1)).concat(
            simd_seq(res.2).concat(simd_seq(res.3)),
        )[q] == O::to_key_spec(v.view()[base as int + q])
    }
    ensures |res| forall q in 0..16 as int {
        q >= hi as int - base as int ==> simd_seq(res.0).concat(simd_seq(res.1)).concat(
            simd_seq(res.2).concat(simd_seq(res.3)),
        )[q] == max_k
    }
    panics if false
{
    ghost let s0 = v.view();
    let count = hi.wrapping_sub(base);
    let mut b_buf: [K; 16] = [max_k; 16];
    let mut i: usize = 0;
    while i < count
        invariant 0 <= i && i <= count && v.view() == s0
        invariant forall q in 0..i as int { b_buf[q as usize] == O::to_key_spec(s0[base as int + q]) }
        invariant forall q in i as int..16 { b_buf[q as usize] == max_k }
        decreases count - i
    {
        b_buf[i] = ord.to_key(unsafe v.ptr[base + i]);
        i += 1;
    }
    let b0 = Simd::<K, 4>::from_array([b_buf[0], b_buf[1], b_buf[2], b_buf[3]]);
    let b1 = Simd::<K, 4>::from_array([b_buf[4], b_buf[5], b_buf[6], b_buf[7]]);
    let b2 = Simd::<K, 4>::from_array([b_buf[8], b_buf[9], b_buf[10], b_buf[11]]);
    let b3 = Simd::<K, 4>::from_array([b_buf[12], b_buf[13], b_buf[14], b_buf[15]]);
    simd_v4_key_match::<T, K, O>(b0, s0, base as int, count as int);
    simd_v4_key_match::<T, K, O>(b1, s0, base as int + 4, count as int - 4);
    simd_v4_key_match::<T, K, O>(b2, s0, base as int + 8, count as int - 8);
    simd_v4_key_match::<T, K, O>(b3, s0, base as int + 12, count as int - 12);
    simd_v4_pad_match(b0, count as int, max_k);
    simd_v4_pad_match(b1, count as int - 4, max_k);
    simd_v4_pad_match(b2, count as int - 8, max_k);
    simd_v4_pad_match(b3, count as int - 12, max_k);
    seq_cat4_key_match::<T, K, 4, O>(
        simd_seq(b0),
        simd_seq(b1),
        simd_seq(b2),
        simd_seq(b3),
        s0,
        base as int,
        count as int,
    );
    seq_cat4_pad_match(simd_seq(b0), simd_seq(b1), simd_seq(b2), simd_seq(b3), count as int, max_k);
    return (b0, b1, b2, b3);
}

const fn simd_sort_small_v4_32<T: SimdElement + Ord + Copy, K: SimdMax, O: SimdOrder<T, K, 4>>(
    v: []mut T,
    lo: usize,
    hi: usize,
    ord: O,
    max_k: K,
)
    requires lo <= hi && hi <= v.len() && hi - lo > 16 && hi - lo <= 32
    requires max_k == O::key_max_spec()
    ensures v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures seq_perm(v.view(), old(v.view()))
    ensures seq_sorted_range::<T, OrdLess<T>>(v.view(), lo as int, hi as int)
    panics if false
{
    ghost let s0 = v.view();
    let n = hi.wrapping_sub(lo);
    let (a_in0, a_in1, a_in2, a_in3) = simd_load_v4_16_full(v, lo, ord);
    let (a0, a1, a2, a3) = simd_sort16_v4(a_in0, a_in1, a_in2, a_in3);
    let (b_in0, b_in1, b_in2, b_in3) = simd_load_v4_16_tail(v, lo + 16, hi, ord, max_k);
    let (b0, b1, b2, b3) = simd_sort16_v4(b_in0, b_in1, b_in2, b_in3);
    let (r0, r1, r2, r3, r4, r5, r6, r7) = simd_merge8::<K, 4, SimdBitonic4>(a0, a1, a2, a3, b0, b1, b2, b3);
    simd_store_v4_32(v, lo, hi, ord, r0, r1, r2, r3, r4, r5, r6, r7);

    assert seq_eq_outside(v.view(), s0, lo as int, hi as int) && seq_perm(v.view(), s0) && seq_sorted_range::<
        T,
        OrdLess<T>
    >(v.view(), lo as int, hi as int) by {
        simd_seq_props(a_in0);
        simd_seq_props(a_in1);
        simd_seq_props(a_in2);
        simd_seq_props(a_in3);
        simd_seq_props(b_in0);
        simd_seq_props(b_in1);
        simd_seq_props(b_in2);
        simd_seq_props(b_in3);
        simd_seq_props(r0);
        simd_seq_props(r1);
        simd_seq_props(r2);
        simd_seq_props(r3);
        simd_seq_props(r4);
        simd_seq_props(r5);
        simd_seq_props(r6);
        simd_seq_props(r7);
        let sa_in = simd_seq(a_in0).concat(simd_seq(a_in1)).concat(simd_seq(a_in2).concat(simd_seq(a_in3)));
        let sb_in = simd_seq(b_in0).concat(simd_seq(b_in1)).concat(simd_seq(b_in2).concat(simd_seq(b_in3)));
        let sa = simd_seq(a0).concat(simd_seq(a1)).concat(simd_seq(a2).concat(simd_seq(a3)));
        let sb = simd_seq(b0).concat(simd_seq(b1)).concat(simd_seq(b2).concat(simd_seq(b3)));
        let padded = sa_in.concat(sb_in);
        let sr_lo = simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3)));
        let sr_hi = simd_seq(r4).concat(simd_seq(r5)).concat(simd_seq(r6).concat(simd_seq(r7)));
        let sorted_k = sr_lo.concat(sr_hi);
        seq_perm_concat(sa, sb, sa_in, sb_in);
        perm_trans_cf(sorted_k, sa.concat(sb), padded);
        seq_cat2_key_match::<T, K, 4, O>(sa_in, sb_in, s0, lo as int, n as int);
        seq_cat2_pad_match(sa_in, sb_in, n as int, max_k);
        simd_sort_finish_padded(ord, s0, v.view(), lo as int, hi as int, padded, sorted_k, max_k);
    };
}

@always_inline
const fn simd_load_v4_8_var<T: SimdElement + Ord + Copy, K: SimdMax, O: SimdOrder<T, K, 4>>(
    v: []mut T,
    base: usize,
    hi: usize,
    ord: O,
    max_k: K,
) (Simd<K, 4>, Simd<K, 4>)
    requires base <= hi && hi <= v.len() && hi - base <= 8
    ensures |res| forall q in 0..8 as int {
        q < hi as int - base as int ==> simd_seq(res.0).concat(simd_seq(res.1))[q] == O::to_key_spec(
            v.view()[base as int + q],
        )
    }
    ensures |res| forall q in 0..8 as int {
        q >= hi as int - base as int ==> simd_seq(res.0).concat(simd_seq(res.1))[q] == max_k
    }
    panics if false
{
    ghost let s0 = v.view();
    let count = hi.wrapping_sub(base);
    let max_v = Simd::<K, 4>::splat(max_k);
    let mut v2 = max_v;
    let mut v3 = max_v;
    if count >= 4 {
        v2 = ord.v_to_key(unsafe load_unaligned::<T, 4>(v.ptr + base));
        if count == 8 {
            v3 = ord.v_to_key(unsafe load_unaligned::<T, 4>(v.ptr + base + 4));
        } else {
            let buf = simd_load_key_tail4::<T, K, O>(v, base + 4, hi, ord, max_k);
            v3 = Simd::<K, 4>::from_array(buf);
        }
    } else {
        let buf = simd_load_key_tail4::<T, K, O>(v, base, hi, ord, max_k);
        v2 = Simd::<K, 4>::from_array(buf);
    }
    simd_v4_key_match::<T, K, O>(v2, s0, base as int, count as int);
    simd_v4_key_match::<T, K, O>(v3, s0, base as int + 4, count as int - 4);
    simd_v4_pad_match(v2, count as int, max_k);
    simd_v4_pad_match(v3, count as int - 4, max_k);
    seq_cat2_key_match::<T, K, 4, O>(simd_seq(v2), simd_seq(v3), s0, base as int, count as int);
    seq_cat2_pad_match(simd_seq(v2), simd_seq(v3), count as int, max_k);
    return (v2, v3);
}

@always_inline
const fn simd_load_v4_16<T: SimdElement + Ord + Copy, K: SimdMax, O: SimdOrder<T, K, 4>>(
    v: []mut T,
    lo: usize,
    hi: usize,
    ord: O,
    max_k: K,
) (Simd<K, 4>, Simd<K, 4>, Simd<K, 4>, Simd<K, 4>)
    requires lo <= hi && hi <= v.len() && hi - lo > 8 && hi - lo <= 16
    ensures |res| forall q in 0..16 as int {
        q < hi as int - lo as int ==> simd_seq(res.0).concat(simd_seq(res.1)).concat(
            simd_seq(res.2).concat(simd_seq(res.3)),
        )[q] == O::to_key_spec(v.view()[lo as int + q])
    }
    ensures |res| forall q in 0..16 as int {
        q >= hi as int - lo as int ==> simd_seq(res.0).concat(simd_seq(res.1)).concat(
            simd_seq(res.2).concat(simd_seq(res.3)),
        )[q] == max_k
    }
    panics if false
{
    ghost let s0 = v.view();
    let n = hi.wrapping_sub(lo);
    let v0 = ord.v_to_key(unsafe load_unaligned::<T, 4>(v.ptr + lo));
    let v1 = ord.v_to_key(unsafe load_unaligned::<T, 4>(v.ptr + lo + 4));
    let (v2, v3) = simd_load_v4_8_var(v, lo + 8, hi, ord, max_k);
    simd_v4_key_match::<T, K, O>(v0, s0, lo as int, n as int);
    simd_v4_key_match::<T, K, O>(v1, s0, lo as int + 4, n as int - 4);
    simd_v4_pad_match(v0, n as int, max_k);
    simd_v4_pad_match(v1, n as int - 4, max_k);
    simd_seq_props(v2);
    simd_seq_props(v3);
    seq_cat2_key_match::<T, K, 4, O>(simd_seq(v0), simd_seq(v1), s0, lo as int, n as int);
    seq_cat2_pad_match(simd_seq(v0), simd_seq(v1), n as int, max_k);
    seq_cat2_key_match::<T, K, 4, O>(
        simd_seq(v0).concat(simd_seq(v1)),
        simd_seq(v2).concat(simd_seq(v3)),
        s0,
        lo as int,
        n as int,
    );
    seq_cat2_pad_match(simd_seq(v0).concat(simd_seq(v1)), simd_seq(v2).concat(simd_seq(v3)), n as int, max_k);
    return (v0, v1, v2, v3);
}

@always_inline
const fn simd_store_v4_8_var<T: SimdElement + Ord + Copy, K: SimdMax, O: SimdOrder<T, K, 4>>(
    v: []mut T,
    base: usize,
    hi: usize,
    ord: O,
    r2: Simd<K, 4>,
    r3: Simd<K, 4>,
)
    requires base <= hi && hi <= v.len() && hi - base <= 8
    ensures v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), base as int, hi as int)
    ensures forall q in 0..8 as int {
        q < hi as int - base as int ==> simd_seq(r2).concat(simd_seq(r3))[q] == O::to_key_spec(
            v.view()[base as int + q],
        )
    }
    panics if false
{
    ghost let s0 = v.view();
    let count = hi.wrapping_sub(base);
    let t2 = ord.v_from_key(r2);
    let t3 = ord.v_from_key(r3);

    assert O::to_key_spec(t2[0]) == r2[0] && O::to_key_spec(t2[1]) == r2[1] && O::to_key_spec(t2[2]) == r2[2] && O::to_key_spec(
        t2[3],
    ) == r2[3] && O::to_key_spec(t3[0]) == r3[0] && O::to_key_spec(t3[1]) == r3[1] && O::to_key_spec(t3[2]) == r3[2] && O::to_key_spec(
        t3[3],
    ) == r3[3] by {};
    if count >= 4 {
        simd_store_v4_at(v, base, t2);
        ghost let s1 = v.view();
        seq_eq_outside_widen(s1, s0, base as int, base as int + 4, base as int, hi as int);
        if count == 8 {
            simd_store_v4_at(v, base + 4, t3);
            seq_eq_outside_widen(v.view(), s1, base as int + 4, base as int + 8, base as int, hi as int);
            seq_eq_outside_trans(v.view(), s1, s0, base as int, hi as int);
            seq_eq_outside_preserve4(v.view(), s1, base as int + 4, base as int + 8, base as int);
        } else {
            simd_store_tail::<T, 4>(v, base + 4, hi, t3.to_array());
            seq_eq_outside_widen(v.view(), s1, base as int + 4, hi as int, base as int, hi as int);
            seq_eq_outside_trans(v.view(), s1, s0, base as int, hi as int);
            seq_eq_outside_preserve4(v.view(), s1, base as int + 4, hi as int, base as int);
        }
    } else {
        simd_store_tail::<T, 4>(v, base, hi, t2.to_array());
    }
    simd_v4_key_match::<T, K, O>(r2, v.view(), base as int, count as int);
    simd_v4_key_match::<T, K, O>(r3, v.view(), base as int + 4, count as int - 4);
    seq_cat2_key_match::<T, K, 4, O>(simd_seq(r2), simd_seq(r3), v.view(), base as int, count as int);
}

@always_inline
const fn simd_store_v4_16<T: SimdElement + Ord + Copy, K: SimdMax, O: SimdOrder<T, K, 4>>(
    v: []mut T,
    lo: usize,
    hi: usize,
    ord: O,
    r0: Simd<K, 4>,
    r1: Simd<K, 4>,
    r2: Simd<K, 4>,
    r3: Simd<K, 4>,
)
    requires lo <= hi && hi <= v.len() && hi - lo > 8 && hi - lo <= 16
    ensures v.view().len() == old(v.view()).len()
    ensures v.view().take(lo as int) == old(v.view()).take(lo as int)
    ensures v.view().skip(hi as int) == old(v.view()).skip(hi as int)
    ensures forall q in 0..16 as int {
        q < hi as int - lo as int ==> simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3)))[q] == O::to_key_spec(
            v.view()[lo as int + q],
        )
    }
    panics if false
{
    ghost let s0 = v.view();
    let n = hi.wrapping_sub(lo);
    let t0 = ord.v_from_key(r0);
    let t1 = ord.v_from_key(r1);

    assert O::to_key_spec(t0[0]) == r0[0] && O::to_key_spec(t0[1]) == r0[1] && O::to_key_spec(t0[2]) == r0[2] && O::to_key_spec(
        t0[3],
    ) == r0[3] && O::to_key_spec(t1[0]) == r1[0] && O::to_key_spec(t1[1]) == r1[1] && O::to_key_spec(t1[2]) == r1[2] && O::to_key_spec(
        t1[3],
    ) == r1[3] by {};
    simd_store_v4_at(v, lo, t0);
    ghost let s1 = v.view();
    seq_eq_outside_widen(s1, s0, lo as int, lo as int + 4, lo as int, hi as int);
    simd_store_v4_at(v, lo + 4, t1);
    ghost let s2 = v.view();
    seq_eq_outside_widen(s2, s1, lo as int + 4, lo as int + 8, lo as int, hi as int);
    seq_eq_outside_trans(s2, s1, s0, lo as int, hi as int);
    seq_eq_outside_preserve4(s2, s1, lo as int + 4, lo as int + 8, lo as int);
    simd_v4_key_match::<T, K, O>(r0, s2, lo as int, 8);
    simd_v4_key_match::<T, K, O>(r1, s2, lo as int + 4, 4);
    seq_cat2_key_match::<T, K, 4, O>(simd_seq(r0), simd_seq(r1), s2, lo as int, 8);
    simd_store_v4_8_var(v, lo + 8, hi, ord, r2, r3);
    ghost let sf = v.view();
    seq_eq_outside_widen(sf, s2, lo as int + 8, hi as int, lo as int, hi as int);
    seq_eq_outside_trans(sf, s2, s0, lo as int, hi as int);
    seq_take_skip_from_eq_outside(sf, s0, lo as int, hi as int);
    simd_seq_props(r2);
    simd_seq_props(r3);
    ghost let sr_lo = simd_seq(r0).concat(simd_seq(r1));
    ghost let sr_hi = simd_seq(r2).concat(simd_seq(r3));
    seq_eq_outside_preserve_key_match::<T, K, 4, O>(sr_lo, s2, sf, lo as int + 8, hi as int, lo as int, 8);
    seq_cat2_key_match::<T, K, 4, O>(sr_lo, sr_hi, sf, lo as int, n as int);
}

const fn simd_sort_small_v4_16<T: SimdElement + Ord + Copy, K: SimdMax, O: SimdOrder<T, K, 4>>(
    v: []mut T,
    lo: usize,
    hi: usize,
    ord: O,
    max_k: K,
)
    requires lo <= hi && hi <= v.len() && hi - lo > 8 && hi - lo <= 16
    requires max_k == O::key_max_spec()
    ensures v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures seq_perm(v.view(), old(v.view()))
    ensures seq_sorted_range::<T, OrdLess<T>>(v.view(), lo as int, hi as int)
    panics if false
{
    ghost let s0 = v.view();
    let (v0, v1, v2, v3) = simd_load_v4_16(v, lo, hi, ord, max_k);
    let (r0, r1, r2, r3) = simd_sort16_v4(v0, v1, v2, v3);
    simd_store_v4_16(v, lo, hi, ord, r0, r1, r2, r3);

    assert seq_eq_outside(v.view(), s0, lo as int, hi as int) && seq_perm(v.view(), s0) && seq_sorted_range::<
        T,
        OrdLess<T>
    >(v.view(), lo as int, hi as int) by {
        simd_seq_props(v0);
        simd_seq_props(v1);
        simd_seq_props(v2);
        simd_seq_props(v3);
        simd_seq_props(r0);
        simd_seq_props(r1);
        simd_seq_props(r2);
        simd_seq_props(r3);
        let padded = simd_seq(v0).concat(simd_seq(v1)).concat(simd_seq(v2).concat(simd_seq(v3)));
        let sorted_k = simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3)));
        simd_sort_finish_padded(ord, s0, v.view(), lo as int, hi as int, padded, sorted_k, max_k);
    };
}

const fn simd_sort_small_v4_8<T: SimdElement + Ord + Copy, K: SimdMax, O: SimdOrder<T, K, 4>>(
    v: []mut T,
    lo: usize,
    hi: usize,
    ord: O,
    max_k: K,
)
    requires lo <= hi && hi <= v.len() && hi - lo > 4 && hi - lo <= 8
    requires max_k == O::key_max_spec()
    ensures v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures seq_perm(v.view(), old(v.view()))
    ensures seq_sorted_range::<T, OrdLess<T>>(v.view(), lo as int, hi as int)
    panics if false
{
    ghost let s0 = v.view();
    let n = hi.wrapping_sub(lo);
    let v0_in = ord.v_to_key(unsafe load_unaligned::<T, 4>(v.ptr + lo));
    let v0 = simd_sort_v4(v0_in);
    let buf = simd_load_key_tail4::<T, K, O>(v, lo + 4, hi, ord, max_k);
    let v1_in = Simd::<K, 4>::from_array(buf);
    let v1 = simd_sort_v4(v1_in);
    let (r0, r1) = simd_merge2::<K, 4, SimdBitonic4>(v0, v1);
    let t0 = ord.v_from_key(r0);
    let t1 = ord.v_from_key(r1);

    assert O::to_key_spec(t0[0]) == r0[0] && O::to_key_spec(t0[1]) == r0[1] && O::to_key_spec(t0[2]) == r0[2] && O::to_key_spec(
        t0[3],
    ) == r0[3] && O::to_key_spec(t1[0]) == r1[0] && O::to_key_spec(t1[1]) == r1[1] && O::to_key_spec(t1[2]) == r1[2] && O::to_key_spec(
        t1[3],
    ) == r1[3] by {};
    simd_store_v4_at(v, lo, t0);
    ghost let s1 = v.view();
    seq_eq_outside_widen(s1, s0, lo as int, lo as int + 4, lo as int, hi as int);
    simd_store_tail::<T, 4>(v, lo + 4, hi, t1.to_array());
    seq_eq_outside_preserve4(v.view(), s1, lo as int + 4, hi as int, lo as int);
    seq_eq_outside_widen(v.view(), s1, lo as int + 4, hi as int, lo as int, hi as int);
    seq_eq_outside_trans(v.view(), s1, s0, lo as int, hi as int);
    seq_take_skip_from_eq_outside(v.view(), s0, lo as int, hi as int);

    assert seq_eq_outside(v.view(), s0, lo as int, hi as int) && seq_perm(v.view(), s0) && seq_sorted_range::<
        T,
        OrdLess<T>
    >(v.view(), lo as int, hi as int) by {
        simd_v4_key_match::<T, K, O>(v0_in, s0, lo as int, n as int);
        simd_v4_key_match::<T, K, O>(v1_in, s0, lo as int + 4, n as int - 4);
        simd_v4_pad_match(v0_in, n as int, max_k);
        simd_v4_pad_match(v1_in, n as int - 4, max_k);
        simd_v4_key_match::<T, K, O>(r0, v.view(), lo as int, n as int);
        simd_v4_key_match::<T, K, O>(r1, v.view(), lo as int + 4, n as int - 4);
        let padded = simd_seq(v0_in).concat(simd_seq(v1_in));
        let sorted_k = simd_seq(r0).concat(simd_seq(r1));
        seq_perm_concat(simd_seq(v0), simd_seq(v1), simd_seq(v0_in), simd_seq(v1_in));
        perm_trans_cf(sorted_k, simd_seq(v0).concat(simd_seq(v1)), padded);
        seq_cat2_key_match::<T, K, 4, O>(simd_seq(v0_in), simd_seq(v1_in), s0, lo as int, n as int);
        seq_cat2_pad_match(simd_seq(v0_in), simd_seq(v1_in), n as int, max_k);
        seq_cat2_key_match::<T, K, 4, O>(simd_seq(r0), simd_seq(r1), v.view(), lo as int, n as int);
        simd_sort_finish_padded(ord, s0, v.view(), lo as int, hi as int, padded, sorted_k, max_k);
    };
}

const fn simd_sort_small_v4<T: SimdElement + Ord + Copy, K: SimdMax, O: SimdOrder<T, K, 4>>(
    v: []mut T,
    lo: usize,
    hi: usize,
    ord: O,
)
    requires lo <= hi && hi <= v.len() && hi - lo <= 32
    ensures v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures seq_perm(v.view(), old(v.view()))
    ensures seq_sorted_range::<T, OrdLess<T>>(v.view(), lo as int, hi as int)
    panics if false
{
    ghost let s0 = v.view();
    seq_perm_refl(s0);
    seq_eq_outside_refl(s0, lo as int, hi as int);
    let n = hi.wrapping_sub(lo);
    if n < 2 {
        seq_sorted_range_from_adj::<T>(s0, lo as int, hi as int);
        return;
    }
    if n == 2 {
        let a = unsafe v.ptr[lo];
        let b = unsafe v.ptr[lo + 1];
        let ka = ord.to_key(a);
        let kb = ord.to_key(b);
        ord.key_lt(b, a, kb, ka);
        ord.key_lt(a, b, ka, kb);
        if ka > kb {
            unsafe v.ptr[lo] = b;
            unsafe v.ptr[lo + 1] = a;
            assert v.view() == s0.update(lo as int, b).update(lo as int + 1, a) by {};
            seq_perm_swap(s0, lo as int, lo as int + 1);
            seq_eq_outside_from_take_skip(v.view(), s0, lo as int, hi as int);
            assert !T::less(&a, &b) by {
                T::less_irrefl(&a);
                if T::less(&a, &b) {
                    T::less_trans(&a, &b, &a);
                }
            };
        }
        seq_sorted_range_from_adj::<T>(v.view(), lo as int, hi as int);
        return;
    }
    let max_k = ord.key_max();
    if n <= 4 {
        let mut buf: [K; 4] = [max_k; 4];
        let mut i: usize = 0;
        while i < n
            invariant 0 <= i && i <= n && v.view() == s0
            invariant forall q in 0..i as int { buf[q as usize] == O::to_key_spec(s0[lo as int + q]) }
            invariant forall q in i as int..4 { buf[q as usize] == max_k }
            decreases n - i
        {
            buf[i] = ord.to_key(unsafe v.ptr[lo + i]);
            i += 1;
        }
        let v_in = Simd::<K, 4>::from_array(buf);
        let r = simd_sort_v4(v_in);
        let t = ord.v_from_key(r);

        assert O::to_key_spec(t[0]) == r[0] && O::to_key_spec(t[1]) == r[1] && O::to_key_spec(t[2]) == r[2] && O::to_key_spec(
            t[3],
        ) == r[3] by {};
        let s = t.to_array();
        let mut j: usize = 0;
        while j < n
            invariant 0 <= j && j <= n && v.view().len() == s0.len()
            invariant v.view().take(lo as int) == s0.take(lo as int) && v.view().skip(hi as int) == s0.skip(hi as int)
            invariant forall q in 0..j as int { v.view()[lo as int + q] == s[q as usize] }
            decreases n - j
        {
            ghost let sb = v.view();
            unsafe v.ptr[lo + j] = s[j];
            assert v.view().take(lo as int) == sb.take(lo as int) && v.view().skip(hi as int) == sb.skip(hi as int) by {};
            j += 1;
        }

        assert seq_eq_outside(v.view(), s0, lo as int, hi as int) && seq_perm(v.view(), s0) && seq_sorted_range::<
            T,
            OrdLess<T>
        >(v.view(), lo as int, hi as int) by {
            simd_v4_key_match::<T, K, O>(v_in, s0, lo as int, n as int);
            simd_v4_pad_match(v_in, n as int, max_k);
            simd_v4_key_match::<T, K, O>(r, v.view(), lo as int, n as int);
            simd_sort_finish_padded(ord, s0, v.view(), lo as int, hi as int, simd_seq(v_in), simd_seq(r), max_k);
        };
        return;
    }
    if n <= 8 {
        simd_sort_small_v4_8(v, lo, hi, ord, max_k);
        return;
    }
    if n <= 16 {
        simd_sort_small_v4_16(v, lo, hi, ord, max_k);
        return;
    }
    simd_sort_small_v4_32(v, lo, hi, ord, max_k);
}

lemma seq_bitonic_at_rev<K: Ord>(r: Seq<K>, s: Seq<K>, t: K)
    requires seq_is_rev(r, s) && seq_bitonic_at(s, t)
    ensures seq_bitonic_at(r, t)
{
    let n = s.len() as int;
    let p0 = bit_p(s, t);
    let q0 = bit_q(s, t);
    let inner0 = bit_in(s, t);
    let rp = n - q0;
    let rq = n - p0;
    let mut k: int = 0;
    while k < n
        invariant 0 <= k && k <= n
        invariant inner0 ==> forall i in 0..k { K::less(&r[i], &t) == (rp <= i && i < rq) }
        invariant !inner0 ==> forall i in 0..k { K::less(&r[i], &t) == (i < rp || rq <= i) }
        decreases n - k
    {
        assert r[k] == s[n - 1 - k] by {};
        k += 1;
    }
    seq_bitonic_canon(r, t, rp, rq, inner0);
}

lemma seq_bitonic_up_to_rev<K: SimdMax>(r: Seq<K>, s: Seq<K>)
    requires seq_is_rev(r, s)
    requires seq_bitonic_up_to(s, s.len())
    ensures seq_bitonic_up_to(r, r.len())
{
    let n = s.len() as int;
    let mut k: int = 0;
    while k < n
        invariant 0 <= k && k <= n
        invariant seq_bitonic_up_to(r, k as nat)
        decreases n - k
    {
        assert r[k] == s[n - 1 - k] by {};
        seq_bitonic_up_to_get(s, s.len(), n - 1 - k);
        seq_bitonic_at_rev(r, s, r[k]);
        k += 1;
    }
}

lemma seq_is_rev_4<K>(r: Seq<K>, s: Seq<K>)
    requires r.len() == 4 && s.len() == 4
    requires r[0] == s[3] && r[1] == s[2] && r[2] == s[1] && r[3] == s[0]
    ensures seq_is_rev(r, s)
{
    let mut k: int = 0;
    while k < 4
        invariant 0 <= k && k <= 4
        invariant forall q in 0..k { r[q] == s[3 - q] }
        decreases 4 - k
    {
        if k == 0 {
            assert r[0] == s[3] by {};
        } else if k == 1 {
            assert r[1] == s[2] by {};
        } else if k == 2 {
            assert r[2] == s[1] by {};
        } else {
            assert r[3] == s[0] by {};
        }
        k += 1;
    }
}

lemma seq_cx_pair_4<K: SimdMax>(a: Seq<K>, b: Seq<K>, lo: Seq<K>, hi: Seq<K>)
    requires a.len() == 4 && b.len() == 4 && lo.len() == 4 && hi.len() == 4
    requires lo[0] == if K::less(&a[0], &b[0]) {
        a[0]
    } else {
        b[0]
    }
    requires hi[0] == if K::less(&b[0], &a[0]) {
        a[0]
    } else {
        b[0]
    }
    requires lo[1] == if K::less(&a[1], &b[1]) {
        a[1]
    } else {
        b[1]
    }
    requires hi[1] == if K::less(&b[1], &a[1]) {
        a[1]
    } else {
        b[1]
    }
    requires lo[2] == if K::less(&a[2], &b[2]) {
        a[2]
    } else {
        b[2]
    }
    requires hi[2] == if K::less(&b[2], &a[2]) {
        a[2]
    } else {
        b[2]
    }
    requires lo[3] == if K::less(&a[3], &b[3]) {
        a[3]
    } else {
        b[3]
    }
    requires hi[3] == if K::less(&b[3], &a[3]) {
        a[3]
    } else {
        b[3]
    }
    ensures seq_cx_pair(a, b, lo, hi)
{
    cx2_pair_ok(a[0], b[0], lo[0], hi[0]);
    cx2_pair_ok(a[1], b[1], lo[1], hi[1]);
    cx2_pair_ok(a[2], b[2], lo[2], hi[2]);
    cx2_pair_ok(a[3], b[3], lo[3], hi[3]);
    let mut k: int = 0;
    while k < 4
        invariant 0 <= k && k <= 4
        invariant forall q in 0..k {
            lo[q] == a[q] && hi[q] == b[q] && !K::less(&b[q], &a[q]) || lo[q] == b[q] && hi[q] == a[q] && !K::less(
                &a[q],
                &b[q],
            )
        }
        decreases 4 - k
    {
        if k == 0 {
            if !K::less(&a[0], &b[0]) {
                assert lo[0] == b[0] && hi[0] == a[0] by {};
            } else {
                assert lo[0] == a[0] && hi[0] == b[0] && !K::less(&b[0], &a[0]) by {};
            }
        } else if k == 1 {
            if !K::less(&a[1], &b[1]) {
                assert lo[1] == b[1] && hi[1] == a[1] by {};
            } else {
                assert lo[1] == a[1] && hi[1] == b[1] && !K::less(&b[1], &a[1]) by {};
            }
        } else if k == 2 {
            if !K::less(&a[2], &b[2]) {
                assert lo[2] == b[2] && hi[2] == a[2] by {};
            } else {
                assert lo[2] == a[2] && hi[2] == b[2] && !K::less(&b[2], &a[2]) by {};
            }
        } else {
            if !K::less(&a[3], &b[3]) {
                assert lo[3] == b[3] && hi[3] == a[3] by {};
            } else {
                assert lo[3] == a[3] && hi[3] == b[3] && !K::less(&b[3], &a[3]) by {};
            }
        }
        k += 1;
    }
}

spec fn seq_half_part4<K: Ord>(s: Seq<K>) bool {
    return s.len() == 4 && !K::less(&s[2], &s[0]) && !K::less(&s[3], &s[0]) && !K::less(&s[2], &s[1]) && !K::less(
        &s[3],
        &s[1],
    );
}

lemma bitonic_clean4_s2<K: SimdMax>(a: Seq<K>, b: Seq<K>)
    requires a.len() == 4 && b.len() == 4
    requires seq_bitonic_up_to(a, 4)
    requires b[0] == if K::less(&a[0], &a[2]) {
        a[0]
    } else {
        a[2]
    }
    requires b[2] == if K::less(&a[2], &a[0]) {
        a[0]
    } else {
        a[2]
    }
    requires b[1] == if K::less(&a[1], &a[3]) {
        a[1]
    } else {
        a[3]
    }
    requires b[3] == if K::less(&a[3], &a[1]) {
        a[1]
    } else {
        a[3]
    }
    ensures seq_half_part4(b)
    ensures seq_perm(b, a)
{
    let a0 = Seq::<K>::empty().push(a[0]).push(a[1]);
    let a1 = Seq::<K>::empty().push(a[2]).push(a[3]);
    let lo = Seq::<K>::empty().push(b[0]).push(b[1]);
    let hi = Seq::<K>::empty().push(b[2]).push(b[3]);
    let aa = a0.concat(a1);
    let bb = lo.concat(hi);
    assert a[0] == aa[0] && a[1] == aa[1] && a[2] == aa[2] && a[3] == aa[3] by {};
    assert b[0] == bb[0] && b[1] == bb[1] && b[2] == bb[2] && b[3] == bb[3] by {};
    assert a == aa by {};
    assert b == bb by {};
    seq_bitonic_up_to_eq(a, aa, 4);
    cx2_pair_ok(a[0], a[2], b[0], b[2]);
    cx2_pair_ok(a[1], a[3], b[1], b[3]);
    assert seq_cx_pair(a0, a1, lo, hi) by {};
    bitonic_half_clean_up_to(a0, a1, lo, hi);
    seq_eq_sorted_perm_only(bb, a, aa);
    seq_perm_sym(bb, a);
    seq_eq_sorted_perm_only(a, b, bb);
    seq_perm_sym(a, b);
}

lemma seq_cat2_direct_match<T>(a: Seq<T>, b: Seq<T>, s: Seq<T>, base: int, lim: int)
    requires 0 <= base && base + lim <= s.len()
    requires forall q in 0..a.len() { q < lim ==> a[q] == s[base + q] }
    requires forall q in 0..b.len() { q < lim - a.len() as int ==> b[q] == s[base + a.len() as int + q] }
    ensures forall q in 0..a.concat(b).len() { q < lim ==> a.concat(b)[q] == s[base + q] }
{
    let c = a.concat(b);
    let la = a.len() as int;
    let lc = c.len() as int;
    let mut k: int = 0;
    while k < lc
        invariant 0 <= k && k <= lc
        invariant forall q in 0..k { q < lim ==> c[q] == s[base + q] }
        decreases lc - k
    {
        if k < lim {
            if k < la {
                assert c[k] == a[k] by {};
            } else {
                assert c[k] == b[k - la] by {};
            }
        }
        k += 1;
    }
}

lemma seq_cat4_direct_match<T>(a: Seq<T>, b: Seq<T>, c: Seq<T>, d: Seq<T>, s: Seq<T>, base: int, lim: int)
    requires 0 <= base && base + lim <= s.len()
    requires forall q in 0..a.len() { q < lim ==> a[q] == s[base + q] }
    requires forall q in 0..b.len() { q < lim - a.len() as int ==> b[q] == s[base + a.len() as int + q] }
    requires forall q in 0..c.len() {
        q < lim - (a.len() + b.len()) as int ==> c[q] == s[base + (a.len() + b.len()) as int + q]
    }
    requires forall q in 0..d.len() {
        q < lim - (a.len() + b.len() + c.len()) as int ==> d[q] == s[base + (a.len() + b.len() + c.len()) as int + q]
    }
    ensures forall q in 0..a.concat(b).concat(c.concat(d)).len() {
        q < lim ==> a.concat(b).concat(c.concat(d))[q] == s[base + q]
    }
{
    seq_cat2_direct_match(a, b, s, base, lim);
    seq_cat2_direct_match(c, d, s, base + (a.len() + b.len()) as int, lim - (a.len() + b.len()) as int);
    seq_cat2_direct_match(a.concat(b), c.concat(d), s, base, lim);
}

lemma seq_eq_outside_preserve_match<T>(
    sv: Seq<T>,
    s1: Seq<T>,
    s2: Seq<T>,
    mod_lo: int,
    mod_hi: int,
    base: int,
    lim: int,
)
    requires seq_eq_outside(s2, s1, mod_lo, mod_hi)
    requires 0 <= base && base + sv.len() as int <= mod_lo && base + lim <= s1.len()
    requires forall q in 0..sv.len() { q < lim ==> sv[q] == s1[base + q] }
    ensures forall q in 0..sv.len() { q < lim ==> sv[q] == s2[base + q] }
{
    let n = sv.len() as int;
    let mut k: int = 0;
    while k < n
        invariant 0 <= k && k <= n
        invariant forall q in 0..k { q < lim ==> sv[q] == s2[base + q] }
        decreases n - k
    {
        if k < lim {
            seq_eq_outside_at(s2, s1, mod_lo, mod_hi, base + k);
        }
        k += 1;
    }
}

lemma simd_sort_finish_padded_direct<T: SimdMax>(
    s0: Seq<T>,
    s1: Seq<T>,
    lo: int,
    hi: int,
    padded: Seq<T>,
    sorted_k: Seq<T>,
    max_val: T,
)
    requires 0 <= lo && lo <= hi && hi <= s0.len() && s1.len() == s0.len()
    requires s1.take(lo) == s0.take(lo) && s1.skip(hi) == s0.skip(hi)
    requires max_val == T::max_spec()
    requires hi - lo <= padded.len() && sorted_k.len() == padded.len()
    requires seq_perm(sorted_k, padded) && seq_sorted(sorted_k)
    requires forall q in 0..padded.len() { q < hi - lo ==> padded[q] == s0[lo + q] }
    requires forall q in 0..padded.len() { hi - lo <= q ==> padded[q] == max_val }
    requires forall q in 0..sorted_k.len() { q < hi - lo ==> sorted_k[q] == s1[lo + q] }
    ensures seq_eq_outside(s1, s0, lo, hi)
    ensures seq_perm(s1, s0)
    ensures seq_sorted_range::<T, OrdLess<T>>(s1, lo, hi)
{
    let n = hi - lo;
    let orig_t = s0.subrange(lo, hi);
    let out_t = s1.subrange(lo, hi);
    let orig_k = padded.take(n);
    let sorted_n = sorted_k.take(n);
    let mut k: int = 0;
    while k < n
        invariant 0 <= k && k <= n
        invariant forall q in 0..k {
            orig_k[q] == orig_t[q] && !T::less(&max_val, &orig_k[q]) && sorted_n[q] == out_t[q]
        }
        decreases n - k
    {
        assert orig_k[k] == padded[k] && sorted_n[k] == sorted_k[k] && orig_t[k] == s0[lo + k] && out_t[k] == s1[lo + k] by {};
        T::max_is_top(orig_t[k], max_val);
        k += 1;
    }
    assert orig_t == orig_k by {};
    assert out_t == sorted_n by {};
    assert forall q in n..padded.len() as int { padded[q] == max_val } by {};
    seq_sorted_unpad(orig_k, padded, sorted_k, max_val);
    seq_eq_sorted_perm(out_t, sorted_n, orig_t, orig_k);
    seq_subrange_replace_perm_sorted(s0, s1, lo, hi);
}

lemma simd_rev8<K: SimdElement>(br: Simd<K, 8>, b: Simd<K, 8>)
    requires br[0] == b[7] && br[1] == b[6] && br[2] == b[5] && br[3] == b[4] && br[4] == b[3] && br[5] == b[2] && br[6] == b[1] && br[7] == b[0]
    ensures seq_is_rev(simd_seq(br), simd_seq(b))
{
    simd_seq_props(b);
    simd_seq_props(br);
    let sb = simd_seq(b);
    let sbr = simd_seq(br);

    assert sbr[0] == sb[7] && sbr[1] == sb[6] && sbr[2] == sb[5] && sbr[3] == sb[4] && sbr[4] == sb[3] && sbr[5] == sb[2] && sbr[6] == sb[1] && sbr[7] == sb[0] by {};
    let mut k: int = 0;
    while k < 8
        invariant 0 <= k && k <= 8
        invariant forall q in 0..k { sbr[q] == sb[7 - q] }
        decreases 8 - k
    {
        if k == 0 {
            assert sbr[0] == sb[7] by {};
        } else if k == 1 {
            assert sbr[1] == sb[6] by {};
        } else if k == 2 {
            assert sbr[2] == sb[5] by {};
        } else if k == 3 {
            assert sbr[3] == sb[4] by {};
        } else if k == 4 {
            assert sbr[4] == sb[3] by {};
        } else if k == 5 {
            assert sbr[5] == sb[2] by {};
        } else if k == 6 {
            assert sbr[6] == sb[1] by {};
        } else {
            assert sbr[7] == sb[0] by {};
        }
        k += 1;
    }
}

lemma simd_v8_direct_match<T: SimdElement>(v: Simd<T, 8>, s: Seq<T>, base: int, lim: int)
    requires 0 <= base && base + lim <= s.len()
    requires 0 < lim ==> v[0] == s[base]
    requires 1 < lim ==> v[1] == s[base + 1]
    requires 2 < lim ==> v[2] == s[base + 2]
    requires 3 < lim ==> v[3] == s[base + 3]
    requires 4 < lim ==> v[4] == s[base + 4]
    requires 5 < lim ==> v[5] == s[base + 5]
    requires 6 < lim ==> v[6] == s[base + 6]
    requires 7 < lim ==> v[7] == s[base + 7]
    ensures simd_seq(v).len() == 8
    ensures forall q in 0..simd_seq(v).len() { q < lim ==> simd_seq(v)[q] == s[base + q] }
{
    simd_seq_props(v);
    let sv = simd_seq(v);

    assert sv[0] == v[0] && sv[1] == v[1] && sv[2] == v[2] && sv[3] == v[3] && sv[4] == v[4] && sv[5] == v[5] && sv[6] == v[6] && sv[7] == v[7] by {};
    let mut k: int = 0;
    while k < 8
        invariant 0 <= k && k <= 8
        invariant forall q in 0..k { q < lim ==> sv[q] == s[base + q] }
        decreases 8 - k
    {
        if k == 0 {
            assert 0 < lim ==> sv[0] == s[base] by {};
        } else if k == 1 {
            assert 1 < lim ==> sv[1] == s[base + 1] by {};
        } else if k == 2 {
            assert 2 < lim ==> sv[2] == s[base + 2] by {};
        } else if k == 3 {
            assert 3 < lim ==> sv[3] == s[base + 3] by {};
        } else if k == 4 {
            assert 4 < lim ==> sv[4] == s[base + 4] by {};
        } else if k == 5 {
            assert 5 < lim ==> sv[5] == s[base + 5] by {};
        } else if k == 6 {
            assert 6 < lim ==> sv[6] == s[base + 6] by {};
        } else {
            assert 7 < lim ==> sv[7] == s[base + 7] by {};
        }
        k += 1;
    }
}

lemma simd_v8_pad_match<K: SimdElement>(v: Simd<K, 8>, lim: int, max_k: K)
    requires lim <= 0 ==> v[0] == max_k
    requires lim <= 1 ==> v[1] == max_k
    requires lim <= 2 ==> v[2] == max_k
    requires lim <= 3 ==> v[3] == max_k
    requires lim <= 4 ==> v[4] == max_k
    requires lim <= 5 ==> v[5] == max_k
    requires lim <= 6 ==> v[6] == max_k
    requires lim <= 7 ==> v[7] == max_k
    ensures simd_seq(v).len() == 8
    ensures forall q in 0..simd_seq(v).len() { lim <= q ==> simd_seq(v)[q] == max_k }
{
    simd_seq_props(v);
    let sv = simd_seq(v);

    assert sv[0] == v[0] && sv[1] == v[1] && sv[2] == v[2] && sv[3] == v[3] && sv[4] == v[4] && sv[5] == v[5] && sv[6] == v[6] && sv[7] == v[7] by {};
    let mut k: int = 0;
    while k < 8
        invariant 0 <= k && k <= 8
        invariant forall q in 0..k { lim <= q ==> sv[q] == max_k }
        decreases 8 - k
    {
        if k == 0 {
            assert lim <= 0 ==> sv[0] == max_k by {};
        } else if k == 1 {
            assert lim <= 1 ==> sv[1] == max_k by {};
        } else if k == 2 {
            assert lim <= 2 ==> sv[2] == max_k by {};
        } else if k == 3 {
            assert lim <= 3 ==> sv[3] == max_k by {};
        } else if k == 4 {
            assert lim <= 4 ==> sv[4] == max_k by {};
        } else if k == 5 {
            assert lim <= 5 ==> sv[5] == max_k by {};
        } else if k == 6 {
            assert lim <= 6 ==> sv[6] == max_k by {};
        } else {
            assert lim <= 7 ==> sv[7] == max_k by {};
        }
        k += 1;
    }
}

@always_inline
const fn simd_load_v8_at<T: SimdElement + Copy>(v: []mut T, off: usize) Simd<T, 8>
    requires off <= v.len() && 8 <= v.len() - off
    ensures |r| simd_seq(r).len() == 8
    ensures |r| forall q in 0..8 as int { simd_seq(r)[q] == v.view()[off as int + q] }
    panics if false
{
    let r = unsafe load_unaligned::<T, 8>(v.ptr + off);
    simd_v8_direct_match(r, v.view(), off as int, 8);
    return r;
}

@always_inline
const fn simd_store_v8_at<T: SimdElement + Copy>(v: []mut T, off: usize, t: Simd<T, 8>)
    requires off <= v.len() && 8 <= v.len() - off
    ensures v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), off as int, off as int + 8)
    ensures simd_seq(t).len() == 8
    ensures forall q in 0..8 as int { simd_seq(t)[q] == v.view()[off as int + q] }
    panics if false
{
    ghost let s0 = v.view();
    unsafe store_unaligned(v.ptr + off, t);
    seq_eq_outside_from_take_skip(v.view(), s0, off as int, off as int + 8);
    simd_v8_direct_match(t, v.view(), off as int, 8);
}

@always_inline
const fn simd_load_tail_v8<T: SimdElement + Copy>(v: []mut T, base: usize, hi: usize, max_val: T) Simd<T, 8>
    requires base <= hi && hi <= v.len() && hi - base <= 8
    ensures |r| simd_seq(r).len() == 8
    ensures |r| forall q in 0..8 as int { q < hi as int - base as int ==> simd_seq(r)[q] == v.view()[base as int + q] }
    ensures |r| forall q in 0..8 as int { hi as int - base as int <= q ==> simd_seq(r)[q] == max_val }
    panics if false
{
    let count = hi.wrapping_sub(base);
    let mut buf: [T; 8] = [max_val; 8];
    let mut i: usize = 0;
    while i < count
        invariant 0 <= i && i <= count
        invariant forall q in 0..i as int { buf[q as usize] == v.view()[base as int + q] }
        invariant forall q in i as int..8 { buf[q as usize] == max_val }
        decreases count - i
    {
        buf[i] = unsafe v.ptr[base + i];
        i += 1;
    }
    let r = Simd::<T, 8>::from_array(buf);
    simd_v8_direct_match(r, v.view(), base as int, count as int);
    simd_v8_pad_match(r, count as int, max_val);
    return r;
}

@always_inline
const fn simd_load_tail2_v8<T: SimdElement + Copy>(v: []mut T, base: usize, hi: usize, max_val: T) (
    Simd<T, 8>,
    Simd<T, 8>
)
    requires base <= hi && hi <= v.len() && hi - base <= 16
    ensures |r| simd_seq(r.0).len() == 8 && simd_seq(r.1).len() == 8
    ensures |r| forall q in 0..8 as int {
        q < hi as int - base as int ==> simd_seq(r.0)[q] == v.view()[base as int + q]
    }
    ensures |r| forall q in 0..8 as int { hi as int - base as int <= q ==> simd_seq(r.0)[q] == max_val }
    ensures |r| forall q in 0..8 as int {
        q < hi as int - base as int - 8 ==> simd_seq(r.1)[q] == v.view()[base as int + 8 + q]
    }
    ensures |r| forall q in 0..8 as int { hi as int - base as int - 8 <= q ==> simd_seq(r.1)[q] == max_val }
    panics if false
{
    let count = hi.wrapping_sub(base);
    let mut buf: [T; 16] = [max_val; 16];
    let mut i: usize = 0;
    while i < count
        invariant 0 <= i && i <= count
        invariant forall q in 0..i as int { buf[q as usize] == v.view()[base as int + q] }
        invariant forall q in i as int..16 { buf[q as usize] == max_val }
        decreases count - i
    {
        buf[i] = unsafe v.ptr[base + i];
        i += 1;
    }
    let r0 = Simd::<T, 8>::from_array([buf[0], buf[1], buf[2], buf[3], buf[4], buf[5], buf[6], buf[7]]);
    let r1 = Simd::<T, 8>::from_array([buf[8], buf[9], buf[10], buf[11], buf[12], buf[13], buf[14], buf[15]]);
    simd_v8_direct_match(r0, v.view(), base as int, count as int);
    simd_v8_direct_match(r1, v.view(), base as int + 8, count as int - 8);
    simd_v8_pad_match(r0, count as int, max_val);
    simd_v8_pad_match(r1, count as int - 8, max_val);
    return (r0, r1);
}

@always_inline
const fn simd_load_tail4_v8<T: SimdElement + Copy>(v: []mut T, base: usize, hi: usize, max_val: T) (
    Simd<T, 8>,
    Simd<T, 8>,
    Simd<T, 8>,
    Simd<T, 8>
)
    requires base <= hi && hi <= v.len() && hi - base <= 32
    ensures |r| simd_seq(r.0).len() == 8 && simd_seq(r.1).len() == 8 && simd_seq(r.2).len() == 8 && simd_seq(r.3).len() == 8
    ensures |r| forall q in 0..8 as int {
        q < hi as int - base as int ==> simd_seq(r.0)[q] == v.view()[base as int + q]
    }
    ensures |r| forall q in 0..8 as int { hi as int - base as int <= q ==> simd_seq(r.0)[q] == max_val }
    ensures |r| forall q in 0..8 as int {
        q < hi as int - base as int - 8 ==> simd_seq(r.1)[q] == v.view()[base as int + 8 + q]
    }
    ensures |r| forall q in 0..8 as int { hi as int - base as int - 8 <= q ==> simd_seq(r.1)[q] == max_val }
    ensures |r| forall q in 0..8 as int {
        q < hi as int - base as int - 16 ==> simd_seq(r.2)[q] == v.view()[base as int + 16 + q]
    }
    ensures |r| forall q in 0..8 as int { hi as int - base as int - 16 <= q ==> simd_seq(r.2)[q] == max_val }
    ensures |r| forall q in 0..8 as int {
        q < hi as int - base as int - 24 ==> simd_seq(r.3)[q] == v.view()[base as int + 24 + q]
    }
    ensures |r| forall q in 0..8 as int { hi as int - base as int - 24 <= q ==> simd_seq(r.3)[q] == max_val }
    panics if false
{
    let count = hi.wrapping_sub(base);
    let mut buf: [T; 32] = [max_val; 32];
    let mut i: usize = 0;
    while i < count
        invariant 0 <= i && i <= count
        invariant forall q in 0..i as int { buf[q as usize] == v.view()[base as int + q] }
        invariant forall q in i as int..32 { buf[q as usize] == max_val }
        decreases count - i
    {
        buf[i] = unsafe v.ptr[base + i];
        i += 1;
    }
    let r0 = Simd::<T, 8>::from_array([buf[0], buf[1], buf[2], buf[3], buf[4], buf[5], buf[6], buf[7]]);
    let r1 = Simd::<T, 8>::from_array([buf[8], buf[9], buf[10], buf[11], buf[12], buf[13], buf[14], buf[15]]);
    let r2 = Simd::<T, 8>::from_array([buf[16], buf[17], buf[18], buf[19], buf[20], buf[21], buf[22], buf[23]]);
    let r3 = Simd::<T, 8>::from_array([buf[24], buf[25], buf[26], buf[27], buf[28], buf[29], buf[30], buf[31]]);
    simd_v8_direct_match(r0, v.view(), base as int, count as int);
    simd_v8_direct_match(r1, v.view(), base as int + 8, count as int - 8);
    simd_v8_direct_match(r2, v.view(), base as int + 16, count as int - 16);
    simd_v8_direct_match(r3, v.view(), base as int + 24, count as int - 24);
    simd_v8_pad_match(r0, count as int, max_val);
    simd_v8_pad_match(r1, count as int - 8, max_val);
    simd_v8_pad_match(r2, count as int - 16, max_val);
    simd_v8_pad_match(r3, count as int - 24, max_val);
    return (r0, r1, r2, r3);
}

@always_inline
const fn simd_clean_v8_s1<K: SimdMax>(v: Simd<K, 8>) Simd<K, 8>
    requires seq_bitonic_up_to(simd_seq(v), 8)
    ensures |v1| seq_bitonic_up_to(simd_seq(v1).take(4), 4)
    ensures |v1| seq_bitonic_up_to(simd_seq(v1).skip(4), 4)
    ensures |v1| seq_perm(
        simd_seq(v1).take(4).concat(simd_seq(v1).skip(4)),
        simd_seq(v).take(4).concat(simd_seq(v).skip(4)),
    )
    ensures |v1| forall i in 0..4 as int {
        forall j in 0..4 as int { !K::less(&simd_seq(v1).skip(4)[j], &simd_seq(v1).take(4)[i]) }
    }
    panics if false
{
    let m4 = Mask::<8>::from_array([false, false, false, false, true, true, true, true]);
    let s4 = swizzle(v, [4, 5, 6, 7, 0, 1, 2, 3]);
    let v1 = m4.choose(v.max(s4), v.min(s4));
    simd_seq_props(v);
    simd_seq_props(v1);
    ghost let a = simd_seq(v).take(4);
    ghost let b = simd_seq(v).skip(4);
    ghost let lo = simd_seq(v1).take(4);
    ghost let hi = simd_seq(v1).skip(4);
    assert simd_seq(v) == a.concat(b) by {};
    seq_bitonic_up_to_eq(simd_seq(v), a.concat(b), 8);
    seq_cx_pair_4(a, b, lo, hi);
    bitonic_half_clean_up_to(a, b, lo, hi);
    return v1;
}

@always_inline
const fn simd_clean_v8_s2<K: SimdMax>(v1: Simd<K, 8>) Simd<K, 8>
    requires seq_bitonic_up_to(simd_seq(v1).take(4), 4)
    requires seq_bitonic_up_to(simd_seq(v1).skip(4), 4)
    ensures |v2| seq_half_part4(simd_seq(v2).take(4)) && seq_perm(simd_seq(v2).take(4), simd_seq(v1).take(4))
    ensures |v2| seq_half_part4(simd_seq(v2).skip(4)) && seq_perm(simd_seq(v2).skip(4), simd_seq(v1).skip(4))
    panics if false
{
    let m2 = Mask::<8>::from_array([false, false, true, true, false, false, true, true]);
    let s2 = swizzle(v1, [2, 3, 0, 1, 6, 7, 4, 5]);
    let v2 = m2.choose(v1.max(s2), v1.min(s2));
    simd_seq_props(v1);
    simd_seq_props(v2);
    bitonic_clean4_s2(simd_seq(v1).take(4), simd_seq(v2).take(4));
    bitonic_clean4_s2(simd_seq(v1).skip(4), simd_seq(v2).skip(4));
    return v2;
}

@always_inline
const fn simd_clean_v8_tail<K: SimdMax>(v1: Simd<K, 8>) Simd<K, 8>
    requires seq_bitonic_up_to(simd_seq(v1).take(4), 4)
    requires seq_bitonic_up_to(simd_seq(v1).skip(4), 4)
    ensures |r| seq_sorted(simd_seq(r).take(4)) && seq_perm(simd_seq(r).take(4), simd_seq(v1).take(4))
    ensures |r| seq_sorted(simd_seq(r).skip(4)) && seq_perm(simd_seq(r).skip(4), simd_seq(v1).skip(4))
    panics if false
{
    let v2 = simd_clean_v8_s2(v1);
    let r = simd_sort_v8_p1a(v2);
    simd_seq_props(v1);
    simd_seq_props(v2);
    simd_seq_props(r);
    perm_trans_cf(simd_seq(r).take(4), simd_seq(v2).take(4), simd_seq(v1).take(4));
    perm_trans_cf(simd_seq(r).skip(4), simd_seq(v2).skip(4), simd_seq(v1).skip(4));
    return r;
}

@always_inline
const fn simd_clean_v8<K: SimdMax>(v: Simd<K, 8>) Simd<K, 8>
    requires seq_bitonic_up_to(simd_seq(v), 8)
    ensures |r| seq_perm(simd_seq(r), simd_seq(v)) && seq_sorted(simd_seq(r))
    panics if false
{
    let v1 = simd_clean_v8_s1(v);
    let r = simd_clean_v8_tail(v1);
    assert seq_perm(simd_seq(r), simd_seq(v)) && seq_sorted(simd_seq(r)) by {
        simd_seq_props(v);
        simd_seq_props(v1);
        simd_seq_props(r);
        let a = simd_seq(v).take(4);
        let b = simd_seq(v).skip(4);
        let lo = simd_seq(v1).take(4);
        let hi = simd_seq(v1).skip(4);
        let r_lo = simd_seq(r).take(4);
        let r_hi = simd_seq(r).skip(4);
        bitonic_combine_cleaned(a, b, lo, hi, r_lo, r_hi);
        assert simd_seq(r) == r_lo.concat(r_hi) by {};
        assert simd_seq(v) == a.concat(b) by {};
        seq_eq_sorted_perm(simd_seq(r), r_lo.concat(r_hi), simd_seq(v), a.concat(b));
    };
    return r;
}

@always_inline
const fn simd_sort_v8_p1a<K: SimdMax>(v: Simd<K, 8>) Simd<K, 8>
    ensures |v1| !K::less(&simd_seq(v1)[1], &simd_seq(v1)[0]) && !K::less(&simd_seq(v1)[3], &simd_seq(v1)[2])
    ensures |v1| !K::less(&simd_seq(v1)[5], &simd_seq(v1)[4]) && !K::less(&simd_seq(v1)[7], &simd_seq(v1)[6])
    ensures |v1| seq_perm(simd_seq(v1).take(4), simd_seq(v).take(4))
    ensures |v1| seq_perm(simd_seq(v1).skip(4), simd_seq(v).skip(4))
    ensures |v1| seq_half_part4(simd_seq(v).take(4)) ==> seq_sorted(simd_seq(v1).take(4))
    ensures |v1| seq_half_part4(simd_seq(v).skip(4)) ==> seq_sorted(simd_seq(v1).skip(4))
    panics if false
{
    let m1 = Mask::<8>::from_array([false, true, false, true, false, true, false, true]);
    let s1 = swizzle(v, [1, 0, 3, 2, 5, 4, 7, 6]);
    let v1 = m1.choose(v.max(s1), v.min(s1));
    simd_seq_props(v);
    simd_seq_props(v1);
    bitonic_sort4_stage1(simd_seq(v).take(4), simd_seq(v1).take(4));
    bitonic_sort4_stage1(simd_seq(v).skip(4), simd_seq(v1).skip(4));
    return v1;
}

@always_inline
const fn simd_sort_v8_p1b_s2<K: SimdMax>(v1: Simd<K, 8>) Simd<K, 8>
    requires !K::less(&simd_seq(v1)[1], &simd_seq(v1)[0]) && !K::less(&simd_seq(v1)[3], &simd_seq(v1)[2])
    requires !K::less(&simd_seq(v1)[5], &simd_seq(v1)[4]) && !K::less(&simd_seq(v1)[7], &simd_seq(v1)[6])
    ensures |v2| seq_half_part4(simd_seq(v2).take(4)) && seq_perm(simd_seq(v2).take(4), simd_seq(v1).take(4))
    ensures |v2| seq_half_part4(simd_seq(v2).skip(4)) && seq_perm(simd_seq(v2).skip(4), simd_seq(v1).skip(4))
    panics if false
{
    let m2 = Mask::<8>::from_array([false, false, true, true, false, false, true, true]);
    let s2 = swizzle(v1, [3, 2, 1, 0, 7, 6, 5, 4]);
    let v2 = m2.choose(v1.max(s2), v1.min(s2));
    simd_seq_props(v1);
    simd_seq_props(v2);
    bitonic_sort4_s2(simd_seq(v1).take(4), simd_seq(v2).take(4));
    bitonic_sort4_s2(simd_seq(v1).skip(4), simd_seq(v2).skip(4));
    return v2;
}

@always_inline
const fn simd_sort_v8_p1b<K: SimdMax>(v1: Simd<K, 8>) Simd<K, 8>
    requires !K::less(&simd_seq(v1)[1], &simd_seq(v1)[0]) && !K::less(&simd_seq(v1)[3], &simd_seq(v1)[2])
    requires !K::less(&simd_seq(v1)[5], &simd_seq(v1)[4]) && !K::less(&simd_seq(v1)[7], &simd_seq(v1)[6])
    ensures |r| seq_sorted(simd_seq(r).take(4)) && seq_sorted(simd_seq(r).skip(4))
    ensures |r| seq_perm(simd_seq(r).take(4), simd_seq(v1).take(4))
    ensures |r| seq_perm(simd_seq(r).skip(4), simd_seq(v1).skip(4))
    panics if false
{
    let v2 = simd_sort_v8_p1b_s2(v1);
    let v3 = simd_sort_v8_p1a(v2);
    simd_seq_props(v1);
    simd_seq_props(v2);
    simd_seq_props(v3);
    perm_trans_cf(simd_seq(v3).take(4), simd_seq(v2).take(4), simd_seq(v1).take(4));
    perm_trans_cf(simd_seq(v3).skip(4), simd_seq(v2).skip(4), simd_seq(v1).skip(4));
    return v3;
}

@always_inline
const fn simd_sort_v8_p1<K: SimdMax>(v: Simd<K, 8>) Simd<K, 8>
    ensures |r| seq_sorted(simd_seq(r).take(4)) && seq_sorted(simd_seq(r).skip(4))
    ensures |r| seq_perm(simd_seq(r).take(4), simd_seq(v).take(4))
    ensures |r| seq_perm(simd_seq(r).skip(4), simd_seq(v).skip(4))
    panics if false
{
    let v1 = simd_sort_v8_p1a(v);
    let v3 = simd_sort_v8_p1b(v1);
    simd_seq_props(v);
    simd_seq_props(v1);
    simd_seq_props(v3);
    perm_trans_cf(simd_seq(v3).take(4), simd_seq(v1).take(4), simd_seq(v).take(4));
    perm_trans_cf(simd_seq(v3).skip(4), simd_seq(v1).skip(4), simd_seq(v).skip(4));
    return v3;
}

lemma seq_all_ge_rev<K: Ord>(lo: Seq<K>, hi_rev: Seq<K>, hi_sw: Seq<K>)
    requires lo.len() == hi_rev.len() && seq_is_rev(hi_sw, hi_rev)
    requires forall i in 0..lo.len() as int { forall j in 0..hi_rev.len() as int { !K::less(&hi_rev[j], &lo[i]) } }
    ensures forall i in 0..lo.len() as int { forall j in 0..hi_sw.len() as int { !K::less(&hi_sw[j], &lo[i]) } }
{
    let n = lo.len() as int;
    let mut ii: int = 0;
    while ii < n
        invariant 0 <= ii && ii <= n
        invariant forall p in 0..ii { forall q in 0..n { !K::less(&hi_sw[q], &lo[p]) } }
        decreases n - ii
    {
        let mut jj: int = 0;
        while jj < n
            invariant 0 <= jj && jj <= n
            invariant forall q in 0..jj { !K::less(&hi_sw[q], &lo[ii]) }
            decreases n - jj
        {
            assert hi_sw[jj] == hi_rev[n - 1 - jj] by {};
            jj += 1;
        }
        ii += 1;
    }
}

lemma bitonic_rev_cx_half<K: SimdMax>(a: Seq<K>, b: Seq<K>, rb: Seq<K>, lo: Seq<K>, hi_rev: Seq<K>, hi_sw: Seq<K>)
    requires a.len() == b.len() && a.len() > 0
    requires seq_sorted(a) && seq_sorted(b)
    requires seq_is_rev(rb, b)
    requires seq_cx_pair(a, rb, lo, hi_rev)
    requires seq_is_rev(hi_sw, hi_rev)
    ensures seq_bitonic_up_to(lo, lo.len())
    ensures seq_bitonic_up_to(hi_sw, hi_sw.len())
    ensures seq_perm(lo.concat(hi_sw), a.concat(b))
    ensures forall i in 0..lo.len() as int { forall j in 0..hi_sw.len() as int { !K::less(&hi_sw[j], &lo[i]) } }
{
    seq_rev_perm(rb, b);
    seq_perm_refl(a);
    seq_perm_concat(a, rb, a, b);
    bitonic_up_to_from_sorted_rev(a, b, rb);
    bitonic_half_clean_up_to(a, rb, lo, hi_rev);
    seq_bitonic_up_to_rev(hi_sw, hi_rev);
    seq_rev_perm(hi_sw, hi_rev);
    seq_perm_refl(lo);
    seq_perm_concat(lo, hi_sw, lo, hi_rev);
    perm_trans_cf(lo.concat(hi_sw), lo.concat(hi_rev), a.concat(rb));
    perm_trans_cf(lo.concat(hi_sw), a.concat(rb), a.concat(b));
    seq_all_ge_rev(lo, hi_rev, hi_sw);
}

@always_inline
const fn simd_sort_v8_p2<K: SimdMax>(v3: Simd<K, 8>) Simd<K, 8>
    requires seq_sorted(simd_seq(v3).take(4)) && seq_sorted(simd_seq(v3).skip(4))
    ensures |v4| seq_bitonic_up_to(simd_seq(v4).take(4), 4)
    ensures |v4| seq_bitonic_up_to(simd_seq(v4).skip(4), 4)
    ensures |v4| seq_perm(
        simd_seq(v4).take(4).concat(simd_seq(v4).skip(4)),
        simd_seq(v3).take(4).concat(simd_seq(v3).skip(4)),
    )
    ensures |v4| forall i in 0..4 as int {
        forall j in 0..4 as int { !K::less(&simd_seq(v4).skip(4)[j], &simd_seq(v4).take(4)[i]) }
    }
    panics if false
{
    let m4 = Mask::<8>::from_array([false, false, false, false, true, true, true, true]);
    let s4 = swizzle(v3, [7, 6, 5, 4, 3, 2, 1, 0]);
    let v4 = m4.choose(v3.max(s4), v3.min(s4));
    simd_seq_props(v3);
    simd_seq_props(v4);
    ghost let a = simd_seq(v3).take(4);
    ghost let b = simd_seq(v3).skip(4);
    ghost let rb = Seq::<K>::empty().push(v3[7]).push(v3[6]).push(v3[5]).push(v3[4]);
    ghost let lo = simd_seq(v4).take(4);
    ghost let hi_rev = Seq::<K>::empty().push(v4[7]).push(v4[6]).push(v4[5]).push(v4[4]);
    ghost let hi_sw = simd_seq(v4).skip(4);
    seq_is_rev_4(rb, b);
    seq_cx_pair_4(a, rb, lo, hi_rev);
    seq_is_rev_4(hi_sw, hi_rev);
    bitonic_rev_cx_half(a, b, rb, lo, hi_rev, hi_sw);
    return v4;
}

@always_inline
const fn simd_sort_v8<K: SimdMax>(v: Simd<K, 8>) Simd<K, 8>
    ensures |r| seq_perm(simd_seq(r), simd_seq(v)) && seq_sorted(simd_seq(r))
    panics if false
{
    let v3 = simd_sort_v8_p1(v);
    let v4 = simd_sort_v8_p2(v3);
    let r = simd_clean_v8_tail(v4);
    assert seq_perm(simd_seq(r), simd_seq(v)) && seq_sorted(simd_seq(r)) by {
        simd_seq_props(v);
        simd_seq_props(v3);
        simd_seq_props(v4);
        simd_seq_props(r);
        let lo = simd_seq(v4).take(4);
        let hi = simd_seq(v4).skip(4);
        let r_lo = simd_seq(r).take(4);
        let r_hi = simd_seq(r).skip(4);
        seq_perm_concat(simd_seq(v3).take(4), simd_seq(v3).skip(4), simd_seq(v).take(4), simd_seq(v).skip(4));
        perm_trans_cf(
            lo.concat(hi),
            simd_seq(v3).take(4).concat(simd_seq(v3).skip(4)),
            simd_seq(v).take(4).concat(simd_seq(v).skip(4)),
        );
        bitonic_combine_cleaned(simd_seq(v).take(4), simd_seq(v).skip(4), lo, hi, r_lo, r_hi);
        assert simd_seq(r) == r_lo.concat(r_hi) by {};
        assert simd_seq(v) == simd_seq(v).take(4).concat(simd_seq(v).skip(4)) by {};
        seq_eq_sorted_perm(simd_seq(r), r_lo.concat(r_hi), simd_seq(v), simd_seq(v).take(4).concat(simd_seq(v).skip(4)));
    };
    return r;
}

// 8-lane `SimdBitonic` lane-reversal and intra-vector bitonic sort primitives.
struct SimdBitonic8 {}

extend<K: SimdMax> SimdBitonic8 as SimdBitonic<K, 8> {
    @always_inline
    pub const fn rev(v: Simd<K, 8>) Simd<K, 8> {
        let r = swizzle(v, [7, 6, 5, 4, 3, 2, 1, 0]);
        simd_rev8(r, v);
        return r;
    }

    @always_inline
    pub const fn clean(v: Simd<K, 8>) Simd<K, 8> {
        return simd_clean_v8(v);
    }
}

@always_inline
const fn simd_store_v8_32<T: SimdMax>(
    v: []mut T,
    lo: usize,
    hi: usize,
    r0: Simd<T, 8>,
    r1: Simd<T, 8>,
    r2: Simd<T, 8>,
    r3: Simd<T, 8>,
)
    requires lo <= hi && hi <= v.len() && hi - lo > 16 && hi - lo <= 32
    ensures v.view().len() == old(v.view()).len()
    ensures v.view().take(lo as int) == old(v.view()).take(lo as int)
    ensures v.view().skip(hi as int) == old(v.view()).skip(hi as int)
    ensures forall q in 0..32 as int {
        q < hi as int - lo as int ==> simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3)))[q] == v.view()[lo as int + q]
    }
    panics if false
{
    ghost let s0 = v.view();
    let n = hi.wrapping_sub(lo);
    simd_store_v8_at(v, lo, r0);
    ghost let s1 = v.view();
    seq_eq_outside_widen(s1, s0, lo as int, lo as int + 8, lo as int, hi as int);
    simd_store_v8_at(v, lo + 8, r1);
    ghost let s2 = v.view();
    seq_eq_outside_widen(s2, s1, lo as int + 8, lo as int + 16, lo as int, hi as int);
    seq_eq_outside_trans(s2, s1, s0, lo as int, hi as int);
    let out: [T; 16] = [
        r2[0],
        r2[1],
        r2[2],
        r2[3],
        r2[4],
        r2[5],
        r2[6],
        r2[7],
        r3[0],
        r3[1],
        r3[2],
        r3[3],
        r3[4],
        r3[5],
        r3[6],
        r3[7],
    ];
    simd_store_tail::<T, 16>(v, lo + 16, hi, out);
    ghost let sf = v.view();
    seq_eq_outside_widen(sf, s2, lo as int + 16, hi as int, lo as int, hi as int);
    seq_eq_outside_trans(sf, s2, s0, lo as int, hi as int);
    seq_take_skip_from_eq_outside(sf, s0, lo as int, hi as int);
    seq_eq_outside_preserve_match(simd_seq(r1), s2, sf, lo as int + 16, hi as int, lo as int + 8, n as int - 8);
    seq_eq_outside_widen(sf, s2, lo as int + 16, hi as int, lo as int + 8, hi as int);
    seq_eq_outside_widen(s2, s1, lo as int + 8, lo as int + 16, lo as int + 8, hi as int);
    seq_eq_outside_trans(sf, s2, s1, lo as int + 8, hi as int);
    seq_eq_outside_preserve_match(simd_seq(r0), s1, sf, lo as int + 8, hi as int, lo as int, n as int);
    simd_v8_direct_match(r2, sf, lo as int + 16, n as int - 16);
    simd_v8_direct_match(r3, sf, lo as int + 24, n as int - 24);
    seq_cat4_direct_match(simd_seq(r0), simd_seq(r1), simd_seq(r2), simd_seq(r3), sf, lo as int, n as int);
}

@always_inline
const fn simd_store_v8_64<T: SimdMax>(
    v: []mut T,
    lo: usize,
    hi: usize,
    r0: Simd<T, 8>,
    r1: Simd<T, 8>,
    r2: Simd<T, 8>,
    r3: Simd<T, 8>,
    r4: Simd<T, 8>,
    r5: Simd<T, 8>,
    r6: Simd<T, 8>,
    r7: Simd<T, 8>,
)
    requires lo <= hi && hi <= v.len() && hi - lo > 32 && hi - lo <= 64
    ensures v.view().len() == old(v.view()).len()
    ensures v.view().take(lo as int) == old(v.view()).take(lo as int)
    ensures v.view().skip(hi as int) == old(v.view()).skip(hi as int)
    ensures forall q in 0..64 as int {
        q < hi as int - lo as int ==> simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3))).concat(
            simd_seq(r4).concat(simd_seq(r5)).concat(simd_seq(r6).concat(simd_seq(r7))),
        )[q] == v.view()[lo as int + q]
    }
    panics if false
{
    ghost let s0 = v.view();
    let n = hi.wrapping_sub(lo);
    simd_store_v8_at(v, lo, r0);
    ghost let s1 = v.view();
    seq_eq_outside_widen(s1, s0, lo as int, lo as int + 8, lo as int, hi as int);
    simd_store_v8_at(v, lo + 8, r1);
    ghost let s2 = v.view();
    seq_eq_outside_widen(s2, s1, lo as int + 8, lo as int + 16, lo as int, hi as int);
    seq_eq_outside_trans(s2, s1, s0, lo as int, hi as int);
    simd_store_v8_at(v, lo + 16, r2);
    ghost let s3 = v.view();
    seq_eq_outside_widen(s3, s2, lo as int + 16, lo as int + 24, lo as int, hi as int);
    seq_eq_outside_trans(s3, s2, s0, lo as int, hi as int);
    simd_store_v8_at(v, lo + 24, r3);
    ghost let s4 = v.view();
    seq_eq_outside_widen(s4, s3, lo as int + 24, lo as int + 32, lo as int, hi as int);
    seq_eq_outside_trans(s4, s3, s0, lo as int, hi as int);
    let out: [T; 32] = [
        r4[0],
        r4[1],
        r4[2],
        r4[3],
        r4[4],
        r4[5],
        r4[6],
        r4[7],
        r5[0],
        r5[1],
        r5[2],
        r5[3],
        r5[4],
        r5[5],
        r5[6],
        r5[7],
        r6[0],
        r6[1],
        r6[2],
        r6[3],
        r6[4],
        r6[5],
        r6[6],
        r6[7],
        r7[0],
        r7[1],
        r7[2],
        r7[3],
        r7[4],
        r7[5],
        r7[6],
        r7[7],
    ];
    simd_store_tail::<T, 32>(v, lo + 32, hi, out);
    ghost let sf = v.view();
    seq_eq_outside_widen(sf, s4, lo as int + 32, hi as int, lo as int, hi as int);
    seq_eq_outside_trans(sf, s4, s0, lo as int, hi as int);
    seq_take_skip_from_eq_outside(sf, s0, lo as int, hi as int);
    seq_eq_outside_preserve_match(simd_seq(r3), s4, sf, lo as int + 32, hi as int, lo as int + 24, n as int - 24);
    seq_eq_outside_widen(sf, s4, lo as int + 32, hi as int, lo as int + 24, hi as int);
    seq_eq_outside_widen(s4, s3, lo as int + 24, lo as int + 32, lo as int + 24, hi as int);
    seq_eq_outside_trans(sf, s4, s3, lo as int + 24, hi as int);
    seq_eq_outside_preserve_match(simd_seq(r2), s3, sf, lo as int + 24, hi as int, lo as int + 16, n as int - 16);
    seq_eq_outside_widen(sf, s3, lo as int + 24, hi as int, lo as int + 16, hi as int);
    seq_eq_outside_widen(s3, s2, lo as int + 16, lo as int + 24, lo as int + 16, hi as int);
    seq_eq_outside_trans(sf, s3, s2, lo as int + 16, hi as int);
    seq_eq_outside_preserve_match(simd_seq(r1), s2, sf, lo as int + 16, hi as int, lo as int + 8, n as int - 8);
    seq_eq_outside_widen(sf, s2, lo as int + 16, hi as int, lo as int + 8, hi as int);
    seq_eq_outside_widen(s2, s1, lo as int + 8, lo as int + 16, lo as int + 8, hi as int);
    seq_eq_outside_trans(sf, s2, s1, lo as int + 8, hi as int);
    seq_eq_outside_preserve_match(simd_seq(r0), s1, sf, lo as int + 8, hi as int, lo as int, n as int);
    simd_v8_direct_match(r4, sf, lo as int + 32, n as int - 32);
    simd_v8_direct_match(r5, sf, lo as int + 40, n as int - 40);
    simd_v8_direct_match(r6, sf, lo as int + 48, n as int - 48);
    simd_v8_direct_match(r7, sf, lo as int + 56, n as int - 56);
    ghost let sr_lo = simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3)));
    ghost let sr_hi = simd_seq(r4).concat(simd_seq(r5)).concat(simd_seq(r6).concat(simd_seq(r7)));
    seq_cat4_direct_match(simd_seq(r0), simd_seq(r1), simd_seq(r2), simd_seq(r3), sf, lo as int, n as int);
    seq_cat4_direct_match(simd_seq(r4), simd_seq(r5), simd_seq(r6), simd_seq(r7), sf, lo as int + 32, n as int - 32);
    seq_cat2_direct_match(sr_lo, sr_hi, sf, lo as int, n as int);
}

const fn simd_sort_small_v8_64<T: SimdMax>(v: []mut T, lo: usize, hi: usize, max_val: T)
    requires lo <= hi && hi <= v.len() && hi - lo > 32 && hi - lo <= 64
    requires max_val == T::max_spec()
    ensures v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures seq_perm(v.view(), old(v.view()))
    ensures seq_sorted_range::<T, OrdLess<T>>(v.view(), lo as int, hi as int)
    panics if false
{
    ghost let s0 = v.view();
    let n = hi.wrapping_sub(lo);
    let a_in0 = simd_load_v8_at(v, lo);
    let a_in1 = simd_load_v8_at(v, lo + 8);
    let a_in2 = simd_load_v8_at(v, lo + 16);
    let a_in3 = simd_load_v8_at(v, lo + 24);
    simd_v8_pad_match(a_in0, n as int, max_val);
    simd_v8_pad_match(a_in1, n as int - 8, max_val);
    simd_v8_pad_match(a_in2, n as int - 16, max_val);
    simd_v8_pad_match(a_in3, n as int - 24, max_val);
    seq_cat4_direct_match(simd_seq(a_in0), simd_seq(a_in1), simd_seq(a_in2), simd_seq(a_in3), s0, lo as int, n as int);
    seq_cat4_pad_match(simd_seq(a_in0), simd_seq(a_in1), simd_seq(a_in2), simd_seq(a_in3), n as int, max_val);
    let sa0 = simd_sort_v8(a_in0);
    let sa1 = simd_sort_v8(a_in1);
    let sa2 = simd_sort_v8(a_in2);
    let sa3 = simd_sort_v8(a_in3);
    let (l0, l1) = simd_merge2::<T, 8, SimdBitonic8>(sa0, sa1);
    let (l2, l3) = simd_merge2::<T, 8, SimdBitonic8>(sa2, sa3);
    let (a0, a1, a2, a3) = simd_merge4::<T, 8, SimdBitonic8>(l0, l1, l2, l3);
    let (b_in0, b_in1, b_in2, b_in3) = simd_load_tail4_v8(v, lo + 32, hi, max_val);
    seq_cat4_direct_match(
        simd_seq(b_in0),
        simd_seq(b_in1),
        simd_seq(b_in2),
        simd_seq(b_in3),
        s0,
        lo as int + 32,
        n as int - 32,
    );
    seq_cat4_pad_match(simd_seq(b_in0), simd_seq(b_in1), simd_seq(b_in2), simd_seq(b_in3), n as int - 32, max_val);
    let sb0 = simd_sort_v8(b_in0);
    let sb1 = simd_sort_v8(b_in1);
    let sb2 = simd_sort_v8(b_in2);
    let sb3 = simd_sort_v8(b_in3);
    let (m0, m1) = simd_merge2::<T, 8, SimdBitonic8>(sb0, sb1);
    let (m2, m3) = simd_merge2::<T, 8, SimdBitonic8>(sb2, sb3);
    let (b0, b1, b2, b3) = simd_merge4::<T, 8, SimdBitonic8>(m0, m1, m2, m3);
    let (r0, r1, r2, r3, r4, r5, r6, r7) = simd_merge8::<T, 8, SimdBitonic8>(a0, a1, a2, a3, b0, b1, b2, b3);
    simd_store_v8_64(v, lo, hi, r0, r1, r2, r3, r4, r5, r6, r7);

    assert seq_eq_outside(v.view(), s0, lo as int, hi as int) && seq_perm(v.view(), s0) && seq_sorted_range::<
        T,
        OrdLess<T>
    >(v.view(), lo as int, hi as int) by {
        simd_seq_props(r0);
        simd_seq_props(r1);
        simd_seq_props(r2);
        simd_seq_props(r3);
        simd_seq_props(r4);
        simd_seq_props(r5);
        simd_seq_props(r6);
        simd_seq_props(r7);
        let sa_in01 = simd_seq(a_in0).concat(simd_seq(a_in1));
        let sa_in23 = simd_seq(a_in2).concat(simd_seq(a_in3));
        let sb_in01 = simd_seq(b_in0).concat(simd_seq(b_in1));
        let sb_in23 = simd_seq(b_in2).concat(simd_seq(b_in3));
        let sa_in = sa_in01.concat(sa_in23);
        let sb_in = sb_in01.concat(sb_in23);
        let padded = sa_in.concat(sb_in);
        let sa = simd_seq(a0).concat(simd_seq(a1)).concat(simd_seq(a2).concat(simd_seq(a3)));
        let sb = simd_seq(b0).concat(simd_seq(b1)).concat(simd_seq(b2).concat(simd_seq(b3)));
        let sl01 = simd_seq(l0).concat(simd_seq(l1));
        let sl23 = simd_seq(l2).concat(simd_seq(l3));
        let sm01 = simd_seq(m0).concat(simd_seq(m1));
        let sm23 = simd_seq(m2).concat(simd_seq(m3));
        let sr_lo = simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3)));
        let sr_hi = simd_seq(r4).concat(simd_seq(r5)).concat(simd_seq(r6).concat(simd_seq(r7)));
        let sorted_k = sr_lo.concat(sr_hi);
        seq_perm_concat(simd_seq(sa0), simd_seq(sa1), simd_seq(a_in0), simd_seq(a_in1));
        perm_trans_cf(sl01, simd_seq(sa0).concat(simd_seq(sa1)), sa_in01);
        seq_perm_concat(simd_seq(sa2), simd_seq(sa3), simd_seq(a_in2), simd_seq(a_in3));
        perm_trans_cf(sl23, simd_seq(sa2).concat(simd_seq(sa3)), sa_in23);
        seq_perm_concat(sl01, sl23, sa_in01, sa_in23);
        perm_trans_cf(sa, sl01.concat(sl23), sa_in);
        seq_perm_concat(simd_seq(sb0), simd_seq(sb1), simd_seq(b_in0), simd_seq(b_in1));
        perm_trans_cf(sm01, simd_seq(sb0).concat(simd_seq(sb1)), sb_in01);
        seq_perm_concat(simd_seq(sb2), simd_seq(sb3), simd_seq(b_in2), simd_seq(b_in3));
        perm_trans_cf(sm23, simd_seq(sb2).concat(simd_seq(sb3)), sb_in23);
        seq_perm_concat(sm01, sm23, sb_in01, sb_in23);
        perm_trans_cf(sb, sm01.concat(sm23), sb_in);
        seq_perm_concat(sa, sb, sa_in, sb_in);
        perm_trans_cf(sorted_k, sa.concat(sb), padded);
        seq_cat2_direct_match(sa_in, sb_in, s0, lo as int, n as int);
        seq_cat2_pad_match(sa_in, sb_in, n as int, max_val);
        simd_sort_finish_padded_direct(s0, v.view(), lo as int, hi as int, padded, sorted_k, max_val);
    };
}

const fn simd_sort_small_v8_32<T: SimdMax>(v: []mut T, lo: usize, hi: usize, max_val: T)
    requires lo <= hi && hi <= v.len() && hi - lo > 16 && hi - lo <= 32
    requires max_val == T::max_spec()
    ensures v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures seq_perm(v.view(), old(v.view()))
    ensures seq_sorted_range::<T, OrdLess<T>>(v.view(), lo as int, hi as int)
    panics if false
{
    ghost let s0 = v.view();
    let n = hi.wrapping_sub(lo);
    let a_in0 = simd_load_v8_at(v, lo);
    let a_in1 = simd_load_v8_at(v, lo + 8);
    simd_v8_pad_match(a_in0, n as int, max_val);
    simd_v8_pad_match(a_in1, n as int - 8, max_val);
    let sa0 = simd_sort_v8(a_in0);
    let sa1 = simd_sort_v8(a_in1);
    let (a0, a1) = simd_merge2::<T, 8, SimdBitonic8>(sa0, sa1);
    let (b_in0, b_in1) = simd_load_tail2_v8(v, lo + 16, hi, max_val);
    seq_cat4_direct_match(simd_seq(a_in0), simd_seq(a_in1), simd_seq(b_in0), simd_seq(b_in1), s0, lo as int, n as int);
    seq_cat4_pad_match(simd_seq(a_in0), simd_seq(a_in1), simd_seq(b_in0), simd_seq(b_in1), n as int, max_val);
    let sb0 = simd_sort_v8(b_in0);
    let sb1 = simd_sort_v8(b_in1);
    let (b0, b1) = simd_merge2::<T, 8, SimdBitonic8>(sb0, sb1);
    let (r0, r1, r2, r3) = simd_merge4::<T, 8, SimdBitonic8>(a0, a1, b0, b1);
    simd_store_v8_32(v, lo, hi, r0, r1, r2, r3);

    assert seq_eq_outside(v.view(), s0, lo as int, hi as int) && seq_perm(v.view(), s0) && seq_sorted_range::<
        T,
        OrdLess<T>
    >(v.view(), lo as int, hi as int) by {
        simd_seq_props(r0);
        simd_seq_props(r1);
        simd_seq_props(r2);
        simd_seq_props(r3);
        let sa_in = simd_seq(a_in0).concat(simd_seq(a_in1));
        let sb_in = simd_seq(b_in0).concat(simd_seq(b_in1));
        let padded = sa_in.concat(sb_in);
        let sorted_k = simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3)));
        seq_perm_concat(simd_seq(sa0), simd_seq(sa1), simd_seq(a_in0), simd_seq(a_in1));
        perm_trans_cf(simd_seq(a0).concat(simd_seq(a1)), simd_seq(sa0).concat(simd_seq(sa1)), sa_in);
        seq_perm_concat(simd_seq(sb0), simd_seq(sb1), simd_seq(b_in0), simd_seq(b_in1));
        perm_trans_cf(simd_seq(b0).concat(simd_seq(b1)), simd_seq(sb0).concat(simd_seq(sb1)), sb_in);
        seq_perm_concat(simd_seq(a0).concat(simd_seq(a1)), simd_seq(b0).concat(simd_seq(b1)), sa_in, sb_in);
        perm_trans_cf(sorted_k, simd_seq(a0).concat(simd_seq(a1)).concat(simd_seq(b0).concat(simd_seq(b1))), padded);
        simd_sort_finish_padded_direct(s0, v.view(), lo as int, hi as int, padded, sorted_k, max_val);
    };
}

const fn simd_sort_small_v8_16<T: SimdMax>(v: []mut T, lo: usize, hi: usize, max_val: T)
    requires lo <= hi && hi <= v.len() && hi - lo > 8 && hi - lo <= 16
    requires max_val == T::max_spec()
    ensures v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures seq_perm(v.view(), old(v.view()))
    ensures seq_sorted_range::<T, OrdLess<T>>(v.view(), lo as int, hi as int)
    panics if false
{
    ghost let s0 = v.view();
    let n = hi.wrapping_sub(lo);
    let v0_in = simd_load_v8_at(v, lo);
    let v0 = simd_sort_v8(v0_in);
    let v1_in = simd_load_tail_v8(v, lo + 8, hi, max_val);
    let v1 = simd_sort_v8(v1_in);
    let (r0, r1) = simd_merge2::<T, 8, SimdBitonic8>(v0, v1);
    simd_store_v8_at(v, lo, r0);
    ghost let s1 = v.view();
    seq_eq_outside_widen(s1, s0, lo as int, lo as int + 8, lo as int, hi as int);
    simd_store_tail::<T, 8>(v, lo + 8, hi, r1.to_array());
    ghost let sf = v.view();
    seq_eq_outside_widen(sf, s1, lo as int + 8, hi as int, lo as int, hi as int);
    seq_eq_outside_trans(sf, s1, s0, lo as int, hi as int);
    seq_take_skip_from_eq_outside(sf, s0, lo as int, hi as int);
    seq_eq_outside_preserve_match(simd_seq(r0), s1, sf, lo as int + 8, hi as int, lo as int, n as int);

    assert seq_eq_outside(sf, s0, lo as int, hi as int) && seq_perm(sf, s0) && seq_sorted_range::<T, OrdLess<T>>(
        sf,
        lo as int,
        hi as int,
    ) by {
        simd_v8_pad_match(v0_in, n as int, max_val);
        simd_v8_direct_match(r1, sf, lo as int + 8, n as int - 8);
        let padded = simd_seq(v0_in).concat(simd_seq(v1_in));
        let sorted_k = simd_seq(r0).concat(simd_seq(r1));
        seq_perm_concat(simd_seq(v0), simd_seq(v1), simd_seq(v0_in), simd_seq(v1_in));
        perm_trans_cf(sorted_k, simd_seq(v0).concat(simd_seq(v1)), padded);
        seq_cat2_direct_match(simd_seq(v0_in), simd_seq(v1_in), s0, lo as int, n as int);
        seq_cat2_pad_match(simd_seq(v0_in), simd_seq(v1_in), n as int, max_val);
        seq_cat2_direct_match(simd_seq(r0), simd_seq(r1), sf, lo as int, n as int);
        simd_sort_finish_padded_direct(s0, sf, lo as int, hi as int, padded, sorted_k, max_val);
    };
}

const fn simd_sort_small_v8<T: SimdMax>(v: []mut T, lo: usize, hi: usize, max_val: T)
    requires lo <= hi && hi <= v.len() && hi - lo <= 64
    requires max_val == T::max_spec()
    ensures v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures seq_perm(v.view(), old(v.view()))
    ensures seq_sorted_range::<T, OrdLess<T>>(v.view(), lo as int, hi as int)
    panics if false
{
    ghost let s0 = v.view();
    seq_perm_refl(s0);
    seq_eq_outside_refl(s0, lo as int, hi as int);
    let n = hi.wrapping_sub(lo);
    if n < 2 {
        seq_sorted_range_from_adj::<T>(s0, lo as int, hi as int);
        return;
    }
    if n == 2 {
        let a = unsafe v.ptr[lo];
        let b = unsafe v.ptr[lo + 1];
        if a > b {
            unsafe v.ptr[lo] = b;
            unsafe v.ptr[lo + 1] = a;
            assert v.view() == s0.update(lo as int, b).update(lo as int + 1, a) by {};
            seq_perm_swap(s0, lo as int, lo as int + 1);
            seq_eq_outside_from_take_skip(v.view(), s0, lo as int, hi as int);
            assert !T::less(&a, &b) by {
                T::less_irrefl(&a);
                if T::less(&a, &b) {
                    T::less_trans(&a, &b, &a);
                }
            };
        }
        seq_sorted_range_from_adj::<T>(v.view(), lo as int, hi as int);
        return;
    }
    if n <= 8 {
        let v_in = simd_load_tail_v8(v, lo, hi, max_val);
        let r = simd_sort_v8(v_in);
        simd_store_tail::<T, 8>(v, lo, hi, r.to_array());
        seq_take_skip_from_eq_outside(v.view(), s0, lo as int, hi as int);

        assert seq_eq_outside(v.view(), s0, lo as int, hi as int) && seq_perm(v.view(), s0) && seq_sorted_range::<
            T,
            OrdLess<T>
        >(v.view(), lo as int, hi as int) by {
            simd_v8_direct_match(r, v.view(), lo as int, n as int);
            simd_sort_finish_padded_direct(s0, v.view(), lo as int, hi as int, simd_seq(v_in), simd_seq(r), max_val);
        };
        return;
    }
    if n <= 16 {
        simd_sort_small_v8_16(v, lo, hi, max_val);
        return;
    }
    if n <= 32 {
        simd_sort_small_v8_32(v, lo, hi, max_val);
        return;
    }
    simd_sort_small_v8_64(v, lo, hi, max_val);
}

lemma seq_is_rev_8<K>(r: Seq<K>, s: Seq<K>)
    requires r.len() == 8 && s.len() == 8
    requires r[0] == s[7] && r[1] == s[6] && r[2] == s[5] && r[3] == s[4] && r[4] == s[3] && r[5] == s[2] && r[6] == s[1] && r[7] == s[0]
    ensures seq_is_rev(r, s)
{
    let mut k: int = 0;
    while k < 8
        invariant 0 <= k && k <= 8
        invariant forall q in 0..k { r[q] == s[7 - q] }
        decreases 8 - k
    {
        if k == 0 {
            assert r[0] == s[7] by {};
        } else if k == 1 {
            assert r[1] == s[6] by {};
        } else if k == 2 {
            assert r[2] == s[5] by {};
        } else if k == 3 {
            assert r[3] == s[4] by {};
        } else if k == 4 {
            assert r[4] == s[3] by {};
        } else if k == 5 {
            assert r[5] == s[2] by {};
        } else if k == 6 {
            assert r[6] == s[1] by {};
        } else {
            assert r[7] == s[0] by {};
        }
        k += 1;
    }
}

lemma seq_cx_pair_8<K: SimdMax>(a: Seq<K>, b: Seq<K>, lo: Seq<K>, hi: Seq<K>)
    requires a.len() == 8 && b.len() == 8 && lo.len() == 8 && hi.len() == 8
    requires lo[0] == if K::less(&a[0], &b[0]) {
        a[0]
    } else {
        b[0]
    }
    requires hi[0] == if K::less(&b[0], &a[0]) {
        a[0]
    } else {
        b[0]
    }
    requires lo[1] == if K::less(&a[1], &b[1]) {
        a[1]
    } else {
        b[1]
    }
    requires hi[1] == if K::less(&b[1], &a[1]) {
        a[1]
    } else {
        b[1]
    }
    requires lo[2] == if K::less(&a[2], &b[2]) {
        a[2]
    } else {
        b[2]
    }
    requires hi[2] == if K::less(&b[2], &a[2]) {
        a[2]
    } else {
        b[2]
    }
    requires lo[3] == if K::less(&a[3], &b[3]) {
        a[3]
    } else {
        b[3]
    }
    requires hi[3] == if K::less(&b[3], &a[3]) {
        a[3]
    } else {
        b[3]
    }
    requires lo[4] == if K::less(&a[4], &b[4]) {
        a[4]
    } else {
        b[4]
    }
    requires hi[4] == if K::less(&b[4], &a[4]) {
        a[4]
    } else {
        b[4]
    }
    requires lo[5] == if K::less(&a[5], &b[5]) {
        a[5]
    } else {
        b[5]
    }
    requires hi[5] == if K::less(&b[5], &a[5]) {
        a[5]
    } else {
        b[5]
    }
    requires lo[6] == if K::less(&a[6], &b[6]) {
        a[6]
    } else {
        b[6]
    }
    requires hi[6] == if K::less(&b[6], &a[6]) {
        a[6]
    } else {
        b[6]
    }
    requires lo[7] == if K::less(&a[7], &b[7]) {
        a[7]
    } else {
        b[7]
    }
    requires hi[7] == if K::less(&b[7], &a[7]) {
        a[7]
    } else {
        b[7]
    }
    ensures seq_cx_pair(a, b, lo, hi)
{
    seq_cx_pair_4(a.take(4), b.take(4), lo.take(4), hi.take(4));
    seq_cx_pair_4(a.skip(4), b.skip(4), lo.skip(4), hi.skip(4));
    seq_cx_pair_concat(a.take(4), a.skip(4), b.take(4), b.skip(4), lo.take(4), lo.skip(4), hi.take(4), hi.skip(4));
    let mut k: int = 0;
    while k < 8
        invariant 0 <= k && k <= 8
        invariant forall q in 0..k {
            lo[q] == a[q] && hi[q] == b[q] && !K::less(&b[q], &a[q]) || lo[q] == b[q] && hi[q] == a[q] && !K::less(
                &a[q],
                &b[q],
            )
        }
        decreases 8 - k
    {
        if k < 4 {
            assert a.take(4)[k] == a[k] && b.take(4)[k] == b[k] && lo.take(4)[k] == lo[k] && hi.take(4)[k] == hi[k] by {};
        } else {
            assert a.skip(4)[k - 4] == a[k] && b.skip(4)[k - 4] == b[k] && lo.skip(4)[k - 4] == lo[k] && hi.skip(4)[k - 4] == hi[k] by {};
        }
        k += 1;
    }
}

lemma simd_rev16<K: SimdElement>(br: Simd<K, 16>, b: Simd<K, 16>)
    requires br[0] == b[15] && br[1] == b[14] && br[2] == b[13] && br[3] == b[12] && br[4] == b[11] && br[5] == b[10] && br[6] == b[9] && br[7] == b[8] && br[8] == b[7] && br[9] == b[6] && br[10] == b[5] && br[11] == b[4] && br[12] == b[3] && br[13] == b[2] && br[14] == b[1] && br[15] == b[0]
    ensures seq_is_rev(simd_seq(br), simd_seq(b))
{
    simd_seq_props(b);
    simd_seq_props(br);
    let sb = simd_seq(b);
    let sbr = simd_seq(br);
    let mut k: int = 0;
    while k < 16
        invariant 0 <= k && k <= 16
        invariant forall q in 0..k { sbr[q] == sb[15 - q] }
        decreases 16 - k
    {
        if k == 0 {
            assert sbr[0] == sb[15] by {};
        } else if k == 1 {
            assert sbr[1] == sb[14] by {};
        } else if k == 2 {
            assert sbr[2] == sb[13] by {};
        } else if k == 3 {
            assert sbr[3] == sb[12] by {};
        } else if k == 4 {
            assert sbr[4] == sb[11] by {};
        } else if k == 5 {
            assert sbr[5] == sb[10] by {};
        } else if k == 6 {
            assert sbr[6] == sb[9] by {};
        } else if k == 7 {
            assert sbr[7] == sb[8] by {};
        } else if k == 8 {
            assert sbr[8] == sb[7] by {};
        } else if k == 9 {
            assert sbr[9] == sb[6] by {};
        } else if k == 10 {
            assert sbr[10] == sb[5] by {};
        } else if k == 11 {
            assert sbr[11] == sb[4] by {};
        } else if k == 12 {
            assert sbr[12] == sb[3] by {};
        } else if k == 13 {
            assert sbr[13] == sb[2] by {};
        } else if k == 14 {
            assert sbr[14] == sb[1] by {};
        } else {
            assert sbr[15] == sb[0] by {};
        }
        k += 1;
    }
}

lemma simd_v16_direct_match<T: SimdElement>(v: Simd<T, 16>, s: Seq<T>, base: int, lim: int)
    requires 0 <= base && base + lim <= s.len()
    requires 0 < lim ==> v[0] == s[base]
    requires 1 < lim ==> v[1] == s[base + 1]
    requires 2 < lim ==> v[2] == s[base + 2]
    requires 3 < lim ==> v[3] == s[base + 3]
    requires 4 < lim ==> v[4] == s[base + 4]
    requires 5 < lim ==> v[5] == s[base + 5]
    requires 6 < lim ==> v[6] == s[base + 6]
    requires 7 < lim ==> v[7] == s[base + 7]
    requires 8 < lim ==> v[8] == s[base + 8]
    requires 9 < lim ==> v[9] == s[base + 9]
    requires 10 < lim ==> v[10] == s[base + 10]
    requires 11 < lim ==> v[11] == s[base + 11]
    requires 12 < lim ==> v[12] == s[base + 12]
    requires 13 < lim ==> v[13] == s[base + 13]
    requires 14 < lim ==> v[14] == s[base + 14]
    requires 15 < lim ==> v[15] == s[base + 15]
    ensures simd_seq(v).len() == 16
    ensures forall q in 0..simd_seq(v).len() { q < lim ==> simd_seq(v)[q] == s[base + q] }
{
    simd_seq_props(v);
    let sv = simd_seq(v);
    let mut k: int = 0;
    while k < 16
        invariant 0 <= k && k <= 16
        invariant forall q in 0..k { q < lim ==> sv[q] == s[base + q] }
        decreases 16 - k
    {
        if k == 0 {
            assert 0 < lim ==> sv[0] == s[base] by {};
        } else if k == 1 {
            assert 1 < lim ==> sv[1] == s[base + 1] by {};
        } else if k == 2 {
            assert 2 < lim ==> sv[2] == s[base + 2] by {};
        } else if k == 3 {
            assert 3 < lim ==> sv[3] == s[base + 3] by {};
        } else if k == 4 {
            assert 4 < lim ==> sv[4] == s[base + 4] by {};
        } else if k == 5 {
            assert 5 < lim ==> sv[5] == s[base + 5] by {};
        } else if k == 6 {
            assert 6 < lim ==> sv[6] == s[base + 6] by {};
        } else if k == 7 {
            assert 7 < lim ==> sv[7] == s[base + 7] by {};
        } else if k == 8 {
            assert 8 < lim ==> sv[8] == s[base + 8] by {};
        } else if k == 9 {
            assert 9 < lim ==> sv[9] == s[base + 9] by {};
        } else if k == 10 {
            assert 10 < lim ==> sv[10] == s[base + 10] by {};
        } else if k == 11 {
            assert 11 < lim ==> sv[11] == s[base + 11] by {};
        } else if k == 12 {
            assert 12 < lim ==> sv[12] == s[base + 12] by {};
        } else if k == 13 {
            assert 13 < lim ==> sv[13] == s[base + 13] by {};
        } else if k == 14 {
            assert 14 < lim ==> sv[14] == s[base + 14] by {};
        } else {
            assert 15 < lim ==> sv[15] == s[base + 15] by {};
        }
        k += 1;
    }
}

lemma simd_v16_pad_match<K: SimdElement>(v: Simd<K, 16>, lim: int, max_k: K)
    requires lim <= 0 ==> v[0] == max_k
    requires lim <= 1 ==> v[1] == max_k
    requires lim <= 2 ==> v[2] == max_k
    requires lim <= 3 ==> v[3] == max_k
    requires lim <= 4 ==> v[4] == max_k
    requires lim <= 5 ==> v[5] == max_k
    requires lim <= 6 ==> v[6] == max_k
    requires lim <= 7 ==> v[7] == max_k
    requires lim <= 8 ==> v[8] == max_k
    requires lim <= 9 ==> v[9] == max_k
    requires lim <= 10 ==> v[10] == max_k
    requires lim <= 11 ==> v[11] == max_k
    requires lim <= 12 ==> v[12] == max_k
    requires lim <= 13 ==> v[13] == max_k
    requires lim <= 14 ==> v[14] == max_k
    requires lim <= 15 ==> v[15] == max_k
    ensures simd_seq(v).len() == 16
    ensures forall q in 0..simd_seq(v).len() { lim <= q ==> simd_seq(v)[q] == max_k }
{
    simd_seq_props(v);
    let sv = simd_seq(v);
    let mut k: int = 0;
    while k < 16
        invariant 0 <= k && k <= 16
        invariant forall q in 0..k { lim <= q ==> sv[q] == max_k }
        decreases 16 - k
    {
        if k == 0 {
            assert lim <= 0 ==> sv[0] == max_k by {};
        } else if k == 1 {
            assert lim <= 1 ==> sv[1] == max_k by {};
        } else if k == 2 {
            assert lim <= 2 ==> sv[2] == max_k by {};
        } else if k == 3 {
            assert lim <= 3 ==> sv[3] == max_k by {};
        } else if k == 4 {
            assert lim <= 4 ==> sv[4] == max_k by {};
        } else if k == 5 {
            assert lim <= 5 ==> sv[5] == max_k by {};
        } else if k == 6 {
            assert lim <= 6 ==> sv[6] == max_k by {};
        } else if k == 7 {
            assert lim <= 7 ==> sv[7] == max_k by {};
        } else if k == 8 {
            assert lim <= 8 ==> sv[8] == max_k by {};
        } else if k == 9 {
            assert lim <= 9 ==> sv[9] == max_k by {};
        } else if k == 10 {
            assert lim <= 10 ==> sv[10] == max_k by {};
        } else if k == 11 {
            assert lim <= 11 ==> sv[11] == max_k by {};
        } else if k == 12 {
            assert lim <= 12 ==> sv[12] == max_k by {};
        } else if k == 13 {
            assert lim <= 13 ==> sv[13] == max_k by {};
        } else if k == 14 {
            assert lim <= 14 ==> sv[14] == max_k by {};
        } else {
            assert lim <= 15 ==> sv[15] == max_k by {};
        }
        k += 1;
    }
}

@always_inline
const fn simd_load_v16_at<T: SimdElement + Copy>(v: []mut T, off: usize) Simd<T, 16>
    requires off <= v.len() && 16 <= v.len() - off
    ensures |r| simd_seq(r).len() == 16
    ensures |r| forall q in 0..16 as int { simd_seq(r)[q] == v.view()[off as int + q] }
    panics if false
{
    let r = unsafe load_unaligned::<T, 16>(v.ptr + off);
    simd_v16_direct_match(r, v.view(), off as int, 16);
    return r;
}

@always_inline
const fn simd_store_v16_at<T: SimdElement + Copy>(v: []mut T, off: usize, t: Simd<T, 16>)
    requires off <= v.len() && 16 <= v.len() - off
    ensures v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), off as int, off as int + 16)
    ensures simd_seq(t).len() == 16
    ensures forall q in 0..16 as int { simd_seq(t)[q] == v.view()[off as int + q] }
    panics if false
{
    ghost let s0 = v.view();
    unsafe store_unaligned(v.ptr + off, t);
    seq_eq_outside_from_take_skip(v.view(), s0, off as int, off as int + 16);
    simd_v16_direct_match(t, v.view(), off as int, 16);
}

@always_inline
const fn simd_load_tail_v16<T: SimdElement + Copy>(v: []mut T, base: usize, hi: usize, max_val: T) Simd<T, 16>
    requires base <= hi && hi <= v.len() && hi - base <= 16
    ensures |r| simd_seq(r).len() == 16
    ensures |r| forall q in 0..16 as int { q < hi as int - base as int ==> simd_seq(r)[q] == v.view()[base as int + q] }
    ensures |r| forall q in 0..16 as int { hi as int - base as int <= q ==> simd_seq(r)[q] == max_val }
    panics if false
{
    let count = hi.wrapping_sub(base);
    let mut buf: [T; 16] = [max_val; 16];
    let mut i: usize = 0;
    while i < count
        invariant 0 <= i && i <= count
        invariant forall q in 0..i as int { buf[q as usize] == v.view()[base as int + q] }
        invariant forall q in i as int..16 { buf[q as usize] == max_val }
        decreases count - i
    {
        buf[i] = unsafe v.ptr[base + i];
        i += 1;
    }
    let r = Simd::<T, 16>::from_array(buf);
    simd_v16_direct_match(r, v.view(), base as int, count as int);
    simd_v16_pad_match(r, count as int, max_val);
    return r;
}

@always_inline
const fn simd_load_tail2_v16<T: SimdElement + Copy>(v: []mut T, base: usize, hi: usize, max_val: T) (
    Simd<T, 16>,
    Simd<T, 16>
)
    requires base <= hi && hi <= v.len() && hi - base <= 32
    ensures |r| simd_seq(r.0).len() == 16 && simd_seq(r.1).len() == 16
    ensures |r| forall q in 0..16 as int {
        q < hi as int - base as int ==> simd_seq(r.0)[q] == v.view()[base as int + q]
    }
    ensures |r| forall q in 0..16 as int { hi as int - base as int <= q ==> simd_seq(r.0)[q] == max_val }
    ensures |r| forall q in 0..16 as int {
        q < hi as int - base as int - 16 ==> simd_seq(r.1)[q] == v.view()[base as int + 16 + q]
    }
    ensures |r| forall q in 0..16 as int { hi as int - base as int - 16 <= q ==> simd_seq(r.1)[q] == max_val }
    panics if false
{
    let count = hi.wrapping_sub(base);
    let mut buf: [T; 32] = [max_val; 32];
    let mut i: usize = 0;
    while i < count
        invariant 0 <= i && i <= count
        invariant forall q in 0..i as int { buf[q as usize] == v.view()[base as int + q] }
        invariant forall q in i as int..32 { buf[q as usize] == max_val }
        decreases count - i
    {
        buf[i] = unsafe v.ptr[base + i];
        i += 1;
    }
    let r0 = Simd::<T, 16>::from_array(
        [
            buf[0],
            buf[1],
            buf[2],
            buf[3],
            buf[4],
            buf[5],
            buf[6],
            buf[7],
            buf[8],
            buf[9],
            buf[10],
            buf[11],
            buf[12],
            buf[13],
            buf[14],
            buf[15],
        ],
    );
    let r1 = Simd::<T, 16>::from_array(
        [
            buf[16],
            buf[17],
            buf[18],
            buf[19],
            buf[20],
            buf[21],
            buf[22],
            buf[23],
            buf[24],
            buf[25],
            buf[26],
            buf[27],
            buf[28],
            buf[29],
            buf[30],
            buf[31],
        ],
    );
    simd_v16_direct_match(r0, v.view(), base as int, count as int);
    simd_v16_direct_match(r1, v.view(), base as int + 16, count as int - 16);
    simd_v16_pad_match(r0, count as int, max_val);
    simd_v16_pad_match(r1, count as int - 16, max_val);
    return (r0, r1);
}

@always_inline
const fn simd_clean_v16_s1<K: SimdMax>(v: Simd<K, 16>) Simd<K, 16>
    requires seq_bitonic_up_to(simd_seq(v), 16)
    ensures |v1| seq_bitonic_up_to(simd_seq(v1).take(8), 8)
    ensures |v1| seq_bitonic_up_to(simd_seq(v1).skip(8), 8)
    ensures |v1| seq_perm(
        simd_seq(v1).take(8).concat(simd_seq(v1).skip(8)),
        simd_seq(v).take(8).concat(simd_seq(v).skip(8)),
    )
    ensures |v1| forall i in 0..8 as int {
        forall j in 0..8 as int { !K::less(&simd_seq(v1).skip(8)[j], &simd_seq(v1).take(8)[i]) }
    }
    panics if false
{
    let m8 = Mask::<16>::from_array(
        [false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true],
    );
    let s8 = swizzle(v, [8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7]);
    let v1 = m8.choose(v.max(s8), v.min(s8));
    simd_seq_props(v);
    simd_seq_props(v1);
    ghost let a = simd_seq(v).take(8);
    ghost let b = simd_seq(v).skip(8);
    ghost let lo = simd_seq(v1).take(8);
    ghost let hi = simd_seq(v1).skip(8);
    assert simd_seq(v) == a.concat(b) by {};
    seq_bitonic_up_to_eq(simd_seq(v), a.concat(b), 16);
    seq_cx_pair_8(a, b, lo, hi);
    bitonic_half_clean_up_to(a, b, lo, hi);
    return v1;
}

lemma bitonic_clean_half<K: SimdMax>(whole: Seq<K>, a: Seq<K>, b: Seq<K>, lo: Seq<K>, hi: Seq<K>)
    requires a.len() == b.len() && a.len() > 0
    requires whole == a.concat(b)
    requires seq_bitonic_up_to(whole, whole.len())
    requires seq_cx_pair(a, b, lo, hi)
    ensures seq_bitonic_up_to(lo, lo.len())
    ensures seq_bitonic_up_to(hi, hi.len())
    ensures seq_perm(lo.concat(hi), whole)
    ensures forall i in 0..lo.len() as int { forall j in 0..hi.len() as int { !K::less(&hi[j], &lo[i]) } }
{
    seq_bitonic_up_to_eq(whole, a.concat(b), whole.len());
    bitonic_half_clean_up_to(a, b, lo, hi);
    seq_eq_sorted_perm_only(lo.concat(hi), whole, a.concat(b));
}

@always_inline
const fn simd_clean_v16_s2<K: SimdMax>(v1: Simd<K, 16>) Simd<K, 16>
    requires seq_bitonic_up_to(simd_seq(v1).take(8), 8)
    requires seq_bitonic_up_to(simd_seq(v1).skip(8), 8)
    ensures |v2| seq_bitonic_up_to(simd_seq(v2).subrange(0, 4), 4)
    ensures |v2| seq_bitonic_up_to(simd_seq(v2).subrange(4, 8), 4)
    ensures |v2| seq_bitonic_up_to(simd_seq(v2).subrange(8, 12), 4)
    ensures |v2| seq_bitonic_up_to(simd_seq(v2).subrange(12, 16), 4)
    ensures |v2| seq_perm(simd_seq(v2).subrange(0, 4).concat(simd_seq(v2).subrange(4, 8)), simd_seq(v1).take(8))
    ensures |v2| seq_perm(simd_seq(v2).subrange(8, 12).concat(simd_seq(v2).subrange(12, 16)), simd_seq(v1).skip(8))
    ensures |v2| forall i in 0..4 as int {
        forall j in 0..4 as int { !K::less(&simd_seq(v2).subrange(4, 8)[j], &simd_seq(v2).subrange(0, 4)[i]) }
    }
    ensures |v2| forall i in 0..4 as int {
        forall j in 0..4 as int { !K::less(&simd_seq(v2).subrange(12, 16)[j], &simd_seq(v2).subrange(8, 12)[i]) }
    }
    panics if false
{
    let m4 = Mask::<16>::from_array(
        [false, false, false, false, true, true, true, true, false, false, false, false, true, true, true, true],
    );
    let s4 = swizzle(v1, [4, 5, 6, 7, 0, 1, 2, 3, 12, 13, 14, 15, 8, 9, 10, 11]);
    let v2 = m4.choose(v1.max(s4), v1.min(s4));
    simd_seq_props(v1);
    simd_seq_props(v2);
    ghost let a0 = simd_seq(v1).subrange(0, 4);
    ghost let b0 = simd_seq(v1).subrange(4, 8);
    ghost let lo0 = simd_seq(v2).subrange(0, 4);
    ghost let hi0 = simd_seq(v2).subrange(4, 8);
    assert simd_seq(v1).take(8) == a0.concat(b0) by {};
    seq_cx_pair_4(a0, b0, lo0, hi0);
    bitonic_clean_half(simd_seq(v1).take(8), a0, b0, lo0, hi0);
    ghost let a1 = simd_seq(v1).subrange(8, 12);
    ghost let b1 = simd_seq(v1).subrange(12, 16);
    ghost let lo1 = simd_seq(v2).subrange(8, 12);
    ghost let hi1 = simd_seq(v2).subrange(12, 16);
    assert simd_seq(v1).skip(8) == a1.concat(b1) by {};
    seq_cx_pair_4(a1, b1, lo1, hi1);
    bitonic_clean_half(simd_seq(v1).skip(8), a1, b1, lo1, hi1);
    return v2;
}

lemma seq_eq_sorted_perm_only<K>(a: Seq<K>, oa: Seq<K>, ob: Seq<K>)
    requires oa == ob
    requires seq_perm(a, ob)
    ensures seq_perm(a, oa)
{
    assert forall i in 0..oa.len() as int { oa[i] == ob[i] } by {};
    let mut k: int = 0;
    while k < a.len() as int
        invariant 0 <= k && k <= a.len() as int
        invariant forall q in 0..k {
            seq_count(a, a[q]) == seq_count(oa, a[q]) && seq_count(a, oa[q]) == seq_count(oa, oa[q])
        }
        decreases a.len() as int - k
    {
        seq_count_eq(oa, ob, a[k]);
        seq_perm_count(a, ob, a[k]);
        seq_count_eq(oa, ob, oa[k]);
        seq_perm_count(a, ob, oa[k]);
        k += 1;
    }
    seq_perm_intro(a, oa);
}

@always_inline
const fn simd_clean_v16_s3<K: SimdMax>(v2: Simd<K, 16>) Simd<K, 16>
    requires seq_bitonic_up_to(simd_seq(v2).subrange(0, 4), 4)
    requires seq_bitonic_up_to(simd_seq(v2).subrange(4, 8), 4)
    requires seq_bitonic_up_to(simd_seq(v2).subrange(8, 12), 4)
    requires seq_bitonic_up_to(simd_seq(v2).subrange(12, 16), 4)
    ensures |v3| seq_half_part4(simd_seq(v3).subrange(0, 4)) && seq_perm(
        simd_seq(v3).subrange(0, 4),
        simd_seq(v2).subrange(0, 4),
    )
    ensures |v3| seq_half_part4(simd_seq(v3).subrange(4, 8)) && seq_perm(
        simd_seq(v3).subrange(4, 8),
        simd_seq(v2).subrange(4, 8),
    )
    ensures |v3| seq_half_part4(simd_seq(v3).subrange(8, 12)) && seq_perm(
        simd_seq(v3).subrange(8, 12),
        simd_seq(v2).subrange(8, 12),
    )
    ensures |v3| seq_half_part4(simd_seq(v3).subrange(12, 16)) && seq_perm(
        simd_seq(v3).subrange(12, 16),
        simd_seq(v2).subrange(12, 16),
    )
    panics if false
{
    let m2 = Mask::<16>::from_array(
        [false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true],
    );
    let s2 = swizzle(v2, [2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9, 14, 15, 12, 13]);
    let v3 = m2.choose(v2.max(s2), v2.min(s2));
    simd_seq_props(v2);
    simd_seq_props(v3);
    bitonic_clean4_s2(simd_seq(v2).subrange(0, 4), simd_seq(v3).subrange(0, 4));
    bitonic_clean4_s2(simd_seq(v2).subrange(4, 8), simd_seq(v3).subrange(4, 8));
    bitonic_clean4_s2(simd_seq(v2).subrange(8, 12), simd_seq(v3).subrange(8, 12));
    bitonic_clean4_s2(simd_seq(v2).subrange(12, 16), simd_seq(v3).subrange(12, 16));
    return v3;
}

@always_inline
const fn simd_clean_v16_tail<K: SimdMax>(v2: Simd<K, 16>) Simd<K, 16>
    requires seq_bitonic_up_to(simd_seq(v2).subrange(0, 4), 4)
    requires seq_bitonic_up_to(simd_seq(v2).subrange(4, 8), 4)
    requires seq_bitonic_up_to(simd_seq(v2).subrange(8, 12), 4)
    requires seq_bitonic_up_to(simd_seq(v2).subrange(12, 16), 4)
    ensures |r| seq_sorted(simd_seq(r).subrange(0, 4)) && seq_perm(
        simd_seq(r).subrange(0, 4),
        simd_seq(v2).subrange(0, 4),
    )
    ensures |r| seq_sorted(simd_seq(r).subrange(4, 8)) && seq_perm(
        simd_seq(r).subrange(4, 8),
        simd_seq(v2).subrange(4, 8),
    )
    ensures |r| seq_sorted(simd_seq(r).subrange(8, 12)) && seq_perm(
        simd_seq(r).subrange(8, 12),
        simd_seq(v2).subrange(8, 12),
    )
    ensures |r| seq_sorted(simd_seq(r).subrange(12, 16)) && seq_perm(
        simd_seq(r).subrange(12, 16),
        simd_seq(v2).subrange(12, 16),
    )
    panics if false
{
    let v3 = simd_clean_v16_s3(v2);
    let r = simd_sort_v16_p1a(v3);
    simd_seq_props(v2);
    simd_seq_props(v3);
    simd_seq_props(r);
    perm_trans_cf(simd_seq(r).subrange(0, 4), simd_seq(v3).subrange(0, 4), simd_seq(v2).subrange(0, 4));
    perm_trans_cf(simd_seq(r).subrange(4, 8), simd_seq(v3).subrange(4, 8), simd_seq(v2).subrange(4, 8));
    perm_trans_cf(simd_seq(r).subrange(8, 12), simd_seq(v3).subrange(8, 12), simd_seq(v2).subrange(8, 12));
    perm_trans_cf(simd_seq(r).subrange(12, 16), simd_seq(v3).subrange(12, 16), simd_seq(v2).subrange(12, 16));
    return r;
}

@always_inline
const fn simd_clean_v16_halves<K: SimdMax>(v1: Simd<K, 16>) Simd<K, 16>
    requires seq_bitonic_up_to(simd_seq(v1).take(8), 8)
    requires seq_bitonic_up_to(simd_seq(v1).skip(8), 8)
    ensures |r| seq_sorted(simd_seq(r).take(8)) && seq_perm(simd_seq(r).take(8), simd_seq(v1).take(8))
    ensures |r| seq_sorted(simd_seq(r).skip(8)) && seq_perm(simd_seq(r).skip(8), simd_seq(v1).skip(8))
    panics if false
{
    let v2 = simd_clean_v16_s2(v1);
    let r = simd_clean_v16_tail(v2);
    assert seq_sorted(simd_seq(r).take(8)) && seq_perm(simd_seq(r).take(8), simd_seq(v1).take(8)) by {
        simd_seq_props(v1);
        simd_seq_props(v2);
        simd_seq_props(r);
        let lo = simd_seq(v2).subrange(0, 4);
        let hi = simd_seq(v2).subrange(4, 8);
        let r0 = simd_seq(r).subrange(0, 4);
        let r1 = simd_seq(r).subrange(4, 8);
        let a0 = simd_seq(v1).subrange(0, 4);
        let a1 = simd_seq(v1).subrange(4, 8);
        assert simd_seq(v1).take(8) == a0.concat(a1) by {};
        seq_eq_sorted_perm_only(lo.concat(hi), a0.concat(a1), simd_seq(v1).take(8));
        bitonic_combine_cleaned(a0, a1, lo, hi, r0, r1);
        assert simd_seq(r).take(8) == r0.concat(r1) by {};
        seq_eq_sorted_perm(simd_seq(r).take(8), r0.concat(r1), simd_seq(v1).take(8), a0.concat(a1));
    };
    assert seq_sorted(simd_seq(r).skip(8)) && seq_perm(simd_seq(r).skip(8), simd_seq(v1).skip(8)) by {
        simd_seq_props(v1);
        simd_seq_props(v2);
        simd_seq_props(r);
        let lo = simd_seq(v2).subrange(8, 12);
        let hi = simd_seq(v2).subrange(12, 16);
        let r0 = simd_seq(r).subrange(8, 12);
        let r1 = simd_seq(r).subrange(12, 16);
        let a0 = simd_seq(v1).subrange(8, 12);
        let a1 = simd_seq(v1).subrange(12, 16);
        assert simd_seq(v1).skip(8) == a0.concat(a1) by {};
        seq_eq_sorted_perm_only(lo.concat(hi), a0.concat(a1), simd_seq(v1).skip(8));
        bitonic_combine_cleaned(a0, a1, lo, hi, r0, r1);
        assert simd_seq(r).skip(8) == r0.concat(r1) by {};
        seq_eq_sorted_perm(simd_seq(r).skip(8), r0.concat(r1), simd_seq(v1).skip(8), a0.concat(a1));
    };
    return r;
}

@always_inline
const fn simd_clean_v16<K: SimdMax>(v: Simd<K, 16>) Simd<K, 16>
    requires seq_bitonic_up_to(simd_seq(v), 16)
    ensures |r| seq_perm(simd_seq(r), simd_seq(v)) && seq_sorted(simd_seq(r))
    panics if false
{
    let v1 = simd_clean_v16_s1(v);
    let r = simd_clean_v16_halves(v1);
    assert seq_perm(simd_seq(r), simd_seq(v)) && seq_sorted(simd_seq(r)) by {
        simd_seq_props(v);
        simd_seq_props(v1);
        simd_seq_props(r);
        let a = simd_seq(v).take(8);
        let b = simd_seq(v).skip(8);
        let lo = simd_seq(v1).take(8);
        let hi = simd_seq(v1).skip(8);
        let r0 = simd_seq(r).take(8);
        let r1 = simd_seq(r).skip(8);
        bitonic_combine_cleaned(a, b, lo, hi, r0, r1);
        assert simd_seq(r) == r0.concat(r1) by {};
        assert simd_seq(v) == a.concat(b) by {};
        seq_eq_sorted_perm(simd_seq(r), r0.concat(r1), simd_seq(v), a.concat(b));
    };
    return r;
}

lemma bitonic_sort4_stage1<K: SimdMax>(v: Seq<K>, a: Seq<K>)
    requires v.len() == 4 && a.len() == 4
    requires a[0] == if K::less(&v[0], &v[1]) {
        v[0]
    } else {
        v[1]
    }
    requires a[1] == if K::less(&v[1], &v[0]) {
        v[0]
    } else {
        v[1]
    }
    requires a[2] == if K::less(&v[2], &v[3]) {
        v[2]
    } else {
        v[3]
    }
    requires a[3] == if K::less(&v[3], &v[2]) {
        v[2]
    } else {
        v[3]
    }
    ensures !K::less(&a[1], &a[0]) && !K::less(&a[3], &a[2])
    ensures seq_perm(a, v)
    ensures seq_half_part4(v) ==> seq_sorted(a)
{
    let p0 = Seq::<K>::empty().push(v[0]).push(v[1]);
    let p1 = Seq::<K>::empty().push(v[2]).push(v[3]);
    let a0 = Seq::<K>::empty().push(a[0]).push(a[1]);
    let a1 = Seq::<K>::empty().push(a[2]).push(a[3]);
    let vv = p0.concat(p1);
    let aa = a0.concat(a1);
    assert v[0] == vv[0] && v[1] == vv[1] && v[2] == vv[2] && v[3] == vv[3] by {};
    assert a[0] == aa[0] && a[1] == aa[1] && a[2] == aa[2] && a[3] == aa[3] by {};
    assert v == vv by {};
    assert a == aa by {};
    cx2_pair_ok(v[0], v[1], a[0], a[1]);
    cx2_pair_ok(v[2], v[3], a[2], a[3]);
    seq_perm_concat(a0, a1, p0, p1);
    seq_eq_sorted_perm_only(aa, v, vv);
    seq_perm_sym(aa, v);
    seq_eq_sorted_perm_only(v, a, aa);
    seq_perm_sym(v, a);
    if seq_half_part4(v) {
        assert !K::less(&a[2], &a[1]) by {};
        let mut k: int = 0;
        while k < 3
            invariant 0 <= k && k <= 3
            invariant forall i in 0..k { !K::less(&a[i + 1], &a[i]) }
            decreases 3 - k
        {
            if k == 0 {
                assert !K::less(&a[1], &a[0]) by {};
            } else if k == 1 {
                assert !K::less(&a[2], &a[1]) by {};
            } else {
                assert !K::less(&a[3], &a[2]) by {};
            }
            k += 1;
        }
    }
}

lemma bitonic_sort4_s2<K: SimdMax>(a: Seq<K>, b: Seq<K>)
    requires a.len() == 4 && b.len() == 4
    requires !K::less(&a[1], &a[0]) && !K::less(&a[3], &a[2])
    requires b[0] == if K::less(&a[0], &a[3]) {
        a[0]
    } else {
        a[3]
    }
    requires b[3] == if K::less(&a[3], &a[0]) {
        a[0]
    } else {
        a[3]
    }
    requires b[1] == if K::less(&a[1], &a[2]) {
        a[1]
    } else {
        a[2]
    }
    requires b[2] == if K::less(&a[2], &a[1]) {
        a[1]
    } else {
        a[2]
    }
    ensures seq_half_part4(b)
    ensures seq_perm(b, a)
{
    let a0 = Seq::<K>::empty().push(a[0]).push(a[1]);
    let a1 = Seq::<K>::empty().push(a[2]).push(a[3]);
    let ra1 = Seq::<K>::empty().push(a[3]).push(a[2]);
    let lo = Seq::<K>::empty().push(b[0]).push(b[1]);
    let hi = Seq::<K>::empty().push(b[3]).push(b[2]);
    let hi_sw = Seq::<K>::empty().push(b[2]).push(b[3]);
    let aa = a0.concat(a1);
    let bb = lo.concat(hi_sw);
    assert a[0] == aa[0] && a[1] == aa[1] && a[2] == aa[2] && a[3] == aa[3] by {};
    assert b[0] == bb[0] && b[1] == bb[1] && b[2] == bb[2] && b[3] == bb[3] by {};
    assert a == aa by {};
    assert b == bb by {};
    assert seq_sorted(a0) && seq_sorted(a1) by {};
    assert seq_is_rev(ra1, a1) by {};
    cx2_pair_ok(a[0], a[3], b[0], b[3]);
    cx2_pair_ok(a[1], a[2], b[1], b[2]);
    assert seq_cx_pair(a0, ra1, lo, hi) by {};
    assert seq_is_rev(hi_sw, hi) by {};
    bitonic_rev_cx_half(a0, a1, ra1, lo, hi, hi_sw);
    seq_eq_sorted_perm_only(bb, a, aa);
    seq_perm_sym(bb, a);
    seq_eq_sorted_perm_only(a, b, bb);
    seq_perm_sym(a, b);
}

@always_inline
const fn simd_sort_v16_p1a<K: SimdMax>(v: Simd<K, 16>) Simd<K, 16>
    ensures |v1| !K::less(&simd_seq(v1)[1], &simd_seq(v1)[0]) && !K::less(&simd_seq(v1)[3], &simd_seq(v1)[2])
    ensures |v1| !K::less(&simd_seq(v1)[5], &simd_seq(v1)[4]) && !K::less(&simd_seq(v1)[7], &simd_seq(v1)[6])
    ensures |v1| !K::less(&simd_seq(v1)[9], &simd_seq(v1)[8]) && !K::less(&simd_seq(v1)[11], &simd_seq(v1)[10])
    ensures |v1| !K::less(&simd_seq(v1)[13], &simd_seq(v1)[12]) && !K::less(&simd_seq(v1)[15], &simd_seq(v1)[14])
    ensures |v1| seq_perm(simd_seq(v1).subrange(0, 4), simd_seq(v).subrange(0, 4))
    ensures |v1| seq_perm(simd_seq(v1).subrange(4, 8), simd_seq(v).subrange(4, 8))
    ensures |v1| seq_perm(simd_seq(v1).subrange(8, 12), simd_seq(v).subrange(8, 12))
    ensures |v1| seq_perm(simd_seq(v1).subrange(12, 16), simd_seq(v).subrange(12, 16))
    ensures |v1| seq_half_part4(simd_seq(v).subrange(0, 4)) ==> seq_sorted(simd_seq(v1).subrange(0, 4))
    ensures |v1| seq_half_part4(simd_seq(v).subrange(4, 8)) ==> seq_sorted(simd_seq(v1).subrange(4, 8))
    ensures |v1| seq_half_part4(simd_seq(v).subrange(8, 12)) ==> seq_sorted(simd_seq(v1).subrange(8, 12))
    ensures |v1| seq_half_part4(simd_seq(v).subrange(12, 16)) ==> seq_sorted(simd_seq(v1).subrange(12, 16))
    panics if false
{
    let m1 = Mask::<16>::from_array(
        [false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true],
    );
    let s1 = swizzle(v, [1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14]);
    let v1 = m1.choose(v.max(s1), v.min(s1));
    simd_seq_props(v);
    simd_seq_props(v1);
    bitonic_sort4_stage1(simd_seq(v).subrange(0, 4), simd_seq(v1).subrange(0, 4));
    bitonic_sort4_stage1(simd_seq(v).subrange(4, 8), simd_seq(v1).subrange(4, 8));
    bitonic_sort4_stage1(simd_seq(v).subrange(8, 12), simd_seq(v1).subrange(8, 12));
    bitonic_sort4_stage1(simd_seq(v).subrange(12, 16), simd_seq(v1).subrange(12, 16));
    return v1;
}

@always_inline
const fn simd_sort_v16_p1b_s2<K: SimdMax>(v1: Simd<K, 16>) Simd<K, 16>
    requires !K::less(&simd_seq(v1)[1], &simd_seq(v1)[0]) && !K::less(&simd_seq(v1)[3], &simd_seq(v1)[2])
    requires !K::less(&simd_seq(v1)[5], &simd_seq(v1)[4]) && !K::less(&simd_seq(v1)[7], &simd_seq(v1)[6])
    requires !K::less(&simd_seq(v1)[9], &simd_seq(v1)[8]) && !K::less(&simd_seq(v1)[11], &simd_seq(v1)[10])
    requires !K::less(&simd_seq(v1)[13], &simd_seq(v1)[12]) && !K::less(&simd_seq(v1)[15], &simd_seq(v1)[14])
    ensures |v2| seq_half_part4(simd_seq(v2).subrange(0, 4)) && seq_perm(
        simd_seq(v2).subrange(0, 4),
        simd_seq(v1).subrange(0, 4),
    )
    ensures |v2| seq_half_part4(simd_seq(v2).subrange(4, 8)) && seq_perm(
        simd_seq(v2).subrange(4, 8),
        simd_seq(v1).subrange(4, 8),
    )
    ensures |v2| seq_half_part4(simd_seq(v2).subrange(8, 12)) && seq_perm(
        simd_seq(v2).subrange(8, 12),
        simd_seq(v1).subrange(8, 12),
    )
    ensures |v2| seq_half_part4(simd_seq(v2).subrange(12, 16)) && seq_perm(
        simd_seq(v2).subrange(12, 16),
        simd_seq(v1).subrange(12, 16),
    )
    panics if false
{
    let m2 = Mask::<16>::from_array(
        [false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true],
    );
    let s2 = swizzle(v1, [3, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8, 15, 14, 13, 12]);
    let v2 = m2.choose(v1.max(s2), v1.min(s2));
    simd_seq_props(v1);
    simd_seq_props(v2);
    bitonic_sort4_s2(simd_seq(v1).subrange(0, 4), simd_seq(v2).subrange(0, 4));
    bitonic_sort4_s2(simd_seq(v1).subrange(4, 8), simd_seq(v2).subrange(4, 8));
    bitonic_sort4_s2(simd_seq(v1).subrange(8, 12), simd_seq(v2).subrange(8, 12));
    bitonic_sort4_s2(simd_seq(v1).subrange(12, 16), simd_seq(v2).subrange(12, 16));
    return v2;
}

@always_inline
const fn simd_sort_v16_p1b<K: SimdMax>(v1: Simd<K, 16>) Simd<K, 16>
    requires !K::less(&simd_seq(v1)[1], &simd_seq(v1)[0]) && !K::less(&simd_seq(v1)[3], &simd_seq(v1)[2])
    requires !K::less(&simd_seq(v1)[5], &simd_seq(v1)[4]) && !K::less(&simd_seq(v1)[7], &simd_seq(v1)[6])
    requires !K::less(&simd_seq(v1)[9], &simd_seq(v1)[8]) && !K::less(&simd_seq(v1)[11], &simd_seq(v1)[10])
    requires !K::less(&simd_seq(v1)[13], &simd_seq(v1)[12]) && !K::less(&simd_seq(v1)[15], &simd_seq(v1)[14])
    ensures |r| seq_sorted(simd_seq(r).subrange(0, 4)) && seq_perm(
        simd_seq(r).subrange(0, 4),
        simd_seq(v1).subrange(0, 4),
    )
    ensures |r| seq_sorted(simd_seq(r).subrange(4, 8)) && seq_perm(
        simd_seq(r).subrange(4, 8),
        simd_seq(v1).subrange(4, 8),
    )
    ensures |r| seq_sorted(simd_seq(r).subrange(8, 12)) && seq_perm(
        simd_seq(r).subrange(8, 12),
        simd_seq(v1).subrange(8, 12),
    )
    ensures |r| seq_sorted(simd_seq(r).subrange(12, 16)) && seq_perm(
        simd_seq(r).subrange(12, 16),
        simd_seq(v1).subrange(12, 16),
    )
    panics if false
{
    let v2 = simd_sort_v16_p1b_s2(v1);
    let v3 = simd_sort_v16_p1a(v2);
    simd_seq_props(v1);
    simd_seq_props(v2);
    simd_seq_props(v3);
    perm_trans_cf(simd_seq(v3).subrange(0, 4), simd_seq(v2).subrange(0, 4), simd_seq(v1).subrange(0, 4));
    perm_trans_cf(simd_seq(v3).subrange(4, 8), simd_seq(v2).subrange(4, 8), simd_seq(v1).subrange(4, 8));
    perm_trans_cf(simd_seq(v3).subrange(8, 12), simd_seq(v2).subrange(8, 12), simd_seq(v1).subrange(8, 12));
    perm_trans_cf(simd_seq(v3).subrange(12, 16), simd_seq(v2).subrange(12, 16), simd_seq(v1).subrange(12, 16));
    return v3;
}

@always_inline
const fn simd_sort_v16_p1<K: SimdMax>(v: Simd<K, 16>) Simd<K, 16>
    ensures |r| seq_sorted(simd_seq(r).subrange(0, 4)) && seq_perm(
        simd_seq(r).subrange(0, 4),
        simd_seq(v).subrange(0, 4),
    )
    ensures |r| seq_sorted(simd_seq(r).subrange(4, 8)) && seq_perm(
        simd_seq(r).subrange(4, 8),
        simd_seq(v).subrange(4, 8),
    )
    ensures |r| seq_sorted(simd_seq(r).subrange(8, 12)) && seq_perm(
        simd_seq(r).subrange(8, 12),
        simd_seq(v).subrange(8, 12),
    )
    ensures |r| seq_sorted(simd_seq(r).subrange(12, 16)) && seq_perm(
        simd_seq(r).subrange(12, 16),
        simd_seq(v).subrange(12, 16),
    )
    panics if false
{
    let v1 = simd_sort_v16_p1a(v);
    let v3 = simd_sort_v16_p1b(v1);
    assert simd_seq(v).len() == 16 && simd_seq(v1).len() == 16 && simd_seq(v3).len() == 16 by {
        simd_seq_props(v);
        simd_seq_props(v1);
        simd_seq_props(v3);
    };

    assert seq_perm(simd_seq(v3).subrange(0, 4), simd_seq(v).subrange(0, 4)) && seq_perm(
        simd_seq(v3).subrange(4, 8),
        simd_seq(v).subrange(4, 8),
    ) && seq_perm(simd_seq(v3).subrange(8, 12), simd_seq(v).subrange(8, 12)) && seq_perm(
        simd_seq(v3).subrange(12, 16),
        simd_seq(v).subrange(12, 16),
    ) by {
        perm_trans_cf(simd_seq(v3).subrange(0, 4), simd_seq(v1).subrange(0, 4), simd_seq(v).subrange(0, 4));
        perm_trans_cf(simd_seq(v3).subrange(4, 8), simd_seq(v1).subrange(4, 8), simd_seq(v).subrange(4, 8));
        perm_trans_cf(simd_seq(v3).subrange(8, 12), simd_seq(v1).subrange(8, 12), simd_seq(v).subrange(8, 12));
        perm_trans_cf(simd_seq(v3).subrange(12, 16), simd_seq(v1).subrange(12, 16), simd_seq(v).subrange(12, 16));
    };
    return v3;
}

@always_inline
const fn simd_sort_v16_p2a<K: SimdMax>(v3: Simd<K, 16>) Simd<K, 16>
    requires seq_sorted(simd_seq(v3).subrange(0, 4))
    requires seq_sorted(simd_seq(v3).subrange(4, 8))
    requires seq_sorted(simd_seq(v3).subrange(8, 12))
    requires seq_sorted(simd_seq(v3).subrange(12, 16))
    ensures |v4| seq_bitonic_up_to(simd_seq(v4).subrange(0, 4), 4)
    ensures |v4| seq_bitonic_up_to(simd_seq(v4).subrange(4, 8), 4)
    ensures |v4| seq_bitonic_up_to(simd_seq(v4).subrange(8, 12), 4)
    ensures |v4| seq_bitonic_up_to(simd_seq(v4).subrange(12, 16), 4)
    ensures |v4| seq_perm(
        simd_seq(v4).subrange(0, 4).concat(simd_seq(v4).subrange(4, 8)),
        simd_seq(v3).subrange(0, 4).concat(simd_seq(v3).subrange(4, 8)),
    )
    ensures |v4| seq_perm(
        simd_seq(v4).subrange(8, 12).concat(simd_seq(v4).subrange(12, 16)),
        simd_seq(v3).subrange(8, 12).concat(simd_seq(v3).subrange(12, 16)),
    )
    ensures |v4| forall i in 0..4 as int {
        forall j in 0..4 as int { !K::less(&simd_seq(v4).subrange(4, 8)[j], &simd_seq(v4).subrange(0, 4)[i]) }
    }
    ensures |v4| forall i in 0..4 as int {
        forall j in 0..4 as int { !K::less(&simd_seq(v4).subrange(12, 16)[j], &simd_seq(v4).subrange(8, 12)[i]) }
    }
    panics if false
{
    let m4 = Mask::<16>::from_array(
        [false, false, false, false, true, true, true, true, false, false, false, false, true, true, true, true],
    );
    let s4 = swizzle(v3, [7, 6, 5, 4, 3, 2, 1, 0, 15, 14, 13, 12, 11, 10, 9, 8]);
    let v4 = m4.choose(v3.max(s4), v3.min(s4));
    simd_seq_props(v3);
    simd_seq_props(v4);
    ghost let a0 = simd_seq(v3).subrange(0, 4);
    ghost let b0 = simd_seq(v3).subrange(4, 8);
    ghost let rb0 = Seq::<K>::empty().push(v3[7]).push(v3[6]).push(v3[5]).push(v3[4]);
    ghost let lo0 = simd_seq(v4).subrange(0, 4);
    ghost let hi_rev0 = Seq::<K>::empty().push(v4[7]).push(v4[6]).push(v4[5]).push(v4[4]);
    ghost let hi_sw0 = simd_seq(v4).subrange(4, 8);
    seq_is_rev_4(rb0, b0);
    seq_cx_pair_4(a0, rb0, lo0, hi_rev0);
    seq_is_rev_4(hi_sw0, hi_rev0);
    bitonic_rev_cx_half(a0, b0, rb0, lo0, hi_rev0, hi_sw0);
    ghost let a1 = simd_seq(v3).subrange(8, 12);
    ghost let b1 = simd_seq(v3).subrange(12, 16);
    ghost let rb1 = Seq::<K>::empty().push(v3[15]).push(v3[14]).push(v3[13]).push(v3[12]);
    ghost let lo1 = simd_seq(v4).subrange(8, 12);
    ghost let hi_rev1 = Seq::<K>::empty().push(v4[15]).push(v4[14]).push(v4[13]).push(v4[12]);
    ghost let hi_sw1 = simd_seq(v4).subrange(12, 16);
    seq_is_rev_4(rb1, b1);
    seq_cx_pair_4(a1, rb1, lo1, hi_rev1);
    seq_is_rev_4(hi_sw1, hi_rev1);
    bitonic_rev_cx_half(a1, b1, rb1, lo1, hi_rev1, hi_sw1);
    return v4;
}

@always_inline
const fn simd_sort_v16_p3a<K: SimdMax>(v6: Simd<K, 16>) Simd<K, 16>
    requires seq_sorted(simd_seq(v6).take(8))
    requires seq_sorted(simd_seq(v6).skip(8))
    ensures |v7| seq_bitonic_up_to(simd_seq(v7).take(8), 8)
    ensures |v7| seq_bitonic_up_to(simd_seq(v7).skip(8), 8)
    ensures |v7| seq_perm(
        simd_seq(v7).take(8).concat(simd_seq(v7).skip(8)),
        simd_seq(v6).take(8).concat(simd_seq(v6).skip(8)),
    )
    ensures |v7| forall i in 0..8 as int {
        forall j in 0..8 as int { !K::less(&simd_seq(v7).skip(8)[j], &simd_seq(v7).take(8)[i]) }
    }
    panics if false
{
    let m8 = Mask::<16>::from_array(
        [false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true],
    );
    let s7 = swizzle(v6, [15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]);
    let v7 = m8.choose(v6.max(s7), v6.min(s7));
    simd_seq_props(v6);
    simd_seq_props(v7);
    ghost let a = simd_seq(v6).take(8);
    ghost let b = simd_seq(v6).skip(8);
    ghost let rb = Seq::<K>::empty().push(v6[15]).push(v6[14]).push(v6[13]).push(v6[12]).push(v6[11]).push(v6[10]).push(
        v6[9],
    ).push(v6[8]);
    ghost let lo = simd_seq(v7).take(8);
    ghost let hi_rev = Seq::<K>::empty().push(v7[15]).push(v7[14]).push(v7[13]).push(v7[12]).push(v7[11]).push(v7[10]).push(
        v7[9],
    ).push(v7[8]);
    ghost let hi_sw = simd_seq(v7).skip(8);
    seq_is_rev_8(rb, b);
    seq_cx_pair_8(a, rb, lo, hi_rev);
    seq_is_rev_8(hi_sw, hi_rev);
    bitonic_rev_cx_half(a, b, rb, lo, hi_rev, hi_sw);
    return v7;
}

@always_inline
const fn simd_sort_v16<K: SimdMax>(v: Simd<K, 16>) Simd<K, 16>
    ensures |r| seq_perm(simd_seq(r), simd_seq(v)) && seq_sorted(simd_seq(r))
    panics if false
{
    let v3 = simd_sort_v16_p1(v);
    let v4 = simd_sort_v16_p2a(v3);
    let v6 = simd_clean_v16_tail(v4);
    assert seq_sorted(simd_seq(v6).take(8)) && seq_perm(simd_seq(v6).take(8), simd_seq(v).take(8)) by {
        simd_seq_props(v);
        simd_seq_props(v3);
        simd_seq_props(v4);
        simd_seq_props(v6);
        let a0 = simd_seq(v3).subrange(0, 4);
        let a1 = simd_seq(v3).subrange(4, 8);
        let lo = simd_seq(v4).subrange(0, 4);
        let hi = simd_seq(v4).subrange(4, 8);
        let r0 = simd_seq(v6).subrange(0, 4);
        let r1 = simd_seq(v6).subrange(4, 8);
        let o0 = simd_seq(v).subrange(0, 4);
        let o1 = simd_seq(v).subrange(4, 8);
        bitonic_combine_cleaned(a0, a1, lo, hi, r0, r1);
        seq_perm_concat(a0, a1, o0, o1);
        perm_trans_cf(r0.concat(r1), a0.concat(a1), o0.concat(o1));
        assert simd_seq(v6).take(8) == r0.concat(r1) by {};
        assert simd_seq(v).take(8) == o0.concat(o1) by {};
        seq_eq_sorted_perm(simd_seq(v6).take(8), r0.concat(r1), simd_seq(v).take(8), o0.concat(o1));
    };
    assert seq_sorted(simd_seq(v6).skip(8)) && seq_perm(simd_seq(v6).skip(8), simd_seq(v).skip(8)) by {
        simd_seq_props(v);
        simd_seq_props(v3);
        simd_seq_props(v4);
        simd_seq_props(v6);
        let a0 = simd_seq(v3).subrange(8, 12);
        let a1 = simd_seq(v3).subrange(12, 16);
        let lo = simd_seq(v4).subrange(8, 12);
        let hi = simd_seq(v4).subrange(12, 16);
        let r0 = simd_seq(v6).subrange(8, 12);
        let r1 = simd_seq(v6).subrange(12, 16);
        let o0 = simd_seq(v).subrange(8, 12);
        let o1 = simd_seq(v).subrange(12, 16);
        bitonic_combine_cleaned(a0, a1, lo, hi, r0, r1);
        seq_perm_concat(a0, a1, o0, o1);
        perm_trans_cf(r0.concat(r1), a0.concat(a1), o0.concat(o1));
        assert simd_seq(v6).skip(8) == r0.concat(r1) by {};
        assert simd_seq(v).skip(8) == o0.concat(o1) by {};
        seq_eq_sorted_perm(simd_seq(v6).skip(8), r0.concat(r1), simd_seq(v).skip(8), o0.concat(o1));
    };
    let v7 = simd_sort_v16_p3a(v6);
    let r = simd_clean_v16_halves(v7);
    assert seq_perm(simd_seq(r), simd_seq(v)) && seq_sorted(simd_seq(r)) by {
        simd_seq_props(v);
        simd_seq_props(v6);
        simd_seq_props(v7);
        simd_seq_props(r);
        let a = simd_seq(v6).take(8);
        let b = simd_seq(v6).skip(8);
        let lo = simd_seq(v7).take(8);
        let hi = simd_seq(v7).skip(8);
        let r0 = simd_seq(r).take(8);
        let r1 = simd_seq(r).skip(8);
        let o0 = simd_seq(v).take(8);
        let o1 = simd_seq(v).skip(8);
        bitonic_combine_cleaned(a, b, lo, hi, r0, r1);
        seq_perm_concat(a, b, o0, o1);
        perm_trans_cf(r0.concat(r1), a.concat(b), o0.concat(o1));
        assert simd_seq(r) == r0.concat(r1) by {};
        assert simd_seq(v) == o0.concat(o1) by {};
        seq_eq_sorted_perm(simd_seq(r), r0.concat(r1), simd_seq(v), o0.concat(o1));
    };
    return r;
}

// 16-lane `SimdBitonic` lane-reversal and intra-vector bitonic sort primitives.
struct SimdBitonic16 {}

extend<K: SimdMax> SimdBitonic16 as SimdBitonic<K, 16> {
    @always_inline
    pub const fn rev(v: Simd<K, 16>) Simd<K, 16> {
        let r = swizzle(v, [15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]);
        simd_rev16(r, v);
        return r;
    }

    @always_inline
    pub const fn clean(v: Simd<K, 16>) Simd<K, 16> {
        return simd_clean_v16(v);
    }
}

@always_inline
const fn simd_store_v16_64<T: SimdMax>(
    v: []mut T,
    lo: usize,
    hi: usize,
    r0: Simd<T, 16>,
    r1: Simd<T, 16>,
    r2: Simd<T, 16>,
    r3: Simd<T, 16>,
)
    requires lo <= hi && hi <= v.len() && hi - lo > 32 && hi - lo <= 64
    ensures v.view().len() == old(v.view()).len()
    ensures v.view().take(lo as int) == old(v.view()).take(lo as int)
    ensures v.view().skip(hi as int) == old(v.view()).skip(hi as int)
    ensures forall q in 0..64 as int {
        q < hi as int - lo as int ==> simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3)))[q] == v.view()[lo as int + q]
    }
    panics if false
{
    ghost let s0 = v.view();
    let n = hi.wrapping_sub(lo);
    simd_store_v16_at(v, lo, r0);
    ghost let s1 = v.view();
    seq_eq_outside_widen(s1, s0, lo as int, lo as int + 16, lo as int, hi as int);
    simd_store_v16_at(v, lo + 16, r1);
    ghost let s2 = v.view();
    seq_eq_outside_widen(s2, s1, lo as int + 16, lo as int + 32, lo as int, hi as int);
    seq_eq_outside_trans(s2, s1, s0, lo as int, hi as int);
    let out: [T; 32] = [
        r2[0],
        r2[1],
        r2[2],
        r2[3],
        r2[4],
        r2[5],
        r2[6],
        r2[7],
        r2[8],
        r2[9],
        r2[10],
        r2[11],
        r2[12],
        r2[13],
        r2[14],
        r2[15],
        r3[0],
        r3[1],
        r3[2],
        r3[3],
        r3[4],
        r3[5],
        r3[6],
        r3[7],
        r3[8],
        r3[9],
        r3[10],
        r3[11],
        r3[12],
        r3[13],
        r3[14],
        r3[15],
    ];
    simd_store_tail::<T, 32>(v, lo + 32, hi, out);
    ghost let sf = v.view();
    seq_eq_outside_widen(sf, s2, lo as int + 32, hi as int, lo as int, hi as int);
    seq_eq_outside_trans(sf, s2, s0, lo as int, hi as int);
    seq_take_skip_from_eq_outside(sf, s0, lo as int, hi as int);
    seq_eq_outside_preserve_match(simd_seq(r1), s2, sf, lo as int + 32, hi as int, lo as int + 16, n as int - 16);
    seq_eq_outside_widen(sf, s2, lo as int + 32, hi as int, lo as int + 16, hi as int);
    seq_eq_outside_widen(s2, s1, lo as int + 16, lo as int + 32, lo as int + 16, hi as int);
    seq_eq_outside_trans(sf, s2, s1, lo as int + 16, hi as int);
    seq_eq_outside_preserve_match(simd_seq(r0), s1, sf, lo as int + 16, hi as int, lo as int, n as int);
    simd_v16_direct_match(r2, sf, lo as int + 32, n as int - 32);
    simd_v16_direct_match(r3, sf, lo as int + 48, n as int - 48);
    seq_cat4_direct_match(simd_seq(r0), simd_seq(r1), simd_seq(r2), simd_seq(r3), sf, lo as int, n as int);
}

const fn simd_sort_small_v16_64<T: SimdMax>(v: []mut T, lo: usize, hi: usize, max_val: T)
    requires lo <= hi && hi <= v.len() && hi - lo > 32 && hi - lo <= 64
    requires max_val == T::max_spec()
    ensures v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures seq_perm(v.view(), old(v.view()))
    ensures seq_sorted_range::<T, OrdLess<T>>(v.view(), lo as int, hi as int)
    panics if false
{
    ghost let s0 = v.view();
    let n = hi.wrapping_sub(lo);
    let a_in0 = simd_load_v16_at(v, lo);
    let a_in1 = simd_load_v16_at(v, lo + 16);
    simd_v16_pad_match(a_in0, n as int, max_val);
    simd_v16_pad_match(a_in1, n as int - 16, max_val);
    let sa0 = simd_sort_v16(a_in0);
    let sa1 = simd_sort_v16(a_in1);
    let (a0, a1) = simd_merge2::<T, 16, SimdBitonic16>(sa0, sa1);
    let (b_in0, b_in1) = simd_load_tail2_v16(v, lo + 32, hi, max_val);
    seq_cat4_direct_match(simd_seq(a_in0), simd_seq(a_in1), simd_seq(b_in0), simd_seq(b_in1), s0, lo as int, n as int);
    seq_cat4_pad_match(simd_seq(a_in0), simd_seq(a_in1), simd_seq(b_in0), simd_seq(b_in1), n as int, max_val);
    let sb0 = simd_sort_v16(b_in0);
    let sb1 = simd_sort_v16(b_in1);
    let (b0, b1) = simd_merge2::<T, 16, SimdBitonic16>(sb0, sb1);
    let (r0, r1, r2, r3) = simd_merge4::<T, 16, SimdBitonic16>(a0, a1, b0, b1);
    simd_store_v16_64(v, lo, hi, r0, r1, r2, r3);

    assert seq_eq_outside(v.view(), s0, lo as int, hi as int) && seq_perm(v.view(), s0) && seq_sorted_range::<
        T,
        OrdLess<T>
    >(v.view(), lo as int, hi as int) by {
        simd_seq_props(r0);
        simd_seq_props(r1);
        simd_seq_props(r2);
        simd_seq_props(r3);
        let sa_in = simd_seq(a_in0).concat(simd_seq(a_in1));
        let sb_in = simd_seq(b_in0).concat(simd_seq(b_in1));
        let padded = sa_in.concat(sb_in);
        let sorted_k = simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2).concat(simd_seq(r3)));
        seq_perm_concat(simd_seq(sa0), simd_seq(sa1), simd_seq(a_in0), simd_seq(a_in1));
        perm_trans_cf(simd_seq(a0).concat(simd_seq(a1)), simd_seq(sa0).concat(simd_seq(sa1)), sa_in);
        seq_perm_concat(simd_seq(sb0), simd_seq(sb1), simd_seq(b_in0), simd_seq(b_in1));
        perm_trans_cf(simd_seq(b0).concat(simd_seq(b1)), simd_seq(sb0).concat(simd_seq(sb1)), sb_in);
        seq_perm_concat(simd_seq(a0).concat(simd_seq(a1)), simd_seq(b0).concat(simd_seq(b1)), sa_in, sb_in);
        perm_trans_cf(sorted_k, simd_seq(a0).concat(simd_seq(a1)).concat(simd_seq(b0).concat(simd_seq(b1))), padded);
        simd_sort_finish_padded_direct(s0, v.view(), lo as int, hi as int, padded, sorted_k, max_val);
    };
}

const fn simd_sort_small_v16_32<T: SimdMax>(v: []mut T, lo: usize, hi: usize, max_val: T)
    requires lo <= hi && hi <= v.len() && hi - lo > 16 && hi - lo <= 32
    requires max_val == T::max_spec()
    ensures v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures seq_perm(v.view(), old(v.view()))
    ensures seq_sorted_range::<T, OrdLess<T>>(v.view(), lo as int, hi as int)
    panics if false
{
    ghost let s0 = v.view();
    let n = hi.wrapping_sub(lo);
    let v0_in = simd_load_v16_at(v, lo);
    let v0 = simd_sort_v16(v0_in);
    let v1_in = simd_load_tail_v16(v, lo + 16, hi, max_val);
    let v1 = simd_sort_v16(v1_in);
    let (r0, r1) = simd_merge2::<T, 16, SimdBitonic16>(v0, v1);
    simd_store_v16_at(v, lo, r0);
    ghost let s1 = v.view();
    seq_eq_outside_widen(s1, s0, lo as int, lo as int + 16, lo as int, hi as int);
    simd_store_tail::<T, 16>(v, lo + 16, hi, r1.to_array());
    ghost let sf = v.view();
    seq_eq_outside_widen(sf, s1, lo as int + 16, hi as int, lo as int, hi as int);
    seq_eq_outside_trans(sf, s1, s0, lo as int, hi as int);
    seq_take_skip_from_eq_outside(sf, s0, lo as int, hi as int);
    seq_eq_outside_preserve_match(simd_seq(r0), s1, sf, lo as int + 16, hi as int, lo as int, n as int);

    assert seq_eq_outside(sf, s0, lo as int, hi as int) && seq_perm(sf, s0) && seq_sorted_range::<T, OrdLess<T>>(
        sf,
        lo as int,
        hi as int,
    ) by {
        simd_v16_pad_match(v0_in, n as int, max_val);
        simd_v16_direct_match(r1, sf, lo as int + 16, n as int - 16);
        let padded = simd_seq(v0_in).concat(simd_seq(v1_in));
        let sorted_k = simd_seq(r0).concat(simd_seq(r1));
        seq_perm_concat(simd_seq(v0), simd_seq(v1), simd_seq(v0_in), simd_seq(v1_in));
        perm_trans_cf(sorted_k, simd_seq(v0).concat(simd_seq(v1)), padded);
        seq_cat2_direct_match(simd_seq(v0_in), simd_seq(v1_in), s0, lo as int, n as int);
        seq_cat2_pad_match(simd_seq(v0_in), simd_seq(v1_in), n as int, max_val);
        seq_cat2_direct_match(simd_seq(r0), simd_seq(r1), sf, lo as int, n as int);
        simd_sort_finish_padded_direct(s0, sf, lo as int, hi as int, padded, sorted_k, max_val);
    };
}

const fn simd_sort_small_v16<T: SimdMax>(v: []mut T, lo: usize, hi: usize, max_val: T)
    requires lo <= hi && hi <= v.len() && hi - lo <= 64
    requires max_val == T::max_spec()
    ensures v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures seq_perm(v.view(), old(v.view()))
    ensures seq_sorted_range::<T, OrdLess<T>>(v.view(), lo as int, hi as int)
    panics if false
{
    ghost let s0 = v.view();
    seq_perm_refl(s0);
    seq_eq_outside_refl(s0, lo as int, hi as int);
    let n = hi.wrapping_sub(lo);
    if n < 2 {
        seq_sorted_range_from_adj::<T>(s0, lo as int, hi as int);
        return;
    }
    if n == 2 {
        let a = unsafe v.ptr[lo];
        let b = unsafe v.ptr[lo + 1];
        if a > b {
            unsafe v.ptr[lo] = b;
            unsafe v.ptr[lo + 1] = a;
            assert v.view() == s0.update(lo as int, b).update(lo as int + 1, a) by {};
            seq_perm_swap(s0, lo as int, lo as int + 1);
            seq_eq_outside_from_take_skip(v.view(), s0, lo as int, hi as int);
            assert !T::less(&a, &b) by {
                T::less_irrefl(&a);
                if T::less(&a, &b) {
                    T::less_trans(&a, &b, &a);
                }
            };
        }
        seq_sorted_range_from_adj::<T>(v.view(), lo as int, hi as int);
        return;
    }
    if n <= 16 {
        let v_in = simd_load_tail_v16(v, lo, hi, max_val);
        let r = simd_sort_v16(v_in);
        simd_store_tail::<T, 16>(v, lo, hi, r.to_array());
        seq_take_skip_from_eq_outside(v.view(), s0, lo as int, hi as int);

        assert seq_eq_outside(v.view(), s0, lo as int, hi as int) && seq_perm(v.view(), s0) && seq_sorted_range::<
            T,
            OrdLess<T>
        >(v.view(), lo as int, hi as int) by {
            simd_v16_direct_match(r, v.view(), lo as int, n as int);
            simd_sort_finish_padded_direct(s0, v.view(), lo as int, hi as int, simd_seq(v_in), simd_seq(r), max_val);
        };
        return;
    }
    if n <= 32 {
        simd_sort_small_v16_32(v, lo, hi, max_val);
        return;
    }
    simd_sort_small_v16_64(v, lo, hi, max_val);
}

lemma seq_count_le_len<T>(s: Seq<T>, x: T)
    ensures seq_count(s, x) <= s.len()
    decreases s.len()
{
    if s.len() > 0 {
        seq_count_le_len(s.take(s.len() - 1), x);
    }
}

lemma seq_count_fill_range<T>(s0: Seq<T>, s1: Seq<T>, pos: int, len: int, val: T, x: T)
    requires 0 <= pos && 0 <= len && pos + len <= s0.len() && s1.len() == s0.len()
    requires forall q in 0..pos { s1[q] == s0[q] }
    requires forall q in pos..pos + len { s1[q] == val }
    ensures seq_count(s1.take(pos + len), x) as int == seq_count(s0.take(pos), x) as int + if val == x {
        len
    } else {
        0
    }
{
    assert s1.take(pos) == s0.take(pos) by {};
    let mut k: int = 0;
    while k < len
        invariant 0 <= k && k <= len
        invariant seq_count(s1.take(pos + k), x) as int == seq_count(s0.take(pos), x) as int + if val == x {
            k
        } else {
            0
        }
        decreases len - k
    {
        assert s1.take(pos + k + 1) == s1.take(pos + k).push(val) by {};
        seq_count_push(s1.take(pos + k), val, x);
        k += 1;
    }
}

@always_inline
const fn simd_fill_bucket<T: SimdInt + Copy>(v: []mut T, pos0: usize, count: usize, val: T)
    requires pos0 <= v.len() && count <= v.len() - pos0
    ensures v.view().len() == old(v.view()).len()
    ensures forall q in 0..pos0 as int { v.view()[q] == old(v.view())[q] }
    ensures forall q in pos0 as int..(pos0 + count) as int { v.view()[q] == val }
    panics if false
{
    ghost let s0 = v.view();
    let target = pos0 + count;
    let mut pos = pos0;
    let mut c = count;
    if c >= 16 {
        let sv = Simd::<T, 16>::splat(val);
        while c >= 16
            invariant pos0 <= pos && pos <= target && c == target - pos && target <= v.len() && v.view().len() == s0.len()
            invariant forall q in 0..pos0 as int { v.view()[q] == s0[q] }
            invariant forall q in pos0 as int..pos as int { v.view()[q] == val }
            decreases c
        {
            unsafe store_unaligned(v.ptr + pos, sv);
            pos = pos.wrapping_add(16);
            c = c.wrapping_sub(16);
        }
    }
    while c > 0
        invariant pos0 <= pos && pos <= target && c == target - pos && target <= v.len() && v.view().len() == s0.len()
        invariant forall q in 0..pos0 as int { v.view()[q] == s0[q] }
        invariant forall q in pos0 as int..pos as int { v.view()[q] == val }
        decreases c
    {
        unsafe v.ptr[pos] = val;
        pos = pos.wrapping_add(1);
        c = c.wrapping_sub(1);
    }
}

spec fn seq_count_lt_u8(s: Seq<u8>, lim: int) nat
    decreases s.len()
{
    if s.len() == 0 {
        return 0;
    }
    let rest = seq_count_lt_u8(s.take(s.len() - 1), lim);
    return if s[s.len() - 1] as int < lim {
        rest + 1
    } else {
        rest
    };
}

lemma seq_count_lt_u8_props(s: Seq<u8>, b: int)
    requires 0 <= b && b < 256
    ensures seq_count_lt_u8(s, 0) == 0
    ensures seq_count_lt_u8(s, 256) == s.len()
    ensures seq_count_lt_u8(s, b + 1) == seq_count_lt_u8(s, b) + seq_count(s, b as u8)
    ensures seq_count_lt_u8(s, b + 1) <= s.len()
    decreases s.len()
{
    if s.len() > 0 {
        seq_count_lt_u8_props(s.take(s.len() - 1), b);
    }
}

spec fn i8_bucket(x: i8) int {
    return x as int + 128;
}

spec fn bucket_i8(b: int) i8 {
    return (b - 128) as i8;
}

lemma i8_xor80_props(x: i8, b: usize)
    requires b < 256
    ensures ((x as u8 ^ 0x80u8) as usize) as int == i8_bucket(x)
    ensures (b as u8 ^ 0x80u8) as i8 == bucket_i8(b as int)
{
    if x < 0 {
        assert (x as u8) as int == x as int + 256 by {};
        assert (x as u8 ^ 0x80u8) as int == x as int + 128 by {};
    } else {
        assert (x as u8) as int == x as int by {};
        assert (x as u8 ^ 0x80u8) as int == x as int + 128 by {};
    }
    if b < 128 {
        assert (b as u8 ^ 0x80u8) as int == b as int + 128 by {};
        assert ((b as u8 ^ 0x80u8) as i8) as int == b as int - 128 by {};
    } else {
        assert (b as u8 ^ 0x80u8) as int == b as int - 128 by {};
        assert ((b as u8 ^ 0x80u8) as i8) as int == b as int - 128 by {};
    }
}

spec fn seq_count_lt_i8(s: Seq<i8>, lim: int) nat
    decreases s.len()
{
    if s.len() == 0 {
        return 0;
    }
    let rest = seq_count_lt_i8(s.take(s.len() - 1), lim);
    return if i8_bucket(s[s.len() - 1]) < lim {
        rest + 1
    } else {
        rest
    };
}

lemma seq_count_lt_i8_props(s: Seq<i8>, b: int)
    requires 0 <= b && b < 256
    ensures seq_count_lt_i8(s, 0) == 0
    ensures seq_count_lt_i8(s, 256) == s.len()
    ensures seq_count_lt_i8(s, b + 1) == seq_count_lt_i8(s, b) + seq_count(s, bucket_i8(b))
    ensures seq_count_lt_i8(s, b + 1) <= s.len()
    decreases s.len()
{
    if s.len() > 0 {
        seq_count_lt_i8_props(s.take(s.len() - 1), b);
    }
}

lemma hist_update_u8(c0: [usize; 256], c1: [usize; 256], s0: Seq<u8>, i: int, x: u8)
    requires 0 <= i && i < s0.len() && s0[i] == x
    requires forall k in 0..256 as int { c0[k as usize] as int == seq_count(s0.take(i), k as u8) as int }
    requires c1[x as usize] as int == c0[x as usize] as int + 1
    requires forall k in 0..256 as int { k != x as int ==> c1[k as usize] == c0[k as usize] }
    ensures forall k in 0..256 as int { c1[k as usize] as int == seq_count(s0.take(i + 1), k as u8) as int }
{
    assert s0.take(i + 1) == s0.take(i).push(x) by {};
    let mut q: int = 0;
    while q < 256
        invariant 0 <= q && q <= 256
        invariant forall t in 0..q { c1[t as usize] as int == seq_count(s0.take(i + 1), t as u8) as int }
        decreases 256 - q
    {
        seq_count_push(s0.take(i), x, q as u8);
        assert c0[q as usize] as int == seq_count(s0.take(i), q as u8) as int by {};
        if q == x as int {
            assert q as usize == x as usize && q as u8 == x by {};
        } else {
            assert q as u8 != x && c1[q as usize] == c0[q as usize] by {};
        }
        q += 1;
    }
}

@always_inline
const fn simd_count_hist_u8(v: []mut u8, counts: &mut [usize; 256])
    requires forall k in 0..256 as int { (*counts)[k as usize] == 0 }
    ensures v.view() == old(v.view())
    ensures forall k in 0..256 as int { (*counts)[k as usize] as int == seq_count(v.view(), k as u8) as int }
    panics if false
{
    ghost let s0 = v.view();
    let n = v.len();
    let mut i: usize = 0;
    while i < n
        invariant i <= n && v.view() == s0
        invariant forall k in 0..256 as int {
            (*counts)[k as usize] as int == seq_count(s0.take(i as int), k as u8) as int
        }
        decreases n - i
    {
        let x = v[i];
        let b = x as usize;
        seq_count_le_len(s0.take(i as int), x);
        ghost let bi = b as int;
        assert 0 <= bi && bi < 256 && bi as usize == b && bi as u8 == x by {};
        assert (*counts)[bi as usize] as int == seq_count(s0.take(i as int), bi as u8) as int by {};
        ghost let c_before = *counts;
        assert c_before[b] <= i by {};
        (*counts)[b] = (*counts)[b].wrapping_add(1);
        hist_update_u8(c_before, *counts, s0, i as int, x);
        i += 1;
    }
    assert s0.take(n as int) == s0 by {};
}

lemma seq_count_fill_u8_all(sb: Seq<u8>, sn: Seq<u8>, pos: int, c: int, val: u8)
    requires 0 <= pos && 0 <= c && pos + c <= sb.len() as int && sn.len() == sb.len()
    requires forall i in 0..pos { sn[i] == sb[i] }
    requires forall i in pos..pos + c { sn[i] == val }
    ensures forall k in 0..256 as int {
        seq_count(sn.take(pos + c), k as u8) as int == seq_count(sb.take(pos), k as u8) as int + if val == k as u8 {
            c
        } else {
            0
        }
    }
{
    let mut q: int = 0;
    while q < 256
        invariant 0 <= q && q <= 256
        invariant forall t in 0..q {
            seq_count(sn.take(pos + c), t as u8) as int == seq_count(sb.take(pos), t as u8) as int + if val == t as u8 {
                c
            } else {
                0
            }
        }
        decreases 256 - q
    {
        seq_count_fill_range(sb, sn, pos, c, val, q as u8);
        q += 1;
    }
}

const fn simd_sort_count_u8(v: []mut u8)
    ensures v.view().len() == old(v.view()).len()
    ensures seq_perm(v.view(), old(v.view()))
    ensures seq_sorted(v.view())
    panics if false
{
    ghost let s0 = v.view();
    let n = v.len();
    if n <= 64 {
        simd_sort_small_v16(v, 0, n, u8::MAX);
        seq_sorted_range_to_ord::<u8>(v.view());
        return;
    }
    if simd_is_sorted_vec::<u8, u8, 16, SimdIntOrder<u8, 16>>(
        unsafe Slice::<u8> { ptr: v.ptr, len: n },
        0,
        n,
        SimdIntOrder::<u8, 16> { max_val: u8::MAX },
    ) {
        seq_perm_refl(s0);
        seq_sorted_range_to_ord::<u8>(v.view());
        return;
    }
    let mut counts: [usize; 256] = [0; 256];
    simd_count_hist_u8(v, &mut counts);
    seq_count_lt_u8_props(s0, 0);
    let mut pos: usize = 0;
    let mut b: usize = 0;
    while b < 256
        invariant b <= 256 && v.view().len() == n as int
        invariant pos as int == seq_count_lt_u8(s0, b as int) as int && pos <= n
        invariant forall k in 0..256 as int { counts[k as usize] as int == seq_count(s0, k as u8) as int }
        invariant forall q in 0..pos as int { v.view()[q] as int < b as int }
        invariant forall q in 0..pos as int - 1 { !u8::less(&v.view()[q + 1], &v.view()[q]) }
        invariant forall k in 0..b as int { seq_count(v.view().take(pos as int), k as u8) == seq_count(s0, k as u8) }
        invariant forall k in b as int..256 { seq_count(v.view().take(pos as int), k as u8) == 0 }
        decreases 256 - b
    {
        seq_count_lt_u8_props(s0, b as int);
        let c = counts[b];
        if c > 0 {
            let val = b as u8;
            ghost let sb = v.view();
            simd_fill_bucket(v, pos, c, val);
            seq_count_fill_u8_all(sb, v.view(), pos as int, c as int, val);
            pos = pos.wrapping_add(c);
        }
        b += 1;
    }
    assert v.view().take(pos as int) == v.view() by {};
    seq_perm_intro(v.view(), s0);
}

lemma seq_perm_from_i8_counts(a: Seq<i8>, b: Seq<i8>)
    requires a.len() == b.len()
    requires forall k in 0..256 as int { seq_count(a, bucket_i8(k)) == seq_count(b, bucket_i8(k)) }
    ensures seq_perm(a, b)
{
    let n = a.len();
    let mut q: int = 0;
    while q < n
        invariant 0 <= q && q <= n
        invariant forall t in 0..q {
            seq_count(a, a[t]) == seq_count(b, a[t]) && seq_count(a, b[t]) == seq_count(b, b[t])
        }
        decreases n - q
    {
        let k1 = i8_bucket(a[q]);
        assert 0 <= k1 && k1 < 256 && bucket_i8(k1) == a[q] by {};
        assert seq_count(a, bucket_i8(k1)) == seq_count(b, bucket_i8(k1)) by {};
        let k2 = i8_bucket(b[q]);
        assert 0 <= k2 && k2 < 256 && bucket_i8(k2) == b[q] by {};
        assert seq_count(a, bucket_i8(k2)) == seq_count(b, bucket_i8(k2)) by {};
        q += 1;
    }
    seq_perm_intro(a, b);
}

lemma hist_update_i8(c0: [usize; 256], c1: [usize; 256], s0: Seq<i8>, i: int, x: i8, bi: int)
    requires 0 <= i && i < s0.len() && s0[i] == x && 0 <= bi && bi < 256 && bi == i8_bucket(x)
    requires forall k in 0..256 as int { c0[k as usize] as int == seq_count(s0.take(i), bucket_i8(k)) as int }
    requires c1[bi as usize] as int == c0[bi as usize] as int + 1
    requires forall k in 0..256 as int { k != bi ==> c1[k as usize] == c0[k as usize] }
    ensures forall k in 0..256 as int { c1[k as usize] as int == seq_count(s0.take(i + 1), bucket_i8(k)) as int }
{
    assert s0.take(i + 1) == s0.take(i).push(x) by {};
    let mut q: int = 0;
    while q < 256
        invariant 0 <= q && q <= 256
        invariant forall t in 0..q { c1[t as usize] as int == seq_count(s0.take(i + 1), bucket_i8(t)) as int }
        decreases 256 - q
    {
        seq_count_push(s0.take(i), x, bucket_i8(q));
        assert c0[q as usize] as int == seq_count(s0.take(i), bucket_i8(q)) as int by {};
        if q == bi {
            assert bucket_i8(q) == x by {};
        } else {
            assert bucket_i8(q) != x && c1[q as usize] == c0[q as usize] by {};
        }
        q += 1;
    }
}

lemma writeback_step_i8(sb: Seq<i8>, sn: Seq<i8>, s0: Seq<i8>, pos: int, c: int, b: int, val: i8)
    requires 0 <= b && b < 256 && val == bucket_i8(b)
    requires 0 <= pos && 0 < c && pos + c <= s0.len() && sb.len() == s0.len() && sn.len() == s0.len()
    requires c == seq_count(s0, bucket_i8(b)) as int
    requires forall q in 0..pos { sn[q] == sb[q] && i8_bucket(sb[q]) < b }
    requires forall q in 0..pos - 1 { !i8::less(&sb[q + 1], &sb[q]) }
    requires forall q in pos..pos + c { sn[q] == val }
    requires forall k in 0..b { seq_count(sb.take(pos), bucket_i8(k)) == seq_count(s0, bucket_i8(k)) }
    requires forall k in b..256 { seq_count(sb.take(pos), bucket_i8(k)) == 0 }
    ensures forall q in 0..pos + c { i8_bucket(sn[q]) < b + 1 }
    ensures forall q in 0..pos + c - 1 { !i8::less(&sn[q + 1], &sn[q]) }
    ensures forall k in 0..b + 1 { seq_count(sn.take(pos + c), bucket_i8(k)) == seq_count(s0, bucket_i8(k)) }
    ensures forall k in b + 1..256 { seq_count(sn.take(pos + c), bucket_i8(k)) == 0 }
{
    let mut q: int = 0;
    while q < 256
        invariant 0 <= q && q <= 256
        invariant forall k in 0..q {
            (k < b + 1 ==> seq_count(sn.take(pos + c), bucket_i8(k)) == seq_count(s0, bucket_i8(k))) && (k >= b + 1 ==> seq_count(
                sn.take(pos + c),
                bucket_i8(k),
            ) == 0)
        }
        decreases 256 - q
    {
        seq_count_fill_range(sb, sn, pos, c, val, bucket_i8(q));
        if q < b {
            assert bucket_i8(q) != val by {};
        } else if q == b {
            assert bucket_i8(q) == val && seq_count(sb.take(pos), bucket_i8(b)) == 0 by {};
        } else {
            assert bucket_i8(q) != val && seq_count(sb.take(pos), bucket_i8(q)) == 0 by {};
        }
        q += 1;
    }
}

@always_inline
const fn simd_count_hist_i8(v: []mut i8, counts: &mut [usize; 256])
    requires forall k in 0..256 as int { (*counts)[k as usize] == 0 }
    ensures v.view() == old(v.view())
    ensures forall k in 0..256 as int { (*counts)[k as usize] as int == seq_count(v.view(), bucket_i8(k)) as int }
    panics if false
{
    ghost let s0 = v.view();
    let n = v.len();
    let mut i: usize = 0;
    while i < n
        invariant i <= n && v.view() == s0
        invariant forall k in 0..256 as int {
            (*counts)[k as usize] as int == seq_count(s0.take(i as int), bucket_i8(k)) as int
        }
        decreases n - i
    {
        let x = v[i];
        let b = (x as u8 ^ 0x80u8) as usize;
        i8_xor80_props(x, 0);
        seq_count_le_len(s0.take(i as int), x);
        ghost let bi = b as int;
        assert 0 <= bi && bi < 256 && bi as usize == b && bucket_i8(bi) == x by {};
        assert (*counts)[bi as usize] as int == seq_count(s0.take(i as int), bucket_i8(bi)) as int by {};
        ghost let c_before = *counts;
        assert c_before[b] <= i by {};
        (*counts)[b] = (*counts)[b].wrapping_add(1);
        hist_update_i8(c_before, *counts, s0, i as int, x, bi);
        i += 1;
    }
    assert s0.take(n as int) == s0 by {};
}

const fn simd_sort_count_i8(v: []mut i8)
    ensures v.view().len() == old(v.view()).len()
    ensures seq_perm(v.view(), old(v.view()))
    ensures seq_sorted(v.view())
    panics if false
{
    ghost let s0 = v.view();
    let n = v.len();
    if n <= 64 {
        simd_sort_small_v16(v, 0, n, i8::MAX);
        seq_sorted_range_to_ord::<i8>(v.view());
        return;
    }
    if simd_is_sorted_vec::<i8, i8, 16, SimdIntOrder<i8, 16>>(
        unsafe Slice::<i8> { ptr: v.ptr, len: n },
        0,
        n,
        SimdIntOrder::<i8, 16> { max_val: i8::MAX },
    ) {
        seq_perm_refl(s0);
        seq_sorted_range_to_ord::<i8>(v.view());
        return;
    }
    let mut counts: [usize; 256] = [0; 256];
    simd_count_hist_i8(v, &mut counts);
    seq_count_lt_i8_props(s0, 0);
    let mut pos: usize = 0;
    let mut b: usize = 0;
    while b < 256
        invariant b <= 256 && v.view().len() == n as int
        invariant pos as int == seq_count_lt_i8(s0, b as int) as int && pos <= n
        invariant forall k in 0..256 as int { counts[k as usize] as int == seq_count(s0, bucket_i8(k)) as int }
        invariant forall q in 0..pos as int { i8_bucket(v.view()[q]) < b as int }
        invariant forall q in 0..pos as int - 1 { !i8::less(&v.view()[q + 1], &v.view()[q]) }
        invariant forall k in 0..b as int {
            seq_count(v.view().take(pos as int), bucket_i8(k)) == seq_count(s0, bucket_i8(k))
        }
        invariant forall k in b as int..256 { seq_count(v.view().take(pos as int), bucket_i8(k)) == 0 }
        decreases 256 - b
    {
        seq_count_lt_i8_props(s0, b as int);
        let c = counts[b];
        if c > 0 {
            let val = (b as u8 ^ 0x80u8) as i8;
            i8_xor80_props(val, b);
            ghost let sb = v.view();
            simd_fill_bucket(v, pos, c, val);
            writeback_step_i8(sb, v.view(), s0, pos as int, c as int, b as int, val);
            pos = pos.wrapping_add(c);
        }
        b += 1;
    }
    assert v.view().take(pos as int) == v.view() by {};
    seq_perm_from_i8_counts(v.view(), s0);
}

const fn simd_partition_v2<T: SimdElement + Ord + Copy, K: SimdMax, O: SimdOrder<T, K, 2>, const STRICT: usize>(
    v: []mut T,
    lo: usize,
    hi: usize,
    piv: T,
    ord: O,
) usize
    requires lo <= hi && hi <= v.len()
    ensures |mid| lo <= mid && mid <= hi && v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures seq_perm(v.view(), old(v.view()))
    ensures |mid| STRICT != 0 ==> forall a in lo as int..mid as int { T::less(&v.view()[a], &piv) }
    ensures |mid| STRICT != 0 ==> forall b in mid as int..hi as int { !T::less(&v.view()[b], &piv) }
    ensures |mid| STRICT == 0 ==> forall a in lo as int..mid as int { !T::less(&piv, &v.view()[a]) }
    ensures |mid| STRICT == 0 ==> forall b in mid as int..hi as int { T::less(&piv, &v.view()[b]) }
    panics if false
{
    ghost let s0 = v.view();
    seq_perm_refl(s0);
    seq_eq_outside_refl(s0, lo as int, hi as int);
    if lo == hi {
        return lo;
    }
    let piv_k = ord.to_key(piv);
    let pk0 = piv_k;
    let first = unsafe v.ptr[lo];
    let fk = ord.to_key(first);
    ord.key_lt(first, piv, fk, pk0);
    ord.key_lt(piv, first, pk0, fk);
    let f_left = if STRICT != 0 {
        fk < pk0
    } else {
        !(pk0 < fk)
    } as usize;
    assert v.view().update(lo as int, first) == s0 by {};
    let mut lt = lo;
    let mut i = lo + 1;
    while i < hi
        invariant lo <= lt && lt < i && i <= hi && hi <= v.len()
        invariant v.view().len() == s0.len() && piv_k == O::to_key_spec(piv)
        invariant seq_eq_outside(v.view().update(i as int - 1, first), s0, lo as int, hi as int)
        invariant seq_perm(v.view().update(i as int - 1, first), s0)
        invariant STRICT != 0 ==> forall a in lo as int..lt as int { T::less(&v.view()[a], &piv) }
        invariant STRICT != 0 ==> forall b in lt as int..i as int - 1 { !T::less(&v.view()[b], &piv) }
        invariant STRICT == 0 ==> forall a in lo as int..lt as int { !T::less(&piv, &v.view()[a]) }
        invariant STRICT == 0 ==> forall b in lt as int..i as int - 1 { T::less(&piv, &v.view()[b]) }
        decreases hi - i
    {
        let x = unsafe v.ptr[i];
        let xk = ord.to_key(x);
        let pk = piv_k;
        ord.key_lt(x, piv, xk, pk);
        ord.key_lt(piv, x, pk, xk);
        let is_left = if STRICT != 0 {
            xk < pk
        } else {
            !(pk < xk)
        } as usize;
        ghost let sb = v.view();
        unsafe v.ptr[i - 1] = unsafe v.ptr[lt];
        unsafe v.ptr[lt] = x;

        assert seq_perm(v.view().update(i as int, first), s0) && seq_eq_outside(
            v.view().update(i as int, first),
            s0,
            lo as int,
            hi as int,
        ) by {
            lomuto_step_perm(sb, v.view(), s0, lo as int, hi as int, lt as int, i as int, first);
        };
        lt += is_left;
        i += 1;
    }
    ghost let sb_end = v.view();
    unsafe v.ptr[hi - 1] = unsafe v.ptr[lt];
    unsafe v.ptr[lt] = first;
    assert seq_perm(v.view(), s0) && seq_eq_outside(v.view(), s0, lo as int, hi as int) by {
        lomuto_end_perm(sb_end, v.view(), s0, lo as int, hi as int, lt as int, first);
    };
    return lt + f_left;
}

spec fn key_lt_val<K: Ord>(a: K, b: K) bool {
    return K::less(&a, &b);
}

@opaque
spec fn swap_idx(x: int, a: int, b: int) int {
    return if x == a {
        b
    } else if x == b {
        a
    } else {
        x
    };
}

lemma swap_idx_inj(x: int, y: int, a: int, b: int)
    requires x != y
    ensures swap_idx(x, a, b) != swap_idx(y, a, b)
{}

lemma seq_swap_at<T>(s: Seq<T>, a: int, b: int, k: int)
    requires 0 <= a && a < s.len() && 0 <= b && b < s.len() && 0 <= k && k < s.len()
    ensures s.update(a, s[b]).update(b, s[a])[swap_idx(k, a, b)] == s[k]
    ensures 0 <= swap_idx(k, a, b) && swap_idx(k, a, b) < s.len()
    ensures swap_idx(k, a, b) == a == (k == b)
    ensures swap_idx(k, a, b) == b == (k == a)
    ensures k < a && k < b ==> swap_idx(k, a, b) == k
{}

lemma seq4_perm_s2<T>(s: Seq<T>, sa: Seq<T>, k2: int, k3: int)
    requires s.len() == 4 && sa.len() == 4
    requires k2 == 2 && k3 == 3 || k2 == 3 && k3 == 2
    requires s[0] == sa[0] && s[1] == sa[1] && s[k2] == sa[2] && s[k3] == sa[3]
    ensures seq_perm(sa, s)
{
    let s3 = s.update(2, s[k2]).update(k2, s[2]);
    seq_perm_swap(s, 2, k2);
    assert s3[0] == sa[0] && s3[1] == sa[1] && s3[2] == sa[2] && s3[3] == sa[3] by {};
    let mut q: int = 0;
    while q < 4
        invariant 0 <= q && q <= 4
        invariant forall i in 0..q { s3[i] == sa[i] }
        decreases 4 - q
    {
        if q == 0 {
            assert s3[0] == sa[0] by {};
        } else if q == 1 {
            assert s3[1] == sa[1] by {};
        } else if q == 2 {
            assert s3[2] == sa[2] by {};
        } else {
            assert s3[3] == sa[3] by {};
        }
        q += 1;
    }
    assert s3 == sa by {};
    seq_perm_sym(s3, s);
    seq_eq_sorted_perm_only(s, sa, s3);
    seq_perm_sym(s, sa);
}

lemma seq4_perm_s1<T>(s: Seq<T>, sa: Seq<T>, j1: int, j2: int, j3: int)
    requires s.len() == 4 && sa.len() == 4
    requires 1 <= j1 && j1 < 4 && 1 <= j2 && j2 < 4 && 1 <= j3 && j3 < 4
    requires j1 != j2 && j1 != j3 && j2 != j3
    requires s[0] == sa[0] && s[j1] == sa[1] && s[j2] == sa[2] && s[j3] == sa[3]
    ensures seq_perm(sa, s)
{
    let s2 = s.update(1, s[j1]).update(j1, s[1]);
    seq_perm_swap(s, 1, j1);
    let k2 = swap_idx(j2, 1, j1);
    let k3 = swap_idx(j3, 1, j1);
    seq_swap_at(s, 1, j1, 0);
    seq_swap_at(s, 1, j1, j1);
    seq_swap_at(s, 1, j1, j2);
    seq_swap_at(s, 1, j1, j3);
    swap_idx_inj(j2, 0, 1, j1);
    swap_idx_inj(j3, 0, 1, j1);
    swap_idx_inj(j2, j3, 1, j1);
    assert (k2 == 2 && k3 == 3 || k2 == 3 && k3 == 2) && s2[0] == sa[0] && s2[1] == sa[1] && s2[k2] == sa[2] && s2[k3] == sa[3] by {};
    seq4_perm_s2(s2, sa, k2, k3);
    seq_perm_trans(sa, s2, s);
}

lemma simd_v4_perm_bij<T: SimdElement>(a: Simd<T, 4>, b: Simd<T, 4>, i0: int, i1: int, i2: int, i3: int)
    requires 0 <= i0 && i0 < 4 && 0 <= i1 && i1 < 4 && 0 <= i2 && i2 < 4 && 0 <= i3 && i3 < 4
    requires i0 != i1 && i0 != i2 && i0 != i3 && i1 != i2 && i1 != i3 && i2 != i3
    requires a[0] == simd_seq(b)[i0] && a[1] == simd_seq(b)[i1] && a[2] == simd_seq(b)[i2] && a[3] == simd_seq(b)[i3]
    ensures seq_perm(simd_seq(a), simd_seq(b))
{
    simd_seq_props(a);
    simd_seq_props(b);
    let sa = simd_seq(a);
    let sb = simd_seq(b);
    let s1 = sb.update(0, sb[i0]).update(i0, sb[0]);
    seq_perm_swap(sb, 0, i0);
    let j1 = swap_idx(i1, 0, i0);
    let j2 = swap_idx(i2, 0, i0);
    let j3 = swap_idx(i3, 0, i0);
    seq_swap_at(sb, 0, i0, i0);
    seq_swap_at(sb, 0, i0, i1);
    seq_swap_at(sb, 0, i0, i2);
    seq_swap_at(sb, 0, i0, i3);
    swap_idx_inj(i1, i2, 0, i0);
    swap_idx_inj(i1, i3, 0, i0);
    swap_idx_inj(i2, i3, 0, i0);
    assert 1 <= j1 && j1 < 4 && 1 <= j2 && j2 < 4 && 1 <= j3 && j3 < 4 && j1 != j2 && j1 != j3 && j2 != j3 by {};
    assert s1[0] == sa[0] && s1[j1] == sa[1] && s1[j2] == sa[2] && s1[j3] == sa[3] by {};
    seq4_perm_s1(s1, sa, j1, j2, j3);
    seq_perm_trans(sa, s1, sb);
}

spec fn mask_lane_ok<T: SimdElement>(cur: Simd<T, 4>, m: Mask<4>, x: T, want: bool) bool {
    return x == cur[0] && m.get(0) == want || x == cur[1] && m.get(1) == want || x == cur[2] && m.get(2) == want || x == cur[3] && m.get(
        3,
    ) == want;
}

lemma simd_part_mask_v4_done<T: SimdElement>(
    cur: Simd<T, 4>,
    m: Mask<4>,
    vp: Simd<T, 4>,
    lt: usize,
    i0: int,
    i1: int,
    i2: int,
    i3: int,
)
    requires lt <= 4
    requires 0 <= i0 && i0 < 4 && 0 <= i1 && i1 < 4 && 0 <= i2 && i2 < 4 && 0 <= i3 && i3 < 4
    requires i0 != i1 && i0 != i2 && i0 != i3 && i1 != i2 && i1 != i3 && i2 != i3
    requires vp[0] == cur[i0 as usize] && vp[1] == cur[i1 as usize] && vp[2] == cur[i2 as usize] && vp[3] == cur[i3 as usize]
    requires m.get(i0 as usize) == 0 < lt
    requires m.get(i1 as usize) == 1 < lt
    requires m.get(i2 as usize) == 2 < lt
    requires m.get(i3 as usize) == 3 < lt
    ensures simd_seq(vp).len() == 4
    ensures seq_perm(simd_seq(vp), simd_seq(cur))
    ensures mask_lane_ok(cur, m, vp[0], 0 < lt)
    ensures mask_lane_ok(cur, m, vp[1], 1 < lt)
    ensures mask_lane_ok(cur, m, vp[2], 2 < lt)
    ensures mask_lane_ok(cur, m, vp[3], 3 < lt)
{
    simd_seq_props(cur);
    simd_seq_props(vp);
    simd_v4_perm_bij(vp, cur, i0, i1, i2, i3);
}

lemma simd_v4_part_range<T: SimdElement + Ord + Copy, K: SimdMax, O: SimdOrder<T, K, 4>, const STRICT: usize>(
    vp: Simd<T, 4>,
    lt: usize,
    pk0: K,
)
    requires lt <= 4
    requires STRICT != 0 ==> 0 < lt ==> key_lt_val(O::to_key_spec(vp[0]), pk0)
    requires STRICT != 0 ==> 1 < lt ==> key_lt_val(O::to_key_spec(vp[1]), pk0)
    requires STRICT != 0 ==> 2 < lt ==> key_lt_val(O::to_key_spec(vp[2]), pk0)
    requires STRICT != 0 ==> 3 < lt ==> key_lt_val(O::to_key_spec(vp[3]), pk0)
    requires STRICT != 0 ==> lt <= 0 ==> !key_lt_val(O::to_key_spec(vp[0]), pk0)
    requires STRICT != 0 ==> lt <= 1 ==> !key_lt_val(O::to_key_spec(vp[1]), pk0)
    requires STRICT != 0 ==> lt <= 2 ==> !key_lt_val(O::to_key_spec(vp[2]), pk0)
    requires STRICT != 0 ==> lt <= 3 ==> !key_lt_val(O::to_key_spec(vp[3]), pk0)
    requires STRICT == 0 ==> 0 < lt ==> !key_lt_val(pk0, O::to_key_spec(vp[0]))
    requires STRICT == 0 ==> 1 < lt ==> !key_lt_val(pk0, O::to_key_spec(vp[1]))
    requires STRICT == 0 ==> 2 < lt ==> !key_lt_val(pk0, O::to_key_spec(vp[2]))
    requires STRICT == 0 ==> 3 < lt ==> !key_lt_val(pk0, O::to_key_spec(vp[3]))
    requires STRICT == 0 ==> lt <= 0 ==> key_lt_val(pk0, O::to_key_spec(vp[0]))
    requires STRICT == 0 ==> lt <= 1 ==> key_lt_val(pk0, O::to_key_spec(vp[1]))
    requires STRICT == 0 ==> lt <= 2 ==> key_lt_val(pk0, O::to_key_spec(vp[2]))
    requires STRICT == 0 ==> lt <= 3 ==> key_lt_val(pk0, O::to_key_spec(vp[3]))
    ensures STRICT != 0 ==> forall i in 0..lt as int { key_lt_val(O::to_key_spec(simd_seq(vp)[i]), pk0) }
    ensures STRICT != 0 ==> forall i in lt as int..4 { !key_lt_val(O::to_key_spec(simd_seq(vp)[i]), pk0) }
    ensures STRICT == 0 ==> forall i in 0..lt as int { !key_lt_val(pk0, O::to_key_spec(simd_seq(vp)[i])) }
    ensures STRICT == 0 ==> forall i in lt as int..4 { key_lt_val(pk0, O::to_key_spec(simd_seq(vp)[i])) }
{
    simd_seq_props(vp);
    let svp = simd_seq(vp);
    let mut q: int = 0;
    while q < 4
        invariant 0 <= q && q <= 4
        invariant STRICT != 0 ==> forall i in 0..q { i < lt as int ==> key_lt_val(O::to_key_spec(svp[i]), pk0) }
        invariant STRICT != 0 ==> forall i in 0..q { i >= lt as int ==> !key_lt_val(O::to_key_spec(svp[i]), pk0) }
        invariant STRICT == 0 ==> forall i in 0..q { i < lt as int ==> !key_lt_val(pk0, O::to_key_spec(svp[i])) }
        invariant STRICT == 0 ==> forall i in 0..q { i >= lt as int ==> key_lt_val(pk0, O::to_key_spec(svp[i])) }
        decreases 4 - q
    {
        if q == 0 {
            assert svp[0] == vp[0] by {};
        } else if q == 1 {
            assert svp[1] == vp[1] by {};
        } else if q == 2 {
            assert svp[2] == vp[2] by {};
        } else {
            assert svp[3] == vp[3] by {};
        }
        q += 1;
    }
}

@always_inline
const fn simd_part_mask_v4_32<T: SimdElement>(cur: Simd<T, 4>, m: Mask<4>) (Simd<T, 4>, usize)
    ensures |res| res.1 <= 4
    ensures |res| simd_seq(res.0).len() == 4
    ensures |res| seq_perm(simd_seq(res.0), simd_seq(cur))
    ensures |res| mask_lane_ok(cur, m, res.0[0], 0 < res.1)
    ensures |res| mask_lane_ok(cur, m, res.0[1], 1 < res.1)
    ensures |res| mask_lane_ok(cur, m, res.0[2], 2 < res.1)
    ensures |res| mask_lane_ok(cur, m, res.0[3], 3 < res.1)
    panics if false
{
    let bits = m.to_bits() as usize;
    let lt = (unsafe SIMD_POP4[bits]) as usize;
    let perm = unsafe load_unaligned::<u8, 16>((&SIMD_PERM4_32[0]) as *const u8 + bits.wrapping_mul(16));
    let vp = swizzle_or_zero(cur.bitcast::<u8, 16>(), perm).bitcast::<T, 4>();

    assert lt <= 4 && simd_seq(vp).len() == 4 && seq_perm(simd_seq(vp), simd_seq(cur)) && mask_lane_ok(
        cur,
        m,
        vp[0],
        0 < lt,
    ) && mask_lane_ok(cur, m, vp[1], 1 < lt) && mask_lane_ok(cur, m, vp[2], 2 < lt) && mask_lane_ok(
        cur,
        m,
        vp[3],
        3 < lt,
    ) by {
        if bits < 8 {
            if bits < 4 {
                if bits < 2 {
                    if bits == 0 {
                        simd_part_mask_v4_done(cur, m, vp, lt, 0, 1, 2, 3);
                    } else {
                        simd_part_mask_v4_done(cur, m, vp, lt, 0, 1, 2, 3);
                    }
                } else if bits == 2 {
                    simd_part_mask_v4_done(cur, m, vp, lt, 1, 0, 2, 3);
                } else {
                    simd_part_mask_v4_done(cur, m, vp, lt, 0, 1, 2, 3);
                }
            } else if bits < 6 {
                if bits == 4 {
                    simd_part_mask_v4_done(cur, m, vp, lt, 2, 0, 1, 3);
                } else {
                    simd_part_mask_v4_done(cur, m, vp, lt, 0, 2, 1, 3);
                }
            } else if bits == 6 {
                simd_part_mask_v4_done(cur, m, vp, lt, 1, 2, 0, 3);
            } else {
                simd_part_mask_v4_done(cur, m, vp, lt, 0, 1, 2, 3);
            }
        } else if bits < 12 {
            if bits < 10 {
                if bits == 8 {
                    simd_part_mask_v4_done(cur, m, vp, lt, 3, 0, 1, 2);
                } else {
                    simd_part_mask_v4_done(cur, m, vp, lt, 0, 3, 1, 2);
                }
            } else if bits == 10 {
                simd_part_mask_v4_done(cur, m, vp, lt, 1, 3, 0, 2);
            } else {
                simd_part_mask_v4_done(cur, m, vp, lt, 0, 1, 3, 2);
            }
        } else if bits < 14 {
            if bits == 12 {
                simd_part_mask_v4_done(cur, m, vp, lt, 2, 3, 0, 1);
            } else {
                simd_part_mask_v4_done(cur, m, vp, lt, 0, 2, 3, 1);
            }
        } else if bits == 14 {
            simd_part_mask_v4_done(cur, m, vp, lt, 1, 2, 3, 0);
        } else {
            simd_part_mask_v4_done(cur, m, vp, lt, 0, 1, 2, 3);
        }
    };
    return (vp, lt);
}

@always_inline
const fn simd_part_mask_v4_16<T: SimdInt>(cur: Simd<T, 4>, m: Mask<4>) (Simd<T, 4>, usize)
    ensures |res| res.1 <= 4
    ensures |res| simd_seq(res.0).len() == 4
    ensures |res| seq_perm(simd_seq(res.0), simd_seq(cur))
    ensures |res| mask_lane_ok(cur, m, res.0[0], 0 < res.1)
    ensures |res| mask_lane_ok(cur, m, res.0[1], 1 < res.1)
    ensures |res| mask_lane_ok(cur, m, res.0[2], 2 < res.1)
    ensures |res| mask_lane_ok(cur, m, res.0[3], 3 < res.1)
    panics if false
{
    let bits = m.to_bits() as usize;
    let lt = (unsafe SIMD_POP4[bits]) as usize;
    let perm = unsafe load_unaligned::<u8, 8>((&SIMD_PERM4_16[0]) as *const u8 + bits.wrapping_mul(8));
    let vp = swizzle_or_zero(cur.bitcast::<u8, 8>(), perm).bitcast::<T, 4>();

    assert lt <= 4 && simd_seq(vp).len() == 4 && seq_perm(simd_seq(vp), simd_seq(cur)) && mask_lane_ok(
        cur,
        m,
        vp[0],
        0 < lt,
    ) && mask_lane_ok(cur, m, vp[1], 1 < lt) && mask_lane_ok(cur, m, vp[2], 2 < lt) && mask_lane_ok(
        cur,
        m,
        vp[3],
        3 < lt,
    ) by {
        if bits < 8 {
            if bits < 4 {
                if bits < 2 {
                    if bits == 0 {
                        simd_part_mask_v4_done(cur, m, vp, lt, 0, 1, 2, 3);
                    } else {
                        simd_part_mask_v4_done(cur, m, vp, lt, 0, 1, 2, 3);
                    }
                } else if bits == 2 {
                    simd_part_mask_v4_done(cur, m, vp, lt, 1, 0, 2, 3);
                } else {
                    simd_part_mask_v4_done(cur, m, vp, lt, 0, 1, 2, 3);
                }
            } else if bits < 6 {
                if bits == 4 {
                    simd_part_mask_v4_done(cur, m, vp, lt, 2, 0, 1, 3);
                } else {
                    simd_part_mask_v4_done(cur, m, vp, lt, 0, 2, 1, 3);
                }
            } else if bits == 6 {
                simd_part_mask_v4_done(cur, m, vp, lt, 1, 2, 0, 3);
            } else {
                simd_part_mask_v4_done(cur, m, vp, lt, 0, 1, 2, 3);
            }
        } else if bits < 12 {
            if bits < 10 {
                if bits == 8 {
                    simd_part_mask_v4_done(cur, m, vp, lt, 3, 0, 1, 2);
                } else {
                    simd_part_mask_v4_done(cur, m, vp, lt, 0, 3, 1, 2);
                }
            } else if bits == 10 {
                simd_part_mask_v4_done(cur, m, vp, lt, 1, 3, 0, 2);
            } else {
                simd_part_mask_v4_done(cur, m, vp, lt, 0, 1, 3, 2);
            }
        } else if bits < 14 {
            if bits == 12 {
                simd_part_mask_v4_done(cur, m, vp, lt, 2, 3, 0, 1);
            } else {
                simd_part_mask_v4_done(cur, m, vp, lt, 0, 2, 3, 1);
            }
        } else if bits == 14 {
            simd_part_mask_v4_done(cur, m, vp, lt, 1, 2, 3, 0);
        } else {
            simd_part_mask_v4_done(cur, m, vp, lt, 0, 1, 2, 3);
        }
    };
    return (vp, lt);
}

interface SimdPartMask4<T: SimdElement> {
    const fn part_mask(cur: Simd<T, 4>, m: Mask<4>) (Simd<T, 4>, usize)
        ensures |res| res.1 <= 4
        ensures |res| simd_seq(res.0).len() == 4
        ensures |res| seq_perm(simd_seq(res.0), simd_seq(cur))
        ensures |res| mask_lane_ok(cur, m, res.0[0], 0 < res.1)
        ensures |res| mask_lane_ok(cur, m, res.0[1], 1 < res.1)
        ensures |res| mask_lane_ok(cur, m, res.0[2], 2 < res.1)
        ensures |res| mask_lane_ok(cur, m, res.0[3], 3 < res.1)
        panics if false;
}

// 4-lane `SimdPartMask4` compressor for 32-bit element vectors using 4-bit mask lookup tables.
struct SimdPartMask32 {}

extend<T: SimdElement> SimdPartMask32 as SimdPartMask4<T> {
    @always_inline
    pub const fn part_mask(cur: Simd<T, 4>, m: Mask<4>) (Simd<T, 4>, usize) {
        return simd_part_mask_v4_32(cur, m);
    }
}

// 4-lane `SimdPartMask4` compressor for 16-bit element vectors using 4-bit mask lookup tables.
struct SimdPartMask16 {}

extend<T: SimdInt> SimdPartMask16 as SimdPartMask4<T> {
    @always_inline
    pub const fn part_mask(cur: Simd<T, 4>, m: Mask<4>) (Simd<T, 4>, usize) {
        return simd_part_mask_v4_16(cur, m);
    }
}

@always_inline
const fn simd_part_one_v4<
    T: SimdElement + Ord + Copy,
    K: SimdMax,
    O: SimdOrder<T, K, 4>,
    M: SimdPartMask4<T>,
    const STRICT: usize
>(cur: Simd<T, 4>, pv_key: Simd<K, 4>, ord: O) (Simd<T, 4>, usize)
    requires pv_key[1] == pv_key[0] && pv_key[2] == pv_key[0] && pv_key[3] == pv_key[0]
    ensures |res| res.1 <= 4
    ensures |res| simd_seq(res.0).len() == 4
    ensures |res| seq_perm(simd_seq(res.0), simd_seq(cur))
    ensures |res| STRICT != 0 ==> forall i in 0..res.1 as int {
        key_lt_val(O::to_key_spec(simd_seq(res.0)[i]), pv_key[0])
    }
    ensures |res| STRICT != 0 ==> forall i in res.1 as int..4 {
        !key_lt_val(O::to_key_spec(simd_seq(res.0)[i]), pv_key[0])
    }
    ensures |res| STRICT == 0 ==> forall i in 0..res.1 as int {
        !key_lt_val(pv_key[0], O::to_key_spec(simd_seq(res.0)[i]))
    }
    ensures |res| STRICT == 0 ==> forall i in res.1 as int..4 {
        key_lt_val(pv_key[0], O::to_key_spec(simd_seq(res.0)[i]))
    }
    panics if false
{
    let ck = ord.v_to_key(cur);
    let m = if STRICT != 0 {
        ck.less_than(pv_key)
    } else {
        ck.less_equal(pv_key)
    };
    let (vp, lt) = M::part_mask(cur, m);
    simd_v4_part_range::<T, K, O, STRICT>(vp, lt, pv_key[0]);
    return (vp, lt);
}

spec fn part_left<T: Ord>(x: T, piv: T, strict: usize) bool {
    return if strict != 0 {
        T::less(&x, &piv)
    } else {
        !T::less(&piv, &x)
    };
}

spec fn part_bag<T>(s: Seq<T>, lo: int, wl: int, rl: int, rr: int, wr: int, hi: int, buf: Seq<T>) Seq<T>
    requires 0 <= lo && lo <= wl && wl <= rl && rl <= rr && rr <= wr && wr <= hi && hi <= s.len()
{
    return s.subrange(lo, wl).concat(s.subrange(rl, rr)).concat(buf).concat(s.subrange(wr, hi));
}

lemma simd_v4_key_to_part_left<T: SimdElement + Ord + Copy, K: SimdMax, O: SimdOrder<T, K, 4>, const STRICT: usize>(
    vp: Simd<T, 4>,
    lt: usize,
    piv: T,
    pk0: K,
    ord: O,
)
    requires lt <= 4 && pk0 == O::to_key_spec(piv)
    requires STRICT != 0 ==> forall i in 0..lt as int { key_lt_val(O::to_key_spec(simd_seq(vp)[i]), pk0) }
    requires STRICT != 0 ==> forall i in lt as int..4 { !key_lt_val(O::to_key_spec(simd_seq(vp)[i]), pk0) }
    requires STRICT == 0 ==> forall i in 0..lt as int { !key_lt_val(pk0, O::to_key_spec(simd_seq(vp)[i])) }
    requires STRICT == 0 ==> forall i in lt as int..4 { key_lt_val(pk0, O::to_key_spec(simd_seq(vp)[i])) }
    ensures forall i in 0..lt as int { part_left(simd_seq(vp)[i], piv, STRICT) }
    ensures forall i in lt as int..4 { !part_left(simd_seq(vp)[i], piv, STRICT) }
{
    simd_seq_props(vp);
    let svp = simd_seq(vp);
    let mut i: int = 0;
    while i < 4
        invariant 0 <= i && i <= 4
        invariant forall q in 0..i { q < lt as int ==> part_left(svp[q], piv, STRICT) }
        invariant forall q in 0..i { q >= lt as int ==> !part_left(svp[q], piv, STRICT) }
        decreases 4 - i
    {
        let xi = svp[i];
        let ki = O::to_key_spec(xi);
        ord.key_lt(xi, piv, ki, pk0);
        ord.key_lt(piv, xi, pk0, ki);
        i += 1;
    }
}

lemma seq_count_subrange_split<T>(s: Seq<T>, a: int, b: int, c: int, x: T)
    requires 0 <= a && a <= b && b <= c && c <= s.len()
    ensures seq_count(s.subrange(a, c), x) == seq_count(s.subrange(a, b), x) + seq_count(s.subrange(b, c), x)
{
    let ab = s.subrange(a, b);
    let bc = s.subrange(b, c);
    let ac = s.subrange(a, c);
    assert ac == ab.concat(bc) by {};
    seq_count_eq(ac, ab.concat(bc), x);
    seq_count_concat(ab, bc, x);
}

lemma seq_count_part_bag<T>(s: Seq<T>, lo: int, wl: int, rl: int, rr: int, wr: int, hi: int, buf: Seq<T>, x: T)
    requires 0 <= lo && lo <= wl && wl <= rl && rl <= rr && rr <= wr && wr <= hi && hi <= s.len()
    ensures seq_count(part_bag(s, lo, wl, rl, rr, wr, hi, buf), x) == seq_count(s.subrange(lo, wl), x) + seq_count(
        s.subrange(rl, rr),
        x,
    ) + seq_count(buf, x) + seq_count(s.subrange(wr, hi), x)
{
    let a = s.subrange(lo, wl);
    let b = s.subrange(rl, rr);
    let d = s.subrange(wr, hi);
    seq_count_concat(a.concat(b).concat(buf), d, x);
    seq_count_concat(a.concat(b), buf, x);
    seq_count_concat(a, b, x);
}

lemma part_bag_len<T>(s: Seq<T>, lo: int, wl: int, rl: int, rr: int, wr: int, hi: int, buf: Seq<T>)
    requires 0 <= lo && lo <= wl && wl <= rl && rl <= rr && rr <= wr && wr <= hi && hi <= s.len()
    ensures part_bag(s, lo, wl, rl, rr, wr, hi, buf).len() == wl - lo + (rr - rl) + buf.len() + (hi - wr)
{}

lemma simd_seq4_eq_subrange<T: SimdElement>(s: Seq<T>, off: int, r: Simd<T, 4>)
    requires 0 <= off && off + 4 <= s.len()
    requires s[off] == r[0] && s[off + 1] == r[1] && s[off + 2] == r[2] && s[off + 3] == r[3]
    ensures simd_seq(r) == s.subrange(off, off + 4)
{
    simd_seq_props(r);
    let q = Seq::<T>::empty().push(r[0]).push(r[1]).push(r[2]).push(r[3]);
    assert simd_seq(r) == q by {};
    assert s.subrange(off, off + 4) == q by {};
}

lemma seq_perm_from_eq_outside_sub<T>(s1: Seq<T>, s0: Seq<T>, lo: int, hi: int)
    requires 0 <= lo && lo <= hi && hi <= s0.len() && s1.len() == s0.len()
    requires seq_eq_outside(s1, s0, lo, hi)
    requires seq_perm(s1.subrange(lo, hi), s0.subrange(lo, hi))
    ensures seq_perm(s1, s0)
{
    assert s1.take(lo) == s0.take(lo) by {};
    assert s1.skip(hi) == s0.skip(hi) by {};
    assert s1 == s1.take(lo).concat(s1.subrange(lo, hi)).concat(s1.skip(hi)) by {};
    assert s0 == s0.take(lo).concat(s0.subrange(lo, hi)).concat(s0.skip(hi)) by {};
    seq_perm_refl(s0.take(lo));
    seq_perm_refl(s0.skip(hi));
    seq_perm_concat(s1.take(lo), s1.subrange(lo, hi), s0.take(lo), s0.subrange(lo, hi));
    seq_perm_concat(
        s1.take(lo).concat(s1.subrange(lo, hi)),
        s1.skip(hi),
        s0.take(lo).concat(s0.subrange(lo, hi)),
        s0.skip(hi),
    );
}

lemma seq_eq_at<T>(a: Seq<T>, b: Seq<T>, i: int)
    requires a == b && 0 <= i && i < a.len()
    ensures a[i] == b[i]
{}

lemma part_left_extend_left<T: Ord, const STRICT: usize>(
    sb: Seq<T>,
    sn: Seq<T>,
    vp_s: Seq<T>,
    lo: int,
    wl: int,
    lt: int,
    piv: T,
)
    requires 0 <= lo && lo <= wl && 0 <= lt && wl + lt <= sn.len() && sb.len() == sn.len() && lt <= vp_s.len()
    requires sn.subrange(lo, wl) == sb.subrange(lo, wl)
    requires sn.subrange(wl, wl + lt) == vp_s.take(lt)
    requires forall a in lo..wl { part_left(sb[a], piv, STRICT) }
    requires forall i in 0..lt { part_left(vp_s[i], piv, STRICT) }
    ensures forall a in lo..wl + lt { part_left(sn[a], piv, STRICT) }
{
    let mut k: int = lo;
    while k < wl + lt
        invariant lo <= k && k <= wl + lt
        invariant forall a in lo..k { part_left(sn[a], piv, STRICT) }
        decreases wl + lt - k
    {
        if k < wl {
            seq_eq_at(sn.subrange(lo, wl), sb.subrange(lo, wl), k - lo);
        } else {
            seq_eq_at(sn.subrange(wl, wl + lt), vp_s.take(lt), k - wl);
        }
        k += 1;
    }
}

lemma part_left_extend_right<T: Ord, const STRICT: usize>(
    sb: Seq<T>,
    sn: Seq<T>,
    vp_s: Seq<T>,
    wr: int,
    hi: int,
    lt: int,
    piv: T,
)
    requires 0 <= lt && lt <= vp_s.len() && vp_s.len() - lt <= wr && wr <= hi && hi <= sn.len() && sb.len() == sn.len()
    requires sn.subrange(wr, hi) == sb.subrange(wr, hi)
    requires sn.subrange(wr - (vp_s.len() - lt), wr) == vp_s.skip(lt)
    requires forall b in wr..hi { !part_left(sb[b], piv, STRICT) }
    requires forall i in lt..vp_s.len() as int { !part_left(vp_s[i], piv, STRICT) }
    ensures forall b in wr - (vp_s.len() - lt)..hi { !part_left(sn[b], piv, STRICT) }
{
    let wr2 = wr - (vp_s.len() - lt);
    let mut k: int = wr2;
    while k < hi
        invariant wr2 <= k && k <= hi
        invariant forall b in wr2..k { !part_left(sn[b], piv, STRICT) }
        decreases hi - k
    {
        if k < wr {
            seq_eq_at(sn.subrange(wr2, wr), vp_s.skip(lt), k - wr2);
        } else {
            seq_eq_at(sn.subrange(wr, hi), sb.subrange(wr, hi), k - wr);
        }
        k += 1;
    }
}

lemma part_left_extend_same<T: Ord, const STRICT: usize>(sn: Seq<T>, vp_s: Seq<T>, lo: int, wl: int, lt: int, piv: T)
    requires 0 <= lo && lo <= wl && 0 <= lt && wl + lt <= sn.len() && lt <= vp_s.len()
    requires sn.subrange(wl, wl + lt) == vp_s.take(lt)
    requires forall a in lo..wl { part_left(sn[a], piv, STRICT) }
    requires forall i in 0..lt { part_left(vp_s[i], piv, STRICT) }
    ensures forall a in lo..wl + lt { part_left(sn[a], piv, STRICT) }
{
    part_left_extend_left::<T, STRICT>(sn, sn, vp_s, lo, wl, lt, piv);
}

lemma part_left_extend_right_same<T: Ord, const STRICT: usize>(
    sn: Seq<T>,
    vp_s: Seq<T>,
    wr: int,
    hi: int,
    lt: int,
    piv: T,
)
    requires 0 <= lt && lt <= vp_s.len() && vp_s.len() - lt <= wr && wr <= hi && hi <= sn.len()
    requires sn.subrange(wr - (vp_s.len() - lt), wr) == vp_s.skip(lt)
    requires forall b in wr..hi { !part_left(sn[b], piv, STRICT) }
    requires forall i in lt..vp_s.len() as int { !part_left(vp_s[i], piv, STRICT) }
    ensures forall b in wr - (vp_s.len() - lt)..hi { !part_left(sn[b], piv, STRICT) }
{
    part_left_extend_right::<T, STRICT>(sn, sn, vp_s, wr, hi, lt, piv);
}

lemma part_left_unpack<T: Ord, const STRICT: usize>(sn: Seq<T>, lo: int, mid: int, hi: int, piv: T)
    requires 0 <= lo && lo <= mid && mid <= hi && hi <= sn.len()
    requires forall a in lo..mid { part_left(sn[a], piv, STRICT) }
    requires forall b in mid..hi { !part_left(sn[b], piv, STRICT) }
    ensures STRICT != 0 ==> forall a in lo..mid { T::less(&sn[a], &piv) }
    ensures STRICT != 0 ==> forall b in mid..hi { !T::less(&sn[b], &piv) }
    ensures STRICT == 0 ==> forall a in lo..mid { !T::less(&piv, &sn[a]) }
    ensures STRICT == 0 ==> forall b in mid..hi { T::less(&piv, &sn[b]) }
{}

lemma seq_subrange_eq_outside<T>(a: Seq<T>, b: Seq<T>, wl: int, wr: int, p: int, q: int)
    requires a.len() == b.len() && 0 <= wl && wl <= wr && wr <= a.len()
    requires 0 <= p && p <= q && q <= a.len() && (q <= wl || wr <= p)
    requires seq_eq_outside(a, b, wl, wr)
    ensures a.subrange(p, q) == b.subrange(p, q)
{}

lemma seq_subrange_eq_mid<T>(a: Seq<T>, b: Seq<T>, m0: int, m1: int, p: int, q: int)
    requires a.len() == b.len() && 0 <= m0 && m0 <= p && p <= q && q <= m1 && m1 <= a.len()
    requires forall k in m0..m1 { a[k] == b[k] }
    ensures a.subrange(p, q) == b.subrange(p, q)
{}

lemma seq_subrange_take_eq<T>(s: Seq<T>, v: Seq<T>, start: int, k: int)
    requires 0 <= start && start + 4 <= s.len() && v.len() == 4 && 0 <= k && k <= 4
    requires s.subrange(start, start + 4) == v
    ensures s.subrange(start, start + k) == v.take(k)
{}

lemma seq_subrange_skip_eq<T>(s: Seq<T>, v: Seq<T>, end: int, k: int)
    requires 0 <= end - 4 && end <= s.len() && v.len() == 4 && 0 <= k && k <= 4
    requires s.subrange(end - 4, end) == v
    ensures s.subrange(end - (4 - k), end) == v.skip(k)
{}

lemma seq_concat4_subrange<T>(s: Seq<T>, off: int, a: Seq<T>, b: Seq<T>, c: Seq<T>, d: Seq<T>)
    requires 0 <= off && off + 16 <= s.len()
    requires a == s.subrange(off, off + 4)
    requires b == s.subrange(off + 4, off + 8)
    requires c == s.subrange(off + 8, off + 12)
    requires d == s.subrange(off + 12, off + 16)
    ensures a.concat(b).concat(c).concat(d) == s.subrange(off, off + 16)
{
    assert a.concat(b) == s.subrange(off, off + 8) by {};
    assert a.concat(b).concat(c) == s.subrange(off, off + 12) by {};
}

lemma seq_concat8_chunk<T>(
    a0: Seq<T>,
    a1: Seq<T>,
    a2: Seq<T>,
    a3: Seq<T>,
    b0: Seq<T>,
    b1: Seq<T>,
    b2: Seq<T>,
    b3: Seq<T>,
    buf: Seq<T>,
    i: int,
)
    requires a0.len() == 4 && a1.len() == 4 && a2.len() == 4 && a3.len() == 4
    requires b0.len() == 4 && b1.len() == 4 && b2.len() == 4 && b3.len() == 4
    requires buf == a0.concat(a1).concat(a2).concat(a3).concat(b0.concat(b1).concat(b2).concat(b3))
    requires 0 <= i && i <= 7
    ensures i == 0 ==> a0 == buf.skip(0).take(4)
    ensures i == 1 ==> a1 == buf.skip(4).take(4)
    ensures i == 2 ==> a2 == buf.skip(8).take(4)
    ensures i == 3 ==> a3 == buf.skip(12).take(4)
    ensures i == 4 ==> b0 == buf.skip(16).take(4)
    ensures i == 5 ==> b1 == buf.skip(20).take(4)
    ensures i == 6 ==> b2 == buf.skip(24).take(4)
    ensures i == 7 ==> b3 == buf.skip(28)
{
    let a01 = a0.concat(a1);
    let a012 = a01.concat(a2);
    let bl = a012.concat(a3);
    let b01 = b0.concat(b1);
    let b012 = b01.concat(b2);
    let br = b012.concat(b3);
    assert buf == bl.concat(br) && bl.len() == 16 && br.len() == 16 by {};
    if i == 0 {
        assert buf.skip(0).take(4) == a0 by {};
    } else if i == 1 {
        assert buf.skip(4).take(4) == a1 by {};
    } else if i == 2 {
        assert buf.skip(8).take(4) == a2 by {};
    } else if i == 3 {
        assert buf.skip(12).take(4) == a3 by {};
    } else if i == 4 {
        assert buf.skip(16).take(4) == b0 by {};
    } else if i == 5 {
        assert buf.skip(20).take(4) == b1 by {};
    } else if i == 6 {
        assert buf.skip(24).take(4) == b2 by {};
    } else {
        assert buf.skip(28) == b3 by {};
    }
}

lemma buf8_chunk_eq<T: SimdElement>(bufs: [Simd<T, 4>; 7], r3: Simd<T, 4>, buf: Seq<T>, i: usize)
    requires buf == simd_seq(bufs[0]).concat(simd_seq(bufs[1])).concat(simd_seq(bufs[2])).concat(simd_seq(bufs[3])).concat(
        simd_seq(bufs[4]).concat(simd_seq(bufs[5])).concat(simd_seq(bufs[6])).concat(simd_seq(r3)),
    )
    requires i <= 7
    ensures i < 7 ==> simd_seq(bufs[i]) == buf.skip(4 * i as int).take(4)
    ensures i == 7 ==> simd_seq(r3) == buf.skip(28)
{
    simd_seq_props(bufs[0]);
    simd_seq_props(bufs[1]);
    simd_seq_props(bufs[2]);
    simd_seq_props(bufs[3]);
    simd_seq_props(bufs[4]);
    simd_seq_props(bufs[5]);
    simd_seq_props(bufs[6]);
    simd_seq_props(r3);
    seq_concat8_chunk(
        simd_seq(bufs[0]),
        simd_seq(bufs[1]),
        simd_seq(bufs[2]),
        simd_seq(bufs[3]),
        simd_seq(bufs[4]),
        simd_seq(bufs[5]),
        simd_seq(bufs[6]),
        simd_seq(r3),
        buf,
        i as int,
    );
}

lemma seq_count_vp4<T>(v: Seq<T>, c: Seq<T>, lt: int, x: T)
    requires v.len() == 4 && 0 <= lt && lt <= 4 && seq_perm(v, c)
    ensures seq_count(v.take(lt), x) + seq_count(v.skip(lt), x) == seq_count(c, x)
{
    seq_count_subrange_split(v, 0, lt, 4, x);
    seq_count_eq(v.subrange(0, 4), v, x);
    seq_count_eq(v.subrange(0, lt), v.take(lt), x);
    seq_count_eq(v.subrange(lt, 4), v.skip(lt), x);
    seq_perm_count(v, c, x);
}

lemma part_bag_empty_mid_perm<T>(
    s: Seq<T>,
    target: Seq<T>,
    lo: int,
    wl: int,
    rl: int,
    rr: int,
    wr: int,
    hi: int,
    buf: Seq<T>,
)
    requires 0 <= lo && lo <= wl && wl <= rl && rl == rr && rr <= wr && wr <= hi && hi <= s.len()
    requires seq_perm(part_bag(s, lo, wl, rl, rr, wr, hi, buf), target)
    ensures seq_perm(part_bag(s, lo, wl, wl, wl, wr, hi, buf), target)
{
    assert s.subrange(wl, wl) == s.subrange(rl, rr) by {};
    assert part_bag(s, lo, wl, wl, wl, wr, hi, buf) == part_bag(s, lo, wl, rl, rr, wr, hi, buf) by {};
    seq_eq_sorted_perm_only(target, part_bag(s, lo, wl, wl, wl, wr, hi, buf), part_bag(s, lo, wl, rl, rr, wr, hi, buf));
    seq_perm_sym(target, part_bag(s, lo, wl, wl, wl, wr, hi, buf));
}

lemma part_bag_buf_skip_perm<T>(s: Seq<T>, target: Seq<T>, lo: int, wl: int, wr: int, hi: int, buf: Seq<T>, i: int)
    requires 0 <= lo && lo <= wl && wl <= wr && wr <= hi && hi <= s.len()
    requires 0 <= i && 4 * (i + 1) <= buf.len()
    requires seq_perm(part_bag(s, lo, wl, wl, wl, wr, hi, buf.skip(4 * i).skip(4)), target)
    ensures seq_perm(part_bag(s, lo, wl, wl, wl, wr, hi, buf.skip(4 * (i + 1))), target)
{
    assert buf.skip(4 * (i + 1)) == buf.skip(4 * i).skip(4) by {};

    assert part_bag(s, lo, wl, wl, wl, wr, hi, buf.skip(4 * (i + 1))) == part_bag(
        s,
        lo,
        wl,
        wl,
        wl,
        wr,
        hi,
        buf.skip(4 * i).skip(4),
    ) by {};
    seq_eq_sorted_perm_only(
        target,
        part_bag(s, lo, wl, wl, wl, wr, hi, buf.skip(4 * (i + 1))),
        part_bag(s, lo, wl, wl, wl, wr, hi, buf.skip(4 * i).skip(4)),
    );
    seq_perm_sym(target, part_bag(s, lo, wl, wl, wl, wr, hi, buf.skip(4 * (i + 1))));
}

lemma seq_update2_props<T>(sb: Seq<T>, sn: Seq<T>, wl: int, wr: int, xv: T)
    requires 0 <= wl && wl + 2 <= wr && wr <= sb.len()
    requires sn == sb.update(wl, xv).update(wr - 1, xv)
    ensures sn.len() == sb.len()
    ensures seq_eq_outside(sn, sb, wl, wr)
    ensures forall k in wl + 1..wr - 1 { sn[k] == sb[k] }
    ensures sn[wl] == xv && sn[wr - 1] == xv
    ensures sn.subrange(wl, wl + 1) == Seq::<T>::empty().push(xv)
    ensures sn.subrange(wr - 1, wr) == Seq::<T>::empty().push(xv)
{
    assert sn.subrange(wl, wl + 1) == Seq::<T>::empty().push(xv) by {};
    assert sn.subrange(wr - 1, wr) == Seq::<T>::empty().push(xv) by {};
}

lemma part_bag_init<T>(s: Seq<T>, lo: int, hi: int, k: int, buf: Seq<T>)
    requires 0 <= lo && 0 <= k && lo + 2 * k <= hi && hi <= s.len()
    requires buf == s.subrange(lo, lo + k).concat(s.subrange(hi - k, hi))
    ensures seq_perm(part_bag(s, lo, lo, lo + k, hi - k, hi, hi, buf), s.subrange(lo, hi))
{
    let bag = part_bag(s, lo, lo, lo + k, hi - k, hi, hi, buf);
    let full = s.subrange(lo, hi);
    part_bag_len(s, lo, lo, lo + k, hi - k, hi, hi, buf);
    let n = bag.len() as int;
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n
        invariant forall q in 0..i {
            seq_count(bag, bag[q]) == seq_count(full, bag[q]) && seq_count(bag, full[q]) == seq_count(full, full[q])
        }
        decreases n - i
    {
        let x = bag[i];
        seq_count_part_bag(s, lo, lo, lo + k, hi - k, hi, hi, buf, x);
        seq_count_eq(buf, s.subrange(lo, lo + k).concat(s.subrange(hi - k, hi)), x);
        seq_count_concat(s.subrange(lo, lo + k), s.subrange(hi - k, hi), x);
        seq_count_subrange_split(s, lo, lo + k, hi, x);
        seq_count_subrange_split(s, lo + k, hi - k, hi, x);
        let y = full[i];
        seq_count_part_bag(s, lo, lo, lo + k, hi - k, hi, hi, buf, y);
        seq_count_eq(buf, s.subrange(lo, lo + k).concat(s.subrange(hi - k, hi)), y);
        seq_count_concat(s.subrange(lo, lo + k), s.subrange(hi - k, hi), y);
        seq_count_subrange_split(s, lo, lo + k, hi, y);
        seq_count_subrange_split(s, lo + k, hi - k, hi, y);
        i += 1;
    }
    seq_perm_intro(bag, full);
}

@always_inline
const fn simd_load_v4_at<T: SimdElement + Copy>(v: []mut T, off: usize) Simd<T, 4>
    requires off <= v.len() && 4 <= v.len() - off
    ensures |r| simd_seq(r).len() == 4
    ensures |r| simd_seq(r) == v.view().subrange(off as int, off as int + 4)
    panics if false
{
    let r = unsafe load_unaligned::<T, 4>(v.ptr + off);
    simd_seq4_eq_subrange(v.view(), off as int, r);
    return r;
}

@always_inline
const fn simd_double_store_1<T: Copy>(v: []mut T, wl: usize, wr: usize, x: T)
    requires wl <= wr && wr <= v.len() && wr - wl >= 2
    ensures v.view().len() == old(v.view()).len()
    ensures v.view() == old(v.view()).update(wl as int, x).update(wr as int - 1, x)
    panics if false
{
    unsafe v.ptr[wl] = x;
    unsafe v.ptr[wr - 1] = x;
}

@always_inline
const fn simd_double_store_v4<T: SimdElement + Copy>(v: []mut T, wl: usize, wr: usize, vp: Simd<T, 4>)
    requires wl <= wr && wr <= v.len() && wr - wl >= 8
    ensures v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), wl as int, wr as int)
    ensures forall k in wl as int + 4..wr as int - 4 { v.view()[k] == old(v.view())[k] }
    ensures v.view().subrange(wl as int, wl as int + 4) == simd_seq(vp)
    ensures v.view().subrange(wr as int - 4, wr as int) == simd_seq(vp)
    panics if false
{
    ghost let s0 = v.view();
    simd_store_v4_at(v, wl, vp);
    ghost let s1 = v.view();
    simd_seq4_eq_subrange(s1, wl as int, vp);
    simd_store_v4_at(v, wr - 4, vp);
    simd_seq4_eq_subrange(v.view(), wr as int - 4, vp);
    seq_subrange_eq_outside(v.view(), s1, wr as int - 4, wr as int, wl as int, wl as int + 4);
    seq_eq_outside_widen(s1, s0, wl as int, wl as int + 4, wl as int, wr as int);
    seq_eq_outside_widen(v.view(), s1, wr as int - 4, wr as int, wl as int, wr as int);
    seq_eq_outside_trans(v.view(), s1, s0, wl as int, wr as int);
}

@always_inline
const fn simd_store4_left_v4<T: SimdElement + Copy>(
    v: []mut T,
    wl: usize,
    vp0: Simd<T, 4>,
    lt0: usize,
    vp1: Simd<T, 4>,
    lt1: usize,
    vp2: Simd<T, 4>,
    lt2: usize,
    vp3: Simd<T, 4>,
    lt3: usize,
) usize
    requires wl <= v.len() && 16 <= v.len() - wl
    requires lt0 <= 4 && lt1 <= 4 && lt2 <= 4 && lt3 <= 4
    ensures |wl4| wl4 == wl + lt0 + lt1 + lt2 + lt3
    ensures v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), wl as int, wl as int + 16)
    ensures v.view().subrange(wl as int, wl as int + lt0 as int) == simd_seq(vp0).take(lt0 as int)
    ensures v.view().subrange(wl as int + lt0 as int, wl as int + (lt0 + lt1) as int) == simd_seq(vp1).take(lt1 as int)
    ensures v.view().subrange(wl as int + (lt0 + lt1) as int, wl as int + (lt0 + lt1 + lt2) as int) == simd_seq(vp2).take(
        lt2 as int,
    )
    ensures v.view().subrange(wl as int + (lt0 + lt1 + lt2) as int, wl as int + (lt0 + lt1 + lt2 + lt3) as int) == simd_seq(
        vp3,
    ).take(lt3 as int)
    panics if false
{
    ghost let s0 = v.view();
    let wl1 = wl + lt0;
    let wl2 = wl1 + lt1;
    let wl3 = wl2 + lt2;
    let wl4 = wl3 + lt3;

    simd_store_v4_at(v, wl, vp0);
    ghost let s1 = v.view();
    simd_seq4_eq_subrange(s1, wl as int, vp0);
    seq_subrange_take_eq(s1, simd_seq(vp0), wl as int, lt0 as int);
    seq_eq_outside_widen(s1, s0, wl as int, wl as int + 4, wl as int, wl as int + 16);

    simd_store_v4_at(v, wl1, vp1);
    ghost let s2 = v.view();
    simd_seq4_eq_subrange(s2, wl1 as int, vp1);
    seq_subrange_take_eq(s2, simd_seq(vp1), wl1 as int, lt1 as int);
    seq_subrange_eq_outside(s2, s1, wl1 as int, wl1 as int + 4, wl as int, wl1 as int);
    seq_eq_outside_widen(s2, s1, wl1 as int, wl1 as int + 4, wl as int, wl as int + 16);
    seq_eq_outside_trans(s2, s1, s0, wl as int, wl as int + 16);

    simd_store_v4_at(v, wl2, vp2);
    ghost let s3 = v.view();
    simd_seq4_eq_subrange(s3, wl2 as int, vp2);
    seq_subrange_take_eq(s3, simd_seq(vp2), wl2 as int, lt2 as int);
    seq_subrange_eq_outside(s3, s2, wl2 as int, wl2 as int + 4, wl as int, wl1 as int);
    seq_subrange_eq_outside(s3, s2, wl2 as int, wl2 as int + 4, wl1 as int, wl2 as int);
    seq_eq_outside_widen(s3, s2, wl2 as int, wl2 as int + 4, wl as int, wl as int + 16);
    seq_eq_outside_trans(s3, s2, s0, wl as int, wl as int + 16);

    simd_store_v4_at(v, wl3, vp3);
    ghost let s4 = v.view();
    simd_seq4_eq_subrange(s4, wl3 as int, vp3);
    seq_subrange_take_eq(s4, simd_seq(vp3), wl3 as int, lt3 as int);
    seq_subrange_eq_outside(s4, s3, wl3 as int, wl3 as int + 4, wl as int, wl1 as int);
    seq_subrange_eq_outside(s4, s3, wl3 as int, wl3 as int + 4, wl1 as int, wl2 as int);
    seq_subrange_eq_outside(s4, s3, wl3 as int, wl3 as int + 4, wl2 as int, wl3 as int);
    seq_eq_outside_widen(s4, s3, wl3 as int, wl3 as int + 4, wl as int, wl as int + 16);
    seq_eq_outside_trans(s4, s3, s0, wl as int, wl as int + 16);
    return wl4;
}

@always_inline
const fn simd_store4_right_v4<T: SimdElement + Copy>(
    v: []mut T,
    wr: usize,
    vp0: Simd<T, 4>,
    lt0: usize,
    vp1: Simd<T, 4>,
    lt1: usize,
    vp2: Simd<T, 4>,
    lt2: usize,
    vp3: Simd<T, 4>,
    lt3: usize,
) usize
    requires 16 <= wr && wr <= v.len()
    requires lt0 <= 4 && lt1 <= 4 && lt2 <= 4 && lt3 <= 4
    ensures |wr4| wr4 == wr - (16 - (lt0 + lt1 + lt2 + lt3))
    ensures v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), wr as int - 16, wr as int)
    ensures v.view().subrange(wr as int - (4 - lt0 as int), wr as int) == simd_seq(vp0).skip(lt0 as int)
    ensures v.view().subrange(wr as int - (8 - (lt0 + lt1) as int), wr as int - (4 - lt0 as int)) == simd_seq(vp1).skip(
        lt1 as int,
    )
    ensures v.view().subrange(wr as int - (12 - (lt0 + lt1 + lt2) as int), wr as int - (8 - (lt0 + lt1) as int)) == simd_seq(
        vp2,
    ).skip(lt2 as int)
    ensures v.view().subrange(
        wr as int - (16 - (lt0 + lt1 + lt2 + lt3) as int),
        wr as int - (12 - (lt0 + lt1 + lt2) as int),
    ) == simd_seq(vp3).skip(lt3 as int)
    panics if false
{
    ghost let s0 = v.view();
    let wr1 = wr - (4 - lt0);
    let wr2 = wr1 - (4 - lt1);
    let wr3 = wr2 - (4 - lt2);
    let wr4 = wr3 - (4 - lt3);

    simd_store_v4_at(v, wr - 4, vp0);
    ghost let s1 = v.view();
    simd_seq4_eq_subrange(s1, wr as int - 4, vp0);
    seq_subrange_skip_eq(s1, simd_seq(vp0), wr as int, lt0 as int);
    seq_eq_outside_widen(s1, s0, wr as int - 4, wr as int, wr as int - 16, wr as int);

    simd_store_v4_at(v, wr1 - 4, vp1);
    ghost let s2 = v.view();
    simd_seq4_eq_subrange(s2, wr1 as int - 4, vp1);
    seq_subrange_skip_eq(s2, simd_seq(vp1), wr1 as int, lt1 as int);
    seq_subrange_eq_outside(s2, s1, wr1 as int - 4, wr1 as int, wr1 as int, wr as int);
    seq_eq_outside_widen(s2, s1, wr1 as int - 4, wr1 as int, wr as int - 16, wr as int);
    seq_eq_outside_trans(s2, s1, s0, wr as int - 16, wr as int);

    simd_store_v4_at(v, wr2 - 4, vp2);
    ghost let s3 = v.view();
    simd_seq4_eq_subrange(s3, wr2 as int - 4, vp2);
    seq_subrange_skip_eq(s3, simd_seq(vp2), wr2 as int, lt2 as int);
    seq_subrange_eq_outside(s3, s2, wr2 as int - 4, wr2 as int, wr1 as int, wr as int);
    seq_subrange_eq_outside(s3, s2, wr2 as int - 4, wr2 as int, wr2 as int, wr1 as int);
    seq_eq_outside_widen(s3, s2, wr2 as int - 4, wr2 as int, wr as int - 16, wr as int);
    seq_eq_outside_trans(s3, s2, s0, wr as int - 16, wr as int);

    simd_store_v4_at(v, wr3 - 4, vp3);
    ghost let s4 = v.view();
    simd_seq4_eq_subrange(s4, wr3 as int - 4, vp3);
    seq_subrange_skip_eq(s4, simd_seq(vp3), wr3 as int, lt3 as int);
    seq_subrange_eq_outside(s4, s3, wr3 as int - 4, wr3 as int, wr1 as int, wr as int);
    seq_subrange_eq_outside(s4, s3, wr3 as int - 4, wr3 as int, wr2 as int, wr1 as int);
    seq_subrange_eq_outside(s4, s3, wr3 as int - 4, wr3 as int, wr3 as int, wr2 as int);
    seq_eq_outside_widen(s4, s3, wr3 as int - 4, wr3 as int, wr as int - 16, wr as int);
    seq_eq_outside_trans(s4, s3, s0, wr as int - 16, wr as int);
    return wr4;
}

@always_inline
const fn simd_batch4_store_v4<T: SimdElement + Copy>(
    v: []mut T,
    wl: usize,
    wr: usize,
    vp0: Simd<T, 4>,
    lt0: usize,
    vp1: Simd<T, 4>,
    lt1: usize,
    vp2: Simd<T, 4>,
    lt2: usize,
    vp3: Simd<T, 4>,
    lt3: usize,
) (usize, usize)
    requires wl <= wr && wr <= v.len() && wr - wl >= 32
    requires lt0 <= 4 && lt1 <= 4 && lt2 <= 4 && lt3 <= 4
    ensures |res| res.0 == wl + lt0 + lt1 + lt2 + lt3 && res.1 == wr - (16 - (lt0 + lt1 + lt2 + lt3))
    ensures v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), wl as int, wr as int)
    ensures forall k in wl as int + 16..wr as int - 16 { v.view()[k] == old(v.view())[k] }
    ensures v.view().subrange(wl as int, wl as int + lt0 as int) == simd_seq(vp0).take(lt0 as int)
    ensures v.view().subrange(wl as int + lt0 as int, wl as int + (lt0 + lt1) as int) == simd_seq(vp1).take(lt1 as int)
    ensures v.view().subrange(wl as int + (lt0 + lt1) as int, wl as int + (lt0 + lt1 + lt2) as int) == simd_seq(vp2).take(
        lt2 as int,
    )
    ensures v.view().subrange(wl as int + (lt0 + lt1 + lt2) as int, wl as int + (lt0 + lt1 + lt2 + lt3) as int) == simd_seq(
        vp3,
    ).take(lt3 as int)
    ensures v.view().subrange(wr as int - (4 - lt0 as int), wr as int) == simd_seq(vp0).skip(lt0 as int)
    ensures v.view().subrange(wr as int - (8 - (lt0 + lt1) as int), wr as int - (4 - lt0 as int)) == simd_seq(vp1).skip(
        lt1 as int,
    )
    ensures v.view().subrange(wr as int - (12 - (lt0 + lt1 + lt2) as int), wr as int - (8 - (lt0 + lt1) as int)) == simd_seq(
        vp2,
    ).skip(lt2 as int)
    ensures v.view().subrange(
        wr as int - (16 - (lt0 + lt1 + lt2 + lt3) as int),
        wr as int - (12 - (lt0 + lt1 + lt2) as int),
    ) == simd_seq(vp3).skip(lt3 as int)
    panics if false
{
    ghost let s0 = v.view();
    let wl4 = simd_store4_left_v4(v, wl, vp0, lt0, vp1, lt1, vp2, lt2, vp3, lt3);
    ghost let s4 = v.view();
    let wr4 = simd_store4_right_v4(v, wr, vp0, lt0, vp1, lt1, vp2, lt2, vp3, lt3);
    ghost let s8 = v.view();
    seq_eq_outside_widen(s4, s0, wl as int, wl as int + 16, wl as int, wr as int);
    seq_eq_outside_widen(s8, s4, wr as int - 16, wr as int, wl as int, wr as int);
    seq_eq_outside_trans(s8, s4, s0, wl as int, wr as int);
    seq_subrange_eq_outside(s8, s4, wr as int - 16, wr as int, wl as int, wl as int + lt0 as int);
    seq_subrange_eq_outside(s8, s4, wr as int - 16, wr as int, wl as int + lt0 as int, wl as int + (lt0 + lt1) as int);
    seq_subrange_eq_outside(
        s8,
        s4,
        wr as int - 16,
        wr as int,
        wl as int + (lt0 + lt1) as int,
        wl as int + (lt0 + lt1 + lt2) as int,
    );
    seq_subrange_eq_outside(
        s8,
        s4,
        wr as int - 16,
        wr as int,
        wl as int + (lt0 + lt1 + lt2) as int,
        wl as int + (lt0 + lt1 + lt2 + lt3) as int,
    );
    return (wl4, wr4);
}

lemma seq_count_take_end<T>(sb: Seq<T>, rl: int, rr: int, k: int, take_l: bool, x: T)
    requires 0 <= rl && rl + k <= rr && rr <= sb.len() && k >= 0
    ensures seq_count(sb.subrange(rl, rr), x) == seq_count(
        sb.subrange(
            if take_l {
                rl + k
            } else {
                rl
            },
            if take_l {
                rr
            } else {
                rr - k
            },
        ),
        x,
    ) + seq_count(
        sb.subrange(
            if take_l {
                rl
            } else {
                rr - k
            },
            if take_l {
                rl + k
            } else {
                rr
            },
        ),
        x,
    )
{
    if take_l {
        seq_count_subrange_split(sb, rl, rl + k, rr, x);
    } else {
        seq_count_subrange_split(sb, rl, rr - k, rr, x);
    }
}

lemma part_step_bag_count_one<T>(
    sb: Seq<T>,
    sn: Seq<T>,
    lo: int,
    wl: int,
    rl: int,
    rr: int,
    wr: int,
    hi: int,
    buf: Seq<T>,
    take_l: bool,
    k: int,
    lt: int,
    x: T,
)
    requires 0 <= lo && lo <= wl && wl <= rl && rl + k <= rr && rr <= wr && wr <= hi && hi <= sb.len()
    requires sn.len() == sb.len() && k >= 0 && 0 <= lt && lt <= k
    requires rl - wl + (wr - rr) >= 2 * k && take_l == rl - wl <= wr - rr
    requires sn.subrange(lo, wl) == sb.subrange(lo, wl)
    requires sn.subrange(wr, hi) == sb.subrange(wr, hi)
    requires sn.subrange(
        if take_l {
            rl + k
        } else {
            rl
        },
        if take_l {
            rr
        } else {
            rr - k
        },
    ) == sb.subrange(
        if take_l {
            rl + k
        } else {
            rl
        },
        if take_l {
            rr
        } else {
            rr - k
        },
    )
    requires seq_perm(
        sn.subrange(wl, wl + lt).concat(sn.subrange(wr - (k - lt), wr)),
        sb.subrange(
            if take_l {
                rl
            } else {
                rr - k
            },
            if take_l {
                rl + k
            } else {
                rr
            },
        ),
    )
    ensures seq_count(
        part_bag(
            sn,
            lo,
            wl + lt,
            if take_l {
                rl + k
            } else {
                rl
            },
            if take_l {
                rr
            } else {
                rr - k
            },
            wr - (k - lt),
            hi,
            buf,
        ),
        x,
    ) == seq_count(part_bag(sb, lo, wl, rl, rr, wr, hi, buf), x)
{
    let mut rl2: int = rl;
    let mut rr2: int = rr - k;
    let mut src_lo: int = rr - k;
    let mut src_hi: int = rr;
    if take_l {
        rl2 = rl + k;
        rr2 = rr;
        src_lo = rl;
        src_hi = rl + k;
    }
    let wl2 = wl + lt;
    let wr2 = wr - (k - lt);
    seq_count_part_bag(sb, lo, wl, rl, rr, wr, hi, buf, x);
    seq_count_part_bag(sn, lo, wl2, rl2, rr2, wr2, hi, buf, x);
    seq_count_subrange_split(sn, lo, wl, wl2, x);
    seq_count_subrange_split(sn, wr2, wr, hi, x);
    seq_count_eq(sn.subrange(lo, wl), sb.subrange(lo, wl), x);
    seq_count_eq(sn.subrange(wr, hi), sb.subrange(wr, hi), x);
    seq_count_eq(sn.subrange(rl2, rr2), sb.subrange(rl2, rr2), x);
    seq_count_concat(sn.subrange(wl, wl2), sn.subrange(wr2, wr), x);
    seq_perm_count(sn.subrange(wl, wl2).concat(sn.subrange(wr2, wr)), sb.subrange(src_lo, src_hi), x);
    seq_count_take_end(sb, rl, rr, k, take_l, x);
}

lemma part_step_bag_perm<T>(
    sb: Seq<T>,
    sn: Seq<T>,
    lo: int,
    wl: int,
    rl: int,
    rr: int,
    wr: int,
    hi: int,
    buf: Seq<T>,
    take_l: bool,
    k: int,
    lt: int,
)
    requires 0 <= lo && lo <= wl && wl <= rl && rl + k <= rr && rr <= wr && wr <= hi && hi <= sb.len()
    requires sn.len() == sb.len() && k >= 0 && 0 <= lt && lt <= k
    requires rl - wl + (wr - rr) >= 2 * k && take_l == rl - wl <= wr - rr
    requires sn.subrange(lo, wl) == sb.subrange(lo, wl)
    requires sn.subrange(wr, hi) == sb.subrange(wr, hi)
    requires sn.subrange(
        if take_l {
            rl + k
        } else {
            rl
        },
        if take_l {
            rr
        } else {
            rr - k
        },
    ) == sb.subrange(
        if take_l {
            rl + k
        } else {
            rl
        },
        if take_l {
            rr
        } else {
            rr - k
        },
    )
    requires seq_perm(
        sn.subrange(wl, wl + lt).concat(sn.subrange(wr - (k - lt), wr)),
        sb.subrange(
            if take_l {
                rl
            } else {
                rr - k
            },
            if take_l {
                rl + k
            } else {
                rr
            },
        ),
    )
    ensures seq_perm(
        part_bag(
            sn,
            lo,
            wl + lt,
            if take_l {
                rl + k
            } else {
                rl
            },
            if take_l {
                rr
            } else {
                rr - k
            },
            wr - (k - lt),
            hi,
            buf,
        ),
        part_bag(sb, lo, wl, rl, rr, wr, hi, buf),
    )
{
    let mut rl2: int = rl;
    let mut rr2: int = rr - k;
    if take_l {
        rl2 = rl + k;
        rr2 = rr;
    }
    let wl2 = wl + lt;
    let wr2 = wr - (k - lt);
    let bag_old = part_bag(sb, lo, wl, rl, rr, wr, hi, buf);
    let bag_new = part_bag(sn, lo, wl2, rl2, rr2, wr2, hi, buf);
    part_bag_len(sb, lo, wl, rl, rr, wr, hi, buf);
    part_bag_len(sn, lo, wl2, rl2, rr2, wr2, hi, buf);
    let n = bag_new.len() as int;
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n
        invariant forall q in 0..i {
            seq_count(bag_new, bag_new[q]) == seq_count(bag_old, bag_new[q]) && seq_count(bag_new, bag_old[q]) == seq_count(
                bag_old,
                bag_old[q],
            )
        }
        decreases n - i
    {
        part_step_bag_count_one(sb, sn, lo, wl, rl, rr, wr, hi, buf, take_l, k, lt, bag_new[i]);
        part_step_bag_count_one(sb, sn, lo, wl, rl, rr, wr, hi, buf, take_l, k, lt, bag_old[i]);
        i += 1;
    }
    seq_perm_intro(bag_new, bag_old);
}

lemma seq_subrange_concat2<T>(s: Seq<T>, a: int, b: int, c: int)
    requires 0 <= a && a <= b && b <= c && c <= s.len()
    ensures s.subrange(a, b).concat(s.subrange(b, c)) == s.subrange(a, c)
{
    assert s.subrange(a, b).concat(s.subrange(b, c)).len() == c - a by {};
}

lemma seq_subrange_concat4<T>(s: Seq<T>, p0: int, p1: int, p2: int, p3: int, p4: int)
    requires 0 <= p0 && p0 <= p1 && p1 <= p2 && p2 <= p3 && p3 <= p4 && p4 <= s.len()
    ensures s.subrange(p0, p1).concat(s.subrange(p1, p2)).concat(s.subrange(p2, p3).concat(s.subrange(p3, p4))) == s.subrange(
        p0,
        p4,
    )
{
    seq_subrange_concat2(s, p0, p1, p2);
    seq_subrange_concat2(s, p2, p3, p4);
    seq_subrange_concat2(s, p0, p2, p4);
}

lemma seq_count_split4_one<T>(
    a0: Seq<T>,
    b0: Seq<T>,
    a1: Seq<T>,
    b1: Seq<T>,
    a2: Seq<T>,
    b2: Seq<T>,
    a3: Seq<T>,
    b3: Seq<T>,
    x: T,
)
    ensures seq_count(a0.concat(a1).concat(a2.concat(a3)).concat(b3.concat(b2).concat(b1.concat(b0))), x) == seq_count(
        a0.concat(b0).concat(a1.concat(b1)).concat(a2.concat(b2).concat(a3.concat(b3))),
        x,
    )
{
    let l01 = a0.concat(a1);
    let l23 = a2.concat(a3);
    let l = l01.concat(l23);
    let r32 = b3.concat(b2);
    let r10 = b1.concat(b0);
    let r = r32.concat(r10);
    seq_count_concat(l, r, x);
    seq_count_concat(l01, l23, x);
    seq_count_concat(a0, a1, x);
    seq_count_concat(a2, a3, x);
    seq_count_concat(r32, r10, x);
    seq_count_concat(b3, b2, x);
    seq_count_concat(b1, b0, x);
    let p0 = a0.concat(b0);
    let p1 = a1.concat(b1);
    let p2 = a2.concat(b2);
    let p3 = a3.concat(b3);
    let p01 = p0.concat(p1);
    let p23 = p2.concat(p3);
    seq_count_concat(p01, p23, x);
    seq_count_concat(p0, p1, x);
    seq_count_concat(p2, p3, x);
    seq_count_concat(a0, b0, x);
    seq_count_concat(a1, b1, x);
    seq_count_concat(a2, b2, x);
    seq_count_concat(a3, b3, x);
}

lemma seq_perm_split4<T>(a0: Seq<T>, b0: Seq<T>, a1: Seq<T>, b1: Seq<T>, a2: Seq<T>, b2: Seq<T>, a3: Seq<T>, b3: Seq<T>)
    ensures seq_perm(
        a0.concat(a1).concat(a2.concat(a3)).concat(b3.concat(b2).concat(b1.concat(b0))),
        a0.concat(b0).concat(a1.concat(b1)).concat(a2.concat(b2).concat(a3.concat(b3))),
    )
{
    let lhs = a0.concat(a1).concat(a2.concat(a3)).concat(b3.concat(b2).concat(b1.concat(b0)));
    let rhs = a0.concat(b0).concat(a1.concat(b1)).concat(a2.concat(b2).concat(a3.concat(b3)));
    let n = lhs.len() as int;
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n
        invariant forall q in 0..i {
            seq_count(lhs, lhs[q]) == seq_count(rhs, lhs[q]) && seq_count(lhs, rhs[q]) == seq_count(rhs, rhs[q])
        }
        decreases n - i
    {
        seq_count_split4_one(a0, b0, a1, b1, a2, b2, a3, b3, lhs[i]);
        seq_count_split4_one(a0, b0, a1, b1, a2, b2, a3, b3, rhs[i]);
        i += 1;
    }
    seq_perm_intro(lhs, rhs);
}

lemma part_step4_ok<T: SimdElement + Ord, const STRICT: usize>(
    sb: Seq<T>,
    sn: Seq<T>,
    s0: Seq<T>,
    bag0: Seq<T>,
    lo: int,
    wl: int,
    rl: int,
    rr: int,
    wr: int,
    hi: int,
    buf: Seq<T>,
    take_l: bool,
    cur: Simd<T, 4>,
    vp: Simd<T, 4>,
    lt: int,
    piv: T,
)
    requires 0 <= lo && lo <= wl && wl <= rl && rl + 4 <= rr && rr <= wr && wr <= hi && hi <= sb.len()
    requires sn.len() == sb.len() && sb.len() == s0.len() && 0 <= lt && lt <= 4
    requires rl - wl + (wr - rr) >= 8 && take_l == rl - wl <= wr - rr
    requires seq_eq_outside(sb, s0, lo, hi) && seq_eq_outside(sn, sb, wl, wr)
    requires forall k in wl + 4..wr - 4 { sn[k] == sb[k] }
    requires take_l ==> simd_seq(cur) == sb.subrange(rl, rl + 4)
    requires !take_l ==> simd_seq(cur) == sb.subrange(rr - 4, rr)
    requires sn.subrange(wl, wl + 4) == simd_seq(vp)
    requires sn.subrange(wr - 4, wr) == simd_seq(vp)
    requires seq_perm(simd_seq(vp), simd_seq(cur))
    requires seq_perm(part_bag(sb, lo, wl, rl, rr, wr, hi, buf), bag0)
    requires forall a in lo..wl { part_left(sb[a], piv, STRICT) }
    requires forall b in wr..hi { !part_left(sb[b], piv, STRICT) }
    requires forall i in 0..lt { part_left(simd_seq(vp)[i], piv, STRICT) }
    requires forall i in lt..4 { !part_left(simd_seq(vp)[i], piv, STRICT) }
    ensures seq_eq_outside(sn, s0, lo, hi)
    ensures seq_perm(
        part_bag(
            sn,
            lo,
            wl + lt,
            if take_l {
                rl + 4
            } else {
                rl
            },
            if take_l {
                rr
            } else {
                rr - 4
            },
            wr - (4 - lt),
            hi,
            buf,
        ),
        bag0,
    )
    ensures forall a in lo..wl + lt { part_left(sn[a], piv, STRICT) }
    ensures forall b in wr - (4 - lt)..hi { !part_left(sn[b], piv, STRICT) }
{
    simd_seq_props(cur);
    simd_seq_props(vp);
    let rl2 = if take_l {
        rl + 4
    } else {
        rl
    };
    let rr2 = if take_l {
        rr
    } else {
        rr - 4
    };
    let wl2 = wl + lt;
    let wr2 = wr - (4 - lt);
    seq_eq_outside_widen(sn, sb, wl, wr, lo, hi);
    seq_eq_outside_trans(sn, sb, s0, lo, hi);
    seq_subrange_eq_outside(sn, sb, wl, wr, lo, wl);
    seq_subrange_eq_outside(sn, sb, wl, wr, wr, hi);
    seq_subrange_eq_mid(sn, sb, wl + 4, wr - 4, rl2, rr2);
    seq_subrange_take_eq(sn, simd_seq(vp), wl, lt);
    seq_subrange_skip_eq(sn, simd_seq(vp), wr, lt);
    assert simd_seq(vp).take(lt).concat(simd_seq(vp).skip(lt)) == simd_seq(vp) by {};
    assert sn.subrange(wl, wl2).concat(sn.subrange(wr2, wr)) == simd_seq(vp) by {};
    part_step_bag_perm(sb, sn, lo, wl, rl, rr, wr, hi, buf, take_l, 4, lt);
    perm_trans_cf(part_bag(sn, lo, wl2, rl2, rr2, wr2, hi, buf), part_bag(sb, lo, wl, rl, rr, wr, hi, buf), bag0);
    part_left_extend_left::<T, STRICT>(sb, sn, simd_seq(vp), lo, wl, lt, piv);
    part_left_extend_right::<T, STRICT>(sb, sn, simd_seq(vp), wr, hi, lt, piv);
}

lemma part_step16_chunk_perm<T>(
    sb: Seq<T>,
    sn: Seq<T>,
    wl: int,
    wr: int,
    src_lo: int,
    c0: Seq<T>,
    c1: Seq<T>,
    c2: Seq<T>,
    c3: Seq<T>,
    v0: Seq<T>,
    lt0: int,
    v1: Seq<T>,
    lt1: int,
    v2: Seq<T>,
    lt2: int,
    v3: Seq<T>,
    lt3: int,
)
    requires 0 <= wl && wl + 16 <= wr && wr <= sn.len() && 0 <= src_lo && src_lo + 16 <= sb.len()
    requires 0 <= lt0 && lt0 <= 4 && 0 <= lt1 && lt1 <= 4 && 0 <= lt2 && lt2 <= 4 && 0 <= lt3 && lt3 <= 4
    requires v0.len() == 4 && v1.len() == 4 && v2.len() == 4 && v3.len() == 4
    requires c0 == sb.subrange(src_lo, src_lo + 4)
    requires c1 == sb.subrange(src_lo + 4, src_lo + 8)
    requires c2 == sb.subrange(src_lo + 8, src_lo + 12)
    requires c3 == sb.subrange(src_lo + 12, src_lo + 16)
    requires sn.subrange(wl, wl + lt0) == v0.take(lt0)
    requires sn.subrange(wl + lt0, wl + lt0 + lt1) == v1.take(lt1)
    requires sn.subrange(wl + lt0 + lt1, wl + lt0 + lt1 + lt2) == v2.take(lt2)
    requires sn.subrange(wl + lt0 + lt1 + lt2, wl + lt0 + lt1 + lt2 + lt3) == v3.take(lt3)
    requires sn.subrange(wr - (4 - lt0), wr) == v0.skip(lt0)
    requires sn.subrange(wr - (8 - lt0 - lt1), wr - (4 - lt0)) == v1.skip(lt1)
    requires sn.subrange(wr - (12 - lt0 - lt1 - lt2), wr - (8 - lt0 - lt1)) == v2.skip(lt2)
    requires sn.subrange(wr - (16 - lt0 - lt1 - lt2 - lt3), wr - (12 - lt0 - lt1 - lt2)) == v3.skip(lt3)
    requires seq_perm(v0, c0) && seq_perm(v1, c1) && seq_perm(v2, c2) && seq_perm(v3, c3)
    ensures seq_perm(
        sn.subrange(wl, wl + lt0 + lt1 + lt2 + lt3).concat(sn.subrange(wr - (16 - (lt0 + lt1 + lt2 + lt3)), wr)),
        sb.subrange(src_lo, src_lo + 16),
    )
{
    let wl1 = wl + lt0;
    let wl2 = wl1 + lt1;
    let wl3 = wl2 + lt2;
    let wl4 = wl3 + lt3;
    let wr1 = wr - (4 - lt0);
    let wr2 = wr1 - (4 - lt1);
    let wr3 = wr2 - (4 - lt2);
    let wr4 = wr3 - (4 - lt3);
    let a0 = v0.take(lt0);
    let b0 = v0.skip(lt0);
    let a1 = v1.take(lt1);
    let b1 = v1.skip(lt1);
    let a2 = v2.take(lt2);
    let b2 = v2.skip(lt2);
    let a3 = v3.take(lt3);
    let b3 = v3.skip(lt3);
    assert a0.concat(b0) == v0 && a1.concat(b1) == v1 && a2.concat(b2) == v2 && a3.concat(b3) == v3 by {};
    seq_subrange_concat4(sn, wl, wl1, wl2, wl3, wl4);
    seq_subrange_concat4(sn, wr4, wr3, wr2, wr1, wr);
    seq_subrange_concat4(sb, src_lo, src_lo + 4, src_lo + 8, src_lo + 12, src_lo + 16);
    seq_perm_split4(a0, b0, a1, b1, a2, b2, a3, b3);
    seq_perm_concat(v0, v1, c0, c1);
    seq_perm_concat(v2, v3, c2, c3);
    seq_perm_concat(v0.concat(v1), v2.concat(v3), c0.concat(c1), c2.concat(c3));
    seq_perm_trans(
        a0.concat(a1).concat(a2.concat(a3)).concat(b3.concat(b2).concat(b1.concat(b0))),
        v0.concat(v1).concat(v2.concat(v3)),
        c0.concat(c1).concat(c2.concat(c3)),
    );
}

lemma part_step16_ok<T: SimdElement + Ord, const STRICT: usize>(
    sb: Seq<T>,
    sn: Seq<T>,
    s0: Seq<T>,
    lo: int,
    wl: int,
    rl: int,
    rr: int,
    wr: int,
    hi: int,
    buf: Seq<T>,
    take_l: bool,
    c0: Simd<T, 4>,
    c1: Simd<T, 4>,
    c2: Simd<T, 4>,
    c3: Simd<T, 4>,
    vp0: Simd<T, 4>,
    lt0: int,
    vp1: Simd<T, 4>,
    lt1: int,
    vp2: Simd<T, 4>,
    lt2: int,
    vp3: Simd<T, 4>,
    lt3: int,
    piv: T,
)
    requires 0 <= lo && lo <= wl && wl <= rl && rl + 16 <= rr && rr <= wr && wr <= hi && hi <= sb.len()
    requires sn.len() == sb.len() && sb.len() == s0.len()
    requires 0 <= lt0 && lt0 <= 4 && 0 <= lt1 && lt1 <= 4 && 0 <= lt2 && lt2 <= 4 && 0 <= lt3 && lt3 <= 4
    requires rl - wl + (wr - rr) >= 32 && take_l == rl - wl <= wr - rr
    requires seq_eq_outside(sb, s0, lo, hi) && seq_eq_outside(sn, sb, wl, wr)
    requires forall k in wl + 16..wr - 16 { sn[k] == sb[k] }
    requires take_l ==> simd_seq(c0) == sb.subrange(rl, rl + 4)
    requires take_l ==> simd_seq(c1) == sb.subrange(rl + 4, rl + 8)
    requires take_l ==> simd_seq(c2) == sb.subrange(rl + 8, rl + 12)
    requires take_l ==> simd_seq(c3) == sb.subrange(rl + 12, rl + 16)
    requires !take_l ==> simd_seq(c0) == sb.subrange(rr - 16, rr - 12)
    requires !take_l ==> simd_seq(c1) == sb.subrange(rr - 12, rr - 8)
    requires !take_l ==> simd_seq(c2) == sb.subrange(rr - 8, rr - 4)
    requires !take_l ==> simd_seq(c3) == sb.subrange(rr - 4, rr)
    requires sn.subrange(wl, wl + lt0) == simd_seq(vp0).take(lt0)
    requires sn.subrange(wl + lt0, wl + lt0 + lt1) == simd_seq(vp1).take(lt1)
    requires sn.subrange(wl + lt0 + lt1, wl + lt0 + lt1 + lt2) == simd_seq(vp2).take(lt2)
    requires sn.subrange(wl + lt0 + lt1 + lt2, wl + lt0 + lt1 + lt2 + lt3) == simd_seq(vp3).take(lt3)
    requires sn.subrange(wr - (4 - lt0), wr) == simd_seq(vp0).skip(lt0)
    requires sn.subrange(wr - (8 - lt0 - lt1), wr - (4 - lt0)) == simd_seq(vp1).skip(lt1)
    requires sn.subrange(wr - (12 - lt0 - lt1 - lt2), wr - (8 - lt0 - lt1)) == simd_seq(vp2).skip(lt2)
    requires sn.subrange(wr - (16 - lt0 - lt1 - lt2 - lt3), wr - (12 - lt0 - lt1 - lt2)) == simd_seq(vp3).skip(lt3)
    requires seq_perm(simd_seq(vp0), simd_seq(c0)) && seq_perm(simd_seq(vp1), simd_seq(c1))
    requires seq_perm(simd_seq(vp2), simd_seq(c2)) && seq_perm(simd_seq(vp3), simd_seq(c3))
    requires seq_perm(part_bag(sb, lo, wl, rl, rr, wr, hi, buf), s0.subrange(lo, hi))
    requires forall a in lo..wl { part_left(sb[a], piv, STRICT) }
    requires forall b in wr..hi { !part_left(sb[b], piv, STRICT) }
    requires forall i in 0..lt0 { part_left(simd_seq(vp0)[i], piv, STRICT) }
    requires forall i in lt0..4 { !part_left(simd_seq(vp0)[i], piv, STRICT) }
    requires forall i in 0..lt1 { part_left(simd_seq(vp1)[i], piv, STRICT) }
    requires forall i in lt1..4 { !part_left(simd_seq(vp1)[i], piv, STRICT) }
    requires forall i in 0..lt2 { part_left(simd_seq(vp2)[i], piv, STRICT) }
    requires forall i in lt2..4 { !part_left(simd_seq(vp2)[i], piv, STRICT) }
    requires forall i in 0..lt3 { part_left(simd_seq(vp3)[i], piv, STRICT) }
    requires forall i in lt3..4 { !part_left(simd_seq(vp3)[i], piv, STRICT) }
    ensures seq_eq_outside(sn, s0, lo, hi)
    ensures seq_perm(
        part_bag(
            sn,
            lo,
            wl + lt0 + lt1 + lt2 + lt3,
            if take_l {
                rl + 16
            } else {
                rl
            },
            if take_l {
                rr
            } else {
                rr - 16
            },
            wr - (16 - (lt0 + lt1 + lt2 + lt3)),
            hi,
            buf,
        ),
        s0.subrange(lo, hi),
    )
    ensures forall a in lo..wl + lt0 + lt1 + lt2 + lt3 { part_left(sn[a], piv, STRICT) }
    ensures forall b in wr - (16 - (lt0 + lt1 + lt2 + lt3))..hi { !part_left(sn[b], piv, STRICT) }
{
    let wl4 = wl + lt0 + lt1 + lt2 + lt3;
    let wr4 = wr - (16 - (lt0 + lt1 + lt2 + lt3));
    seq_eq_outside_widen(sn, sb, wl, wr, lo, hi);
    seq_eq_outside_trans(sn, sb, s0, lo, hi);
    seq_subrange_eq_outside(sn, sb, wl, wr, lo, wl);
    seq_subrange_eq_outside(sn, sb, wl, wr, wr, hi);
    assert simd_seq(vp0).len() == 4 && simd_seq(vp1).len() == 4 && simd_seq(vp2).len() == 4 && simd_seq(vp3).len() == 4 by {
        simd_seq_props(vp0);
        simd_seq_props(vp1);
        simd_seq_props(vp2);
        simd_seq_props(vp3);
    };
    part_left_extend_left::<T, STRICT>(sb, sn, simd_seq(vp0), lo, wl, lt0, piv);
    part_left_extend_same::<T, STRICT>(sn, simd_seq(vp1), lo, wl + lt0, lt1, piv);
    part_left_extend_same::<T, STRICT>(sn, simd_seq(vp2), lo, wl + lt0 + lt1, lt2, piv);
    part_left_extend_same::<T, STRICT>(sn, simd_seq(vp3), lo, wl + lt0 + lt1 + lt2, lt3, piv);
    part_left_extend_right::<T, STRICT>(sb, sn, simd_seq(vp0), wr, hi, lt0, piv);
    part_left_extend_right_same::<T, STRICT>(sn, simd_seq(vp1), wr - (4 - lt0), hi, lt1, piv);
    part_left_extend_right_same::<T, STRICT>(sn, simd_seq(vp2), wr - (8 - lt0 - lt1), hi, lt2, piv);
    part_left_extend_right_same::<T, STRICT>(sn, simd_seq(vp3), wr - (12 - lt0 - lt1 - lt2), hi, lt3, piv);

    assert seq_perm(
        part_bag(
            sn,
            lo,
            wl4,
            if take_l {
                rl + 16
            } else {
                rl
            },
            if take_l {
                rr
            } else {
                rr - 16
            },
            wr4,
            hi,
            buf,
        ),
        s0.subrange(lo, hi),
    ) by {
        let mut rl2: int = rl;
        let mut rr2: int = rr - 16;
        let mut src_lo: int = rr - 16;
        if take_l {
            rl2 = rl + 16;
            rr2 = rr;
            src_lo = rl;
        }
        seq_subrange_eq_mid(sn, sb, wl + 16, wr - 16, rl2, rr2);
        part_step16_chunk_perm(
            sb,
            sn,
            wl,
            wr,
            src_lo,
            simd_seq(c0),
            simd_seq(c1),
            simd_seq(c2),
            simd_seq(c3),
            simd_seq(vp0),
            lt0,
            simd_seq(vp1),
            lt1,
            simd_seq(vp2),
            lt2,
            simd_seq(vp3),
            lt3,
        );
        part_step_bag_perm(sb, sn, lo, wl, rl, rr, wr, hi, buf, take_l, 16, lt0 + lt1 + lt2 + lt3);
        perm_trans_cf(
            part_bag(sn, lo, wl4, rl2, rr2, wr4, hi, buf),
            part_bag(sb, lo, wl, rl, rr, wr, hi, buf),
            s0.subrange(lo, hi),
        );
    };
}

lemma part_drain_one_perm<T>(
    sb: Seq<T>,
    sn: Seq<T>,
    lo: int,
    wl: int,
    wr: int,
    hi: int,
    buf: Seq<T>,
    cur_s: Seq<T>,
    vp_s: Seq<T>,
    lt: int,
)
    requires 0 <= lo && lo <= wl && wl + 8 <= wr && wr <= hi && hi <= sb.len()
    requires sn.len() == sb.len() && 0 <= lt && lt <= 4 && cur_s.len() == 4 && vp_s.len() == 4
    requires buf.len() == wr - wl && cur_s == buf.take(4)
    requires sn.subrange(lo, wl) == sb.subrange(lo, wl)
    requires sn.subrange(wr, hi) == sb.subrange(wr, hi)
    requires sn.subrange(wl, wl + lt) == vp_s.take(lt)
    requires sn.subrange(wr - (4 - lt), wr) == vp_s.skip(lt)
    requires seq_perm(vp_s, cur_s)
    ensures seq_perm(
        part_bag(sn, lo, wl + lt, wl + lt, wl + lt, wr - (4 - lt), hi, buf.skip(4)),
        part_bag(sb, lo, wl, wl, wl, wr, hi, buf),
    )
{
    let wl2 = wl + lt;
    let wr2 = wr - (4 - lt);
    let buf2 = buf.skip(4);
    let bag_old = part_bag(sb, lo, wl, wl, wl, wr, hi, buf);
    let bag_new = part_bag(sn, lo, wl2, wl2, wl2, wr2, hi, buf2);
    part_bag_len(sb, lo, wl, wl, wl, wr, hi, buf);
    part_bag_len(sn, lo, wl2, wl2, wl2, wr2, hi, buf2);
    let n = bag_new.len() as int;
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n
        invariant forall q in 0..i {
            seq_count(bag_new, bag_new[q]) == seq_count(bag_old, bag_new[q]) && seq_count(bag_new, bag_old[q]) == seq_count(
                bag_old,
                bag_old[q],
            )
        }
        decreases n - i
    {
        let mut step: int = 0;
        while step < 2
            invariant 0 <= step && step <= 2
            invariant step >= 1 ==> seq_count(bag_new, bag_new[i]) == seq_count(bag_old, bag_new[i])
            invariant step >= 2 ==> seq_count(bag_new, bag_old[i]) == seq_count(bag_old, bag_old[i])
            decreases 2 - step
        {
            let x = if step == 0 {
                bag_new[i]
            } else {
                bag_old[i]
            };
            seq_count_part_bag(sb, lo, wl, wl, wl, wr, hi, buf, x);
            seq_count_part_bag(sn, lo, wl2, wl2, wl2, wr2, hi, buf2, x);
            seq_count_subrange_split(sn, lo, wl, wl2, x);
            seq_count_subrange_split(sn, wr2, wr, hi, x);
            seq_count_eq(sn.subrange(lo, wl), sb.subrange(lo, wl), x);
            seq_count_eq(sn.subrange(wl, wl2), vp_s.take(lt), x);
            seq_count_eq(sn.subrange(wr2, wr), vp_s.skip(lt), x);
            seq_count_eq(sn.subrange(wr, hi), sb.subrange(wr, hi), x);
            seq_count_vp4(vp_s, cur_s, lt, x);
            seq_count_subrange_split(buf, 0, 4, buf.len(), x);
            seq_count_eq(buf.subrange(0, buf.len()), buf, x);
            seq_count_eq(buf.subrange(0, 4), cur_s, x);
            seq_count_eq(buf.subrange(4, buf.len()), buf2, x);
            step += 1;
        }
        i += 1;
    }
    seq_perm_intro(bag_new, bag_old);
}

lemma part_drain_final_perm<T>(
    sb: Seq<T>,
    sn: Seq<T>,
    lo: int,
    wl: int,
    wr: int,
    hi: int,
    buf: Seq<T>,
    cur_s: Seq<T>,
    vp_s: Seq<T>,
)
    requires 0 <= lo && lo <= wl && wl + 4 == wr && wr <= hi && hi <= sb.len()
    requires sn.len() == sb.len() && cur_s.len() == 4 && vp_s.len() == 4
    requires buf == cur_s && sn.subrange(wl, wr) == vp_s
    requires sn.subrange(lo, wl) == sb.subrange(lo, wl)
    requires sn.subrange(wr, hi) == sb.subrange(wr, hi)
    requires seq_perm(vp_s, cur_s)
    ensures seq_perm(sn.subrange(lo, hi), part_bag(sb, lo, wl, wl, wl, wr, hi, buf))
{
    let bag_old = part_bag(sb, lo, wl, wl, wl, wr, hi, buf);
    let sub_new = sn.subrange(lo, hi);
    part_bag_len(sb, lo, wl, wl, wl, wr, hi, buf);
    let n = sub_new.len() as int;
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n
        invariant forall q in 0..i {
            seq_count(sub_new, sub_new[q]) == seq_count(bag_old, sub_new[q]) && seq_count(sub_new, bag_old[q]) == seq_count(
                bag_old,
                bag_old[q],
            )
        }
        decreases n - i
    {
        let mut step: int = 0;
        while step < 2
            invariant 0 <= step && step <= 2
            invariant step >= 1 ==> seq_count(sub_new, sub_new[i]) == seq_count(bag_old, sub_new[i])
            invariant step >= 2 ==> seq_count(sub_new, bag_old[i]) == seq_count(bag_old, bag_old[i])
            decreases 2 - step
        {
            let x = if step == 0 {
                sub_new[i]
            } else {
                bag_old[i]
            };
            seq_count_part_bag(sb, lo, wl, wl, wl, wr, hi, buf, x);
            seq_count_subrange_split(sn, lo, wl, hi, x);
            seq_count_subrange_split(sn, wl, wr, hi, x);
            seq_count_eq(sn.subrange(lo, wl), sb.subrange(lo, wl), x);
            seq_count_eq(sn.subrange(wr, hi), sb.subrange(wr, hi), x);
            seq_count_eq(sn.subrange(wl, wr), vp_s, x);
            seq_count_eq(buf, cur_s, x);
            seq_perm_count(vp_s, cur_s, x);
            step += 1;
        }
        i += 1;
    }
    seq_perm_intro(sub_new, bag_old);
}

@always_inline
const fn simd_part_tail1_ord<T: SimdElement + Ord + Copy, K: SimdMax, O: SimdOrder<T, K, 4>, const STRICT: usize>(
    v: []mut T,
    lo: usize,
    wl0: usize,
    rl0: usize,
    rr0: usize,
    wr0: usize,
    hi: usize,
    piv: T,
    piv_k: K,
    ord: O,
) (usize, usize)
    requires lo <= wl0 && wl0 <= rl0 && rl0 <= rr0 && rr0 <= wr0 && wr0 <= hi && hi <= v.len()
    requires rl0 as int - wl0 as int + (wr0 as int - rr0 as int) >= 2
    requires piv_k == O::to_key_spec(piv)
    requires forall a in lo as int..wl0 as int { part_left(v.view()[a], piv, STRICT) }
    requires forall b in wr0 as int..hi as int { !part_left(v.view()[b], piv, STRICT) }
    ensures |res| lo <= res.0 && res.0 <= res.1 && res.1 <= hi && v.view().len() == old(v.view()).len()
    ensures |res| res.1 as int - res.0 as int == rl0 as int - wl0 as int + (wr0 as int - rr0 as int)
    ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures |res| seq_perm(
        part_bag(
            v.view(),
            lo as int,
            res.0 as int,
            res.0 as int,
            res.0 as int,
            res.1 as int,
            hi as int,
            Seq::<T>::empty(),
        ),
        part_bag(old(v.view()), lo as int, wl0 as int, rl0 as int, rr0 as int, wr0 as int, hi as int, Seq::<T>::empty()),
    )
    ensures |res| forall a in lo as int..res.0 as int { part_left(v.view()[a], piv, STRICT) }
    ensures |res| forall b in res.1 as int..hi as int { !part_left(v.view()[b], piv, STRICT) }
    panics if false
{
    ghost let s0 = v.view();
    ghost let empty_buf = Seq::<T>::empty();
    ghost let bag0 = part_bag(s0, lo as int, wl0 as int, rl0 as int, rr0 as int, wr0 as int, hi as int, empty_buf);
    seq_eq_outside_refl(s0, lo as int, hi as int);
    seq_perm_refl(bag0);
    let mut wl = wl0;
    let mut rl = rl0;
    let mut rr = rr0;
    let mut wr = wr0;
    while rl < rr
        invariant lo <= wl && wl <= rl && rl <= rr && rr <= wr && wr <= hi && hi <= v.len()
        invariant v.view().len() == s0.len()
        invariant rl as int - wl as int + (wr as int - rr as int) == rl0 as int - wl0 as int + (wr0 as int - rr0 as int)
        invariant seq_eq_outside(v.view(), s0, lo as int, hi as int)
        invariant seq_perm(
            part_bag(v.view(), lo as int, wl as int, rl as int, rr as int, wr as int, hi as int, empty_buf),
            bag0,
        )
        invariant forall a in lo as int..wl as int { part_left(v.view()[a], piv, STRICT) }
        invariant forall b in wr as int..hi as int { !part_left(v.view()[b], piv, STRICT) }
        decreases rr - rl
    {
        ghost let sb = v.view();
        ghost let rlc = rl;
        ghost let rrc = rr;
        let take_l = rl - wl <= wr - rr;
        let mut src: usize = 0;
        if take_l {
            src = rl;
            rl += 1;
        } else {
            src = rr - 1;
            rr -= 1;
        }
        let x = v[src];
        let xk = ord.to_key(x);
        ord.key_lt(x, piv, xk, piv_k);
        ord.key_lt(piv, x, piv_k, xk);
        let go_left = if STRICT != 0 {
            xk < piv_k
        } else {
            !(piv_k < xk)
        };
        let g: usize = if go_left {
            1
        } else {
            0
        };
        simd_double_store_1(v, wl, wr, x);
        ghost let sn = v.view();
        seq_update2_props(sb, sn, wl as int, wr as int, x);
        seq_eq_outside_widen(sn, sb, wl as int, wr as int, lo as int, hi as int);
        seq_eq_outside_trans(sn, sb, s0, lo as int, hi as int);
        seq_subrange_eq_outside(sn, sb, wl as int, wr as int, lo as int, wl as int);
        seq_subrange_eq_outside(sn, sb, wl as int, wr as int, wr as int, hi as int);
        seq_subrange_eq_mid(sn, sb, wl as int + 1, wr as int - 1, rl as int, rr as int);
        ghost let one = Seq::<T>::empty().push(x);
        assert sn.subrange(wl as int, wl as int + g as int) == one.take(g as int) by {};
        assert sn.subrange(wr as int - (1 - g as int), wr as int) == one.skip(g as int) by {};
        assert sn.subrange(wl as int, wl as int + g as int).concat(sn.subrange(wr as int - (1 - g as int), wr as int)) == one by {};
        assert take_l ==> sb.subrange(rlc as int, rlc as int + 1) == one by {};
        assert !take_l ==> sb.subrange(rrc as int - 1, rrc as int) == one by {};
        seq_perm_refl(one);
        part_step_bag_perm(
            sb,
            sn,
            lo as int,
            wl as int,
            rlc as int,
            rrc as int,
            wr as int,
            hi as int,
            empty_buf,
            take_l,
            1,
            g as int,
        );
        perm_trans_cf(
            part_bag(
                sn,
                lo as int,
                wl as int + g as int,
                rl as int,
                rr as int,
                wr as int - (1 - g as int),
                hi as int,
                empty_buf,
            ),
            part_bag(sb, lo as int, wl as int, rlc as int, rrc as int, wr as int, hi as int, empty_buf),
            bag0,
        );
        part_left_extend_left::<T, STRICT>(sb, sn, one, lo as int, wl as int, g as int, piv);
        part_left_extend_right::<T, STRICT>(sb, sn, one, wr as int, hi as int, g as int, piv);
        wl = wl + g;
        wr = wr - (1 - g);
    }
    part_bag_empty_mid_perm(v.view(), bag0, lo as int, wl as int, rl as int, rr as int, wr as int, hi as int, empty_buf);
    return (wl, wr);
}

lemma part_bag_add_buf_perm<T>(
    s1: Seq<T>,
    s0: Seq<T>,
    lo: int,
    wl1: int,
    wr1: int,
    wl0: int,
    rl0: int,
    rr0: int,
    wr0: int,
    hi: int,
    buf: Seq<T>,
)
    requires 0 <= lo && lo <= wl1 && wl1 <= wr1 && wr1 <= hi && hi <= s1.len()
    requires 0 <= lo && lo <= wl0 && wl0 <= rl0 && rl0 <= rr0 && rr0 <= wr0 && wr0 <= hi && hi <= s0.len()
    requires seq_perm(
        part_bag(s1, lo, wl1, wl1, wl1, wr1, hi, Seq::<T>::empty()),
        part_bag(s0, lo, wl0, rl0, rr0, wr0, hi, Seq::<T>::empty()),
    )
    ensures seq_perm(part_bag(s1, lo, wl1, wl1, wl1, wr1, hi, buf), part_bag(s0, lo, wl0, rl0, rr0, wr0, hi, buf))
{
    let a = part_bag(s1, lo, wl1, wl1, wl1, wr1, hi, buf);
    let b = part_bag(s0, lo, wl0, rl0, rr0, wr0, hi, buf);
    let ae = part_bag(s1, lo, wl1, wl1, wl1, wr1, hi, Seq::<T>::empty());
    let be = part_bag(s0, lo, wl0, rl0, rr0, wr0, hi, Seq::<T>::empty());
    part_bag_len(s1, lo, wl1, wl1, wl1, wr1, hi, buf);
    part_bag_len(s0, lo, wl0, rl0, rr0, wr0, hi, buf);
    part_bag_len(s1, lo, wl1, wl1, wl1, wr1, hi, Seq::<T>::empty());
    part_bag_len(s0, lo, wl0, rl0, rr0, wr0, hi, Seq::<T>::empty());
    let n = a.len() as int;
    let mut i: int = 0;
    while i < n
        invariant 0 <= i && i <= n
        invariant forall q in 0..i {
            seq_count(a, a[q]) == seq_count(b, a[q]) && seq_count(a, b[q]) == seq_count(b, b[q])
        }
        decreases n - i
    {
        let mut step: int = 0;
        while step < 2
            invariant 0 <= step && step <= 2
            invariant step >= 1 ==> seq_count(a, a[i]) == seq_count(b, a[i])
            invariant step >= 2 ==> seq_count(a, b[i]) == seq_count(b, b[i])
            decreases 2 - step
        {
            let x = if step == 0 {
                a[i]
            } else {
                b[i]
            };
            seq_count_part_bag(s1, lo, wl1, wl1, wl1, wr1, hi, buf, x);
            seq_count_part_bag(s0, lo, wl0, rl0, rr0, wr0, hi, buf, x);
            seq_count_part_bag(s1, lo, wl1, wl1, wl1, wr1, hi, Seq::<T>::empty(), x);
            seq_count_part_bag(s0, lo, wl0, rl0, rr0, wr0, hi, Seq::<T>::empty(), x);
            seq_perm_count(ae, be, x);
            step += 1;
        }
        i += 1;
    }
    seq_perm_intro(a, b);
}

@always_inline
const fn simd_part_scalar_ord<T: SimdElement + Ord + Copy, K: SimdMax, O: SimdOrder<T, K, 4>, const STRICT: usize>(
    v: []mut T,
    lo: usize,
    hi: usize,
    piv: T,
    ord: O,
) usize
    requires lo <= hi && hi <= v.len()
    ensures |mid| lo <= mid && mid <= hi && v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures seq_perm(v.view(), old(v.view()))
    ensures |mid| STRICT != 0 ==> forall a in lo as int..mid as int { T::less(&v.view()[a], &piv) }
    ensures |mid| STRICT != 0 ==> forall b in mid as int..hi as int { !T::less(&v.view()[b], &piv) }
    ensures |mid| STRICT == 0 ==> forall a in lo as int..mid as int { !T::less(&piv, &v.view()[a]) }
    ensures |mid| STRICT == 0 ==> forall b in mid as int..hi as int { T::less(&piv, &v.view()[b]) }
    panics if false
{
    ghost let s0 = v.view();
    seq_perm_refl(s0);
    seq_eq_outside_refl(s0, lo as int, hi as int);
    let piv_k = ord.to_key(piv);
    let mut w = lo;
    let mut i = lo;
    while i < hi
        invariant lo <= w && w <= i && i <= hi && hi <= v.len()
        invariant v.view().len() == s0.len() && piv_k == O::to_key_spec(piv)
        invariant seq_eq_outside(v.view(), s0, lo as int, hi as int)
        invariant seq_perm(v.view(), s0)
        invariant forall a in lo as int..w as int { part_left(v.view()[a], piv, STRICT) }
        invariant forall b in w as int..i as int { !part_left(v.view()[b], piv, STRICT) }
        decreases hi - i
    {
        let x = unsafe v.ptr[i];
        let xk = ord.to_key(x);
        let pk = piv_k;
        ord.key_lt(x, piv, xk, pk);
        ord.key_lt(piv, x, pk, xk);
        let go_l = if STRICT != 0 {
            xk < pk
        } else {
            !(pk < xk)
        };
        if go_l {
            ghost let sb = v.view();
            unsafe v.ptr[i] = unsafe v.ptr[w];
            unsafe v.ptr[w] = x;
            assert v.view() == sb.update(i as int, sb[w as int]).update(w as int, sb[i as int]) by {};
            seq_perm_swap(sb, i as int, w as int);
            perm_trans_cf(v.view(), sb, s0);
            seq_eq_outside_swap(sb, v.view(), lo as int, hi as int, i as int, w as int);
            seq_eq_outside_trans(v.view(), sb, s0, lo as int, hi as int);
            w = w.wrapping_add(1);
        }
        i += 1;
    }
    return w;
}

@always_inline
const fn simd_part_drain2_v4<
    T: SimdElement + Ord + Copy,
    K: SimdMax,
    O: SimdOrder<T, K, 4>,
    M: SimdPartMask4<T>,
    const STRICT: usize
>(
    v: []mut T,
    lo: usize,
    wl0: usize,
    wr0: usize,
    hi: usize,
    piv: T,
    pv: Simd<K, 4>,
    ord: O,
    l0: Simd<T, 4>,
    r0: Simd<T, 4>,
) usize
    requires lo <= wl0 && wl0 <= wr0 && wr0 - wl0 == 8 && wr0 <= hi && hi <= v.len()
    requires pv[0] == O::to_key_spec(piv) && pv[1] == pv[0] && pv[2] == pv[0] && pv[3] == pv[0]
    requires forall a in lo as int..wl0 as int { part_left(v.view()[a], piv, STRICT) }
    requires forall b in wr0 as int..hi as int { !part_left(v.view()[b], piv, STRICT) }
    ensures |mid| lo <= mid && mid <= hi && v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures seq_perm(
        v.view().subrange(lo as int, hi as int),
        part_bag(
            old(v.view()),
            lo as int,
            wl0 as int,
            wl0 as int,
            wl0 as int,
            wr0 as int,
            hi as int,
            simd_seq(l0).concat(simd_seq(r0)),
        ),
    )
    ensures |mid| STRICT != 0 ==> forall a in lo as int..mid as int { T::less(&v.view()[a], &piv) }
    ensures |mid| STRICT != 0 ==> forall b in mid as int..hi as int { !T::less(&v.view()[b], &piv) }
    ensures |mid| STRICT == 0 ==> forall a in lo as int..mid as int { !T::less(&piv, &v.view()[a]) }
    ensures |mid| STRICT == 0 ==> forall b in mid as int..hi as int { T::less(&piv, &v.view()[b]) }
    panics if false
{
    ghost let s0 = v.view();
    ghost let buf0 = simd_seq(l0).concat(simd_seq(r0));
    ghost let bag0 = part_bag(s0, lo as int, wl0 as int, wl0 as int, wl0 as int, wr0 as int, hi as int, buf0);
    seq_eq_outside_refl(s0, lo as int, hi as int);
    let (vp0, lt0) = simd_part_one_v4::<T, K, O, M, STRICT>(l0, pv, ord);
    simd_v4_key_to_part_left::<T, K, O, STRICT>(vp0, lt0, piv, pv[0], ord);
    simd_double_store_v4(v, wl0, wr0, vp0);
    ghost let s1 = v.view();
    assert simd_seq(l0) == buf0.take(4) by {
        simd_seq_props(l0);
        simd_seq_props(r0);
    };
    seq_subrange_eq_outside(s1, s0, wl0 as int, wr0 as int, lo as int, wl0 as int);
    seq_subrange_eq_outside(s1, s0, wl0 as int, wr0 as int, wr0 as int, hi as int);
    seq_subrange_take_eq(s1, simd_seq(vp0), wl0 as int, lt0 as int);
    seq_subrange_skip_eq(s1, simd_seq(vp0), wr0 as int, lt0 as int);
    part_drain_one_perm(
        s0,
        s1,
        lo as int,
        wl0 as int,
        wr0 as int,
        hi as int,
        buf0,
        simd_seq(l0),
        simd_seq(vp0),
        lt0 as int,
    );
    part_left_extend_left::<T, STRICT>(s0, s1, simd_seq(vp0), lo as int, wl0 as int, lt0 as int, piv);
    part_left_extend_right::<T, STRICT>(s0, s1, simd_seq(vp0), wr0 as int, hi as int, lt0 as int, piv);
    seq_eq_outside_widen(s1, s0, wl0 as int, wr0 as int, lo as int, hi as int);
    let wl = wl0 + lt0;
    let wr = wr0 - (4 - lt0);
    let (vp1, lt1) = simd_part_one_v4::<T, K, O, M, STRICT>(r0, pv, ord);
    simd_v4_key_to_part_left::<T, K, O, STRICT>(vp1, lt1, piv, pv[0], ord);
    simd_store_v4_at(v, wl, vp1);
    ghost let s2 = v.view();
    simd_seq4_eq_subrange(s2, wl as int, vp1);
    assert buf0.skip(4) == simd_seq(r0) by {
        simd_seq_props(l0);
        simd_seq_props(r0);
    };
    seq_subrange_eq_outside(s2, s1, wl as int, wr as int, lo as int, wl as int);
    seq_subrange_eq_outside(s2, s1, wl as int, wr as int, wr as int, hi as int);
    seq_subrange_take_eq(s2, simd_seq(vp1), wl as int, lt1 as int);
    seq_subrange_skip_eq(s2, simd_seq(vp1), wr as int, lt1 as int);
    part_drain_final_perm(s1, s2, lo as int, wl as int, wr as int, hi as int, buf0.skip(4), simd_seq(r0), simd_seq(vp1));
    perm_trans_cf(
        s2.subrange(lo as int, hi as int),
        part_bag(s1, lo as int, wl as int, wl as int, wl as int, wr as int, hi as int, buf0.skip(4)),
        bag0,
    );
    seq_eq_outside_widen(s2, s1, wl as int, wr as int, lo as int, hi as int);
    seq_eq_outside_trans(s2, s1, s0, lo as int, hi as int);
    part_left_extend_left::<T, STRICT>(s1, s2, simd_seq(vp1), lo as int, wl as int, lt1 as int, piv);
    part_left_extend_right::<T, STRICT>(s1, s2, simd_seq(vp1), wr as int, hi as int, lt1 as int, piv);
    let mid = wl + lt1;
    part_left_unpack::<T, STRICT>(v.view(), lo as int, mid as int, hi as int, piv);
    return mid;
}

@always_inline
const fn simd_part_drain8_v4<
    T: SimdElement + Ord + Copy,
    K: SimdMax,
    O: SimdOrder<T, K, 4>,
    M: SimdPartMask4<T>,
    const STRICT: usize
>(
    v: []mut T,
    lo: usize,
    wl0: usize,
    wr0: usize,
    hi: usize,
    piv: T,
    pv: Simd<K, 4>,
    ord: O,
    l0: Simd<T, 4>,
    l1: Simd<T, 4>,
    l2: Simd<T, 4>,
    l3: Simd<T, 4>,
    r0: Simd<T, 4>,
    r1: Simd<T, 4>,
    r2: Simd<T, 4>,
    r3: Simd<T, 4>,
) usize
    requires lo <= wl0 && wl0 <= wr0 && wr0 - wl0 == 32 && wr0 <= hi && hi <= v.len()
    requires pv[0] == O::to_key_spec(piv) && pv[1] == pv[0] && pv[2] == pv[0] && pv[3] == pv[0]
    requires forall a in lo as int..wl0 as int { part_left(v.view()[a], piv, STRICT) }
    requires forall b in wr0 as int..hi as int { !part_left(v.view()[b], piv, STRICT) }
    ensures |mid| lo <= mid && mid <= hi && v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures seq_perm(
        v.view().subrange(lo as int, hi as int),
        part_bag(
            old(v.view()),
            lo as int,
            wl0 as int,
            wl0 as int,
            wl0 as int,
            wr0 as int,
            hi as int,
            simd_seq(l0).concat(simd_seq(l1)).concat(simd_seq(l2)).concat(simd_seq(l3)).concat(
                simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2)).concat(simd_seq(r3)),
            ),
        ),
    )
    ensures |mid| STRICT != 0 ==> forall a in lo as int..mid as int { T::less(&v.view()[a], &piv) }
    ensures |mid| STRICT != 0 ==> forall b in mid as int..hi as int { !T::less(&v.view()[b], &piv) }
    ensures |mid| STRICT == 0 ==> forall a in lo as int..mid as int { !T::less(&piv, &v.view()[a]) }
    ensures |mid| STRICT == 0 ==> forall b in mid as int..hi as int { T::less(&piv, &v.view()[b]) }
    panics if false
{
    simd_seq_props(l0);
    simd_seq_props(l1);
    simd_seq_props(l2);
    simd_seq_props(l3);
    simd_seq_props(r0);
    simd_seq_props(r1);
    simd_seq_props(r2);
    simd_seq_props(r3);
    ghost let s0 = v.view();
    ghost let buf0 = simd_seq(l0).concat(simd_seq(l1)).concat(simd_seq(l2)).concat(simd_seq(l3)).concat(
        simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2)).concat(simd_seq(r3)),
    );
    ghost let bag0 = part_bag(s0, lo as int, wl0 as int, wl0 as int, wl0 as int, wr0 as int, hi as int, buf0);
    seq_eq_outside_refl(s0, lo as int, hi as int);
    seq_perm_refl(bag0);
    let bufs: [Simd<T, 4>; 7] = [l0, l1, l2, l3, r0, r1, r2];
    let mut wl = wl0;
    let mut wr = wr0;
    let mut i: usize = 0;
    while i < 7
        invariant i <= 7 && lo <= wl && wl <= wr && wr <= hi && hi <= v.len()
        invariant v.view().len() == s0.len()
        invariant wr as int - wl as int == 32 - 4 * i as int
        invariant seq_eq_outside(v.view(), s0, lo as int, hi as int)
        invariant seq_perm(
            part_bag(
                v.view(),
                lo as int,
                wl as int,
                wl as int,
                wl as int,
                wr as int,
                hi as int,
                buf0.skip(4 * i as int),
            ),
            bag0,
        )
        invariant forall a in lo as int..wl as int { part_left(v.view()[a], piv, STRICT) }
        invariant forall b in wr as int..hi as int { !part_left(v.view()[b], piv, STRICT) }
        decreases 7 - i
    {
        ghost let sb = v.view();
        let bi = bufs[i];
        let (vp, lt) = simd_part_one_v4::<T, K, O, M, STRICT>(bi, pv, ord);
        simd_v4_key_to_part_left::<T, K, O, STRICT>(vp, lt, piv, pv[0], ord);
        simd_double_store_v4(v, wl, wr, vp);
        ghost let sn = v.view();
        buf8_chunk_eq(bufs, r3, buf0, i);
        seq_subrange_eq_outside(sn, sb, wl as int, wr as int, lo as int, wl as int);
        seq_subrange_eq_outside(sn, sb, wl as int, wr as int, wr as int, hi as int);
        seq_subrange_take_eq(sn, simd_seq(vp), wl as int, lt as int);
        seq_subrange_skip_eq(sn, simd_seq(vp), wr as int, lt as int);
        part_drain_one_perm(
            sb,
            sn,
            lo as int,
            wl as int,
            wr as int,
            hi as int,
            buf0.skip(4 * i as int),
            simd_seq(bi),
            simd_seq(vp),
            lt as int,
        );
        perm_trans_cf(
            part_bag(
                sn,
                lo as int,
                wl as int + lt as int,
                wl as int + lt as int,
                wl as int + lt as int,
                wr as int - (4 - lt as int),
                hi as int,
                buf0.skip(4 * i as int).skip(4),
            ),
            part_bag(sb, lo as int, wl as int, wl as int, wl as int, wr as int, hi as int, buf0.skip(4 * i as int)),
            bag0,
        );
        part_bag_buf_skip_perm(
            sn,
            bag0,
            lo as int,
            wl as int + lt as int,
            wr as int - (4 - lt as int),
            hi as int,
            buf0,
            i as int,
        );
        seq_eq_outside_widen(sn, sb, wl as int, wr as int, lo as int, hi as int);
        seq_eq_outside_trans(sn, sb, s0, lo as int, hi as int);
        part_left_extend_left::<T, STRICT>(sb, sn, simd_seq(vp), lo as int, wl as int, lt as int, piv);
        part_left_extend_right::<T, STRICT>(sb, sn, simd_seq(vp), wr as int, hi as int, lt as int, piv);
        wl = wl.wrapping_add(lt);
        wr = wr.wrapping_sub(4usize.wrapping_sub(lt));
        i += 1;
    }
    ghost let sbf = v.view();
    let (vpf, ltf) = simd_part_one_v4::<T, K, O, M, STRICT>(r3, pv, ord);
    simd_v4_key_to_part_left::<T, K, O, STRICT>(vpf, ltf, piv, pv[0], ord);
    simd_store_v4_at(v, wl, vpf);
    ghost let snf = v.view();
    simd_seq4_eq_subrange(snf, wl as int, vpf);
    buf8_chunk_eq(bufs, r3, buf0, 7);
    seq_subrange_eq_outside(snf, sbf, wl as int, wr as int, lo as int, wl as int);
    seq_subrange_eq_outside(snf, sbf, wl as int, wr as int, wr as int, hi as int);
    seq_subrange_take_eq(snf, simd_seq(vpf), wl as int, ltf as int);
    seq_subrange_skip_eq(snf, simd_seq(vpf), wr as int, ltf as int);
    part_drain_final_perm(
        sbf,
        snf,
        lo as int,
        wl as int,
        wr as int,
        hi as int,
        buf0.skip(28),
        simd_seq(r3),
        simd_seq(vpf),
    );
    perm_trans_cf(
        snf.subrange(lo as int, hi as int),
        part_bag(sbf, lo as int, wl as int, wl as int, wl as int, wr as int, hi as int, buf0.skip(28)),
        bag0,
    );
    seq_eq_outside_widen(snf, sbf, wl as int, wr as int, lo as int, hi as int);
    seq_eq_outside_trans(snf, sbf, s0, lo as int, hi as int);
    part_left_extend_left::<T, STRICT>(sbf, snf, simd_seq(vpf), lo as int, wl as int, ltf as int, piv);
    part_left_extend_right::<T, STRICT>(sbf, snf, simd_seq(vpf), wr as int, hi as int, ltf as int, piv);
    let mid = wl + ltf;
    part_left_unpack::<T, STRICT>(v.view(), lo as int, mid as int, hi as int, piv);
    return mid;
}

@always_inline
const fn simd_part_tail4_and_1_v4<
    T: SimdElement + Ord + Copy,
    K: SimdMax,
    O: SimdOrder<T, K, 4>,
    M: SimdPartMask4<T>,
    const STRICT: usize
>(
    v: []mut T,
    lo: usize,
    wl0: usize,
    rl0: usize,
    rr0: usize,
    wr0: usize,
    hi: usize,
    piv: T,
    piv_k: K,
    pv: Simd<K, 4>,
    ord: O,
) (usize, usize)
    requires lo <= wl0 && wl0 <= rl0 && rl0 <= rr0 && rr0 <= wr0 && wr0 <= hi && hi <= v.len()
    requires rl0 as int - wl0 as int + (wr0 as int - rr0 as int) >= 8
    requires piv_k == O::to_key_spec(piv) && pv[0] == piv_k && pv[1] == piv_k && pv[2] == piv_k && pv[3] == piv_k
    requires forall a in lo as int..wl0 as int { part_left(v.view()[a], piv, STRICT) }
    requires forall b in wr0 as int..hi as int { !part_left(v.view()[b], piv, STRICT) }
    ensures |res| lo <= res.0 && res.0 <= res.1 && res.1 <= hi && v.view().len() == old(v.view()).len()
    ensures |res| res.1 as int - res.0 as int == rl0 as int - wl0 as int + (wr0 as int - rr0 as int)
    ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures |res| seq_perm(
        part_bag(
            v.view(),
            lo as int,
            res.0 as int,
            res.0 as int,
            res.0 as int,
            res.1 as int,
            hi as int,
            Seq::<T>::empty(),
        ),
        part_bag(old(v.view()), lo as int, wl0 as int, rl0 as int, rr0 as int, wr0 as int, hi as int, Seq::<T>::empty()),
    )
    ensures |res| forall a in lo as int..res.0 as int { part_left(v.view()[a], piv, STRICT) }
    ensures |res| forall b in res.1 as int..hi as int { !part_left(v.view()[b], piv, STRICT) }
    panics if false
{
    ghost let s0 = v.view();
    ghost let empty_buf = Seq::<T>::empty();
    ghost let bag0 = part_bag(s0, lo as int, wl0 as int, rl0 as int, rr0 as int, wr0 as int, hi as int, empty_buf);
    seq_eq_outside_refl(s0, lo as int, hi as int);
    seq_perm_refl(bag0);
    let mut wl = wl0;
    let mut rl = rl0;
    let mut rr = rr0;
    let mut wr = wr0;
    while rr - rl >= 4
        invariant lo <= wl && wl <= rl && rl <= rr && rr <= wr && wr <= hi && hi <= v.len()
        invariant v.view().len() == s0.len() && piv_k == O::to_key_spec(piv)
        invariant rl as int - wl as int + (wr as int - rr as int) == rl0 as int - wl0 as int + (wr0 as int - rr0 as int)
        invariant seq_eq_outside(v.view(), s0, lo as int, hi as int)
        invariant seq_perm(
            part_bag(v.view(), lo as int, wl as int, rl as int, rr as int, wr as int, hi as int, empty_buf),
            bag0,
        )
        invariant forall a in lo as int..wl as int { part_left(v.view()[a], piv, STRICT) }
        invariant forall b in wr as int..hi as int { !part_left(v.view()[b], piv, STRICT) }
        decreases rr - rl
    {
        ghost let sb = v.view();
        ghost let rl_i = rl;
        ghost let rr_i = rr;
        let take_l = rl - wl <= wr - rr;
        let src = if take_l {
            rl
        } else {
            rr - 4
        };
        let cur = simd_load_v4_at(v, src);
        rl = rl + if take_l {
            4
        } else {
            0
        };
        rr = rr - if take_l {
            0
        } else {
            4
        };
        let (vp, lt) = simd_part_one_v4::<T, K, O, M, STRICT>(cur, pv, ord);
        simd_v4_key_to_part_left::<T, K, O, STRICT>(vp, lt, piv, pv[0], ord);
        simd_double_store_v4(v, wl, wr, vp);
        part_step4_ok::<T, STRICT>(
            sb,
            v.view(),
            s0,
            bag0,
            lo as int,
            wl as int,
            rl_i as int,
            rr_i as int,
            wr as int,
            hi as int,
            empty_buf,
            take_l,
            cur,
            vp,
            lt as int,
            piv,
        );
        wl = wl + lt;
        wr = wr - (4 - lt);
    }
    ghost let st0 = v.view();
    let (wl1, wr1) = simd_part_tail1_ord::<T, K, O, STRICT>(v, lo, wl, rl, rr, wr, hi, piv, piv_k, ord);
    seq_eq_outside_trans(v.view(), st0, s0, lo as int, hi as int);
    perm_trans_cf(
        part_bag(v.view(), lo as int, wl1 as int, wl1 as int, wl1 as int, wr1 as int, hi as int, empty_buf),
        part_bag(st0, lo as int, wl as int, rl as int, rr as int, wr as int, hi as int, empty_buf),
        bag0,
    );
    return (wl1, wr1);
}

@always_inline
const fn simd_part_small_v4<
    T: SimdElement + Ord + Copy,
    K: SimdMax,
    O: SimdOrder<T, K, 4>,
    M: SimdPartMask4<T>,
    const STRICT: usize
>(v: []mut T, lo: usize, hi: usize, piv: T, ord: O) usize
    requires lo <= hi && hi <= v.len() && hi - lo >= 8
    ensures |mid| lo <= mid && mid <= hi && v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures seq_perm(v.view(), old(v.view()))
    ensures |mid| STRICT != 0 ==> forall a in lo as int..mid as int { T::less(&v.view()[a], &piv) }
    ensures |mid| STRICT != 0 ==> forall b in mid as int..hi as int { !T::less(&v.view()[b], &piv) }
    ensures |mid| STRICT == 0 ==> forall a in lo as int..mid as int { !T::less(&piv, &v.view()[a]) }
    ensures |mid| STRICT == 0 ==> forall b in mid as int..hi as int { T::less(&piv, &v.view()[b]) }
    panics if false
{
    ghost let s0 = v.view();
    seq_eq_outside_refl(s0, lo as int, hi as int);
    let piv_k = ord.to_key(piv);
    let pv = Simd::<K, 4>::splat(piv_k);
    let l0 = simd_load_v4_at(v, lo);
    let r0 = simd_load_v4_at(v, hi - 4);
    ghost let buf0 = simd_seq(l0).concat(simd_seq(r0));
    assert buf0 == s0.subrange(lo as int, lo as int + 4).concat(s0.subrange(hi as int - 4, hi as int)) by {
        simd_seq_props(l0);
        simd_seq_props(r0);
    };
    part_bag_init(s0, lo as int, hi as int, 4, buf0);
    let wl = lo;
    let rl = lo + 4;
    let rr = hi - 4;
    let wr = hi;
    ghost let st0 = v.view();
    let (wl1, wr1) = simd_part_tail4_and_1_v4::<T, K, O, M, STRICT>(v, lo, wl, rl, rr, wr, hi, piv, piv_k, pv, ord);
    ghost let sb0 = v.view();
    seq_eq_outside_trans(sb0, st0, s0, lo as int, hi as int);
    part_bag_add_buf_perm(
        sb0,
        st0,
        lo as int,
        wl1 as int,
        wr1 as int,
        wl as int,
        rl as int,
        rr as int,
        wr as int,
        hi as int,
        buf0,
    );
    perm_trans_cf(
        part_bag(sb0, lo as int, wl1 as int, wl1 as int, wl1 as int, wr1 as int, hi as int, buf0),
        part_bag(st0, lo as int, wl as int, rl as int, rr as int, wr as int, hi as int, buf0),
        s0.subrange(lo as int, hi as int),
    );
    let mid = simd_part_drain2_v4::<T, K, O, M, STRICT>(v, lo, wl1, wr1, hi, piv, pv, ord, l0, r0);
    seq_eq_outside_trans(v.view(), sb0, s0, lo as int, hi as int);
    perm_trans_cf(
        v.view().subrange(lo as int, hi as int),
        part_bag(sb0, lo as int, wl1 as int, wl1 as int, wl1 as int, wr1 as int, hi as int, buf0),
        s0.subrange(lo as int, hi as int),
    );
    seq_perm_from_eq_outside_sub(v.view(), s0, lo as int, hi as int);
    return mid;
}

@always_inline
const fn simd_part_large_v4<
    T: SimdElement + Ord + Copy,
    K: SimdMax,
    O: SimdOrder<T, K, 4>,
    M: SimdPartMask4<T>,
    const STRICT: usize
>(v: []mut T, lo: usize, hi: usize, piv: T, ord: O) usize
    requires lo <= hi && hi <= v.len() && hi - lo >= 32
    ensures |mid| lo <= mid && mid <= hi && v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures seq_perm(v.view(), old(v.view()))
    ensures |mid| STRICT != 0 ==> forall a in lo as int..mid as int { T::less(&v.view()[a], &piv) }
    ensures |mid| STRICT != 0 ==> forall b in mid as int..hi as int { !T::less(&v.view()[b], &piv) }
    ensures |mid| STRICT == 0 ==> forall a in lo as int..mid as int { !T::less(&piv, &v.view()[a]) }
    ensures |mid| STRICT == 0 ==> forall b in mid as int..hi as int { T::less(&piv, &v.view()[b]) }
    panics if false
{
    ghost let s0 = v.view();
    seq_eq_outside_refl(s0, lo as int, hi as int);
    let piv_k = ord.to_key(piv);
    let pv = Simd::<K, 4>::splat(piv_k);
    let l0 = simd_load_v4_at(v, lo);
    let l1 = simd_load_v4_at(v, lo + 4);
    let l2 = simd_load_v4_at(v, lo + 8);
    let l3 = simd_load_v4_at(v, lo + 12);
    let r0 = simd_load_v4_at(v, hi - 16);
    let r1 = simd_load_v4_at(v, hi - 12);
    let r2 = simd_load_v4_at(v, hi - 8);
    let r3 = simd_load_v4_at(v, hi - 4);
    ghost let bl = simd_seq(l0).concat(simd_seq(l1)).concat(simd_seq(l2)).concat(simd_seq(l3));
    ghost let br = simd_seq(r0).concat(simd_seq(r1)).concat(simd_seq(r2)).concat(simd_seq(r3));
    seq_concat4_subrange(s0, lo as int, simd_seq(l0), simd_seq(l1), simd_seq(l2), simd_seq(l3));
    seq_concat4_subrange(s0, hi as int - 16, simd_seq(r0), simd_seq(r1), simd_seq(r2), simd_seq(r3));
    ghost let buf0 = bl.concat(br);
    part_bag_init(s0, lo as int, hi as int, 16, buf0);
    let mut wl = lo;
    let mut rl = lo + 16;
    let mut rr = hi - 16;
    let mut wr = hi;

    while rr - rl >= 16
        invariant lo <= wl && wl <= rl && rl <= rr && rr <= wr && wr <= hi && hi <= v.len()
        invariant v.view().len() == s0.len() && piv_k == O::to_key_spec(piv)
        invariant rl as int - wl as int + (wr as int - rr as int) == 32
        invariant seq_eq_outside(v.view(), s0, lo as int, hi as int)
        invariant seq_perm(
            part_bag(v.view(), lo as int, wl as int, rl as int, rr as int, wr as int, hi as int, buf0),
            s0.subrange(lo as int, hi as int),
        )
        invariant forall a in lo as int..wl as int { part_left(v.view()[a], piv, STRICT) }
        invariant forall b in wr as int..hi as int { !part_left(v.view()[b], piv, STRICT) }
        decreases rr - rl
    {
        ghost let sb = v.view();
        ghost let rl0 = rl;
        ghost let rr0 = rr;
        let take_l = rl - wl <= wr - rr;
        let src = if take_l {
            rl
        } else {
            rr - 16
        };
        let c0 = simd_load_v4_at(v, src);
        let c1 = simd_load_v4_at(v, src + 4);
        let c2 = simd_load_v4_at(v, src + 8);
        let c3 = simd_load_v4_at(v, src + 12);
        rl = rl + if take_l {
            16
        } else {
            0
        };
        rr = rr - if take_l {
            0
        } else {
            16
        };
        let (vp0, lt0) = simd_part_one_v4::<T, K, O, M, STRICT>(c0, pv, ord);
        let (vp1, lt1) = simd_part_one_v4::<T, K, O, M, STRICT>(c1, pv, ord);
        let (vp2, lt2) = simd_part_one_v4::<T, K, O, M, STRICT>(c2, pv, ord);
        let (vp3, lt3) = simd_part_one_v4::<T, K, O, M, STRICT>(c3, pv, ord);
        simd_v4_key_to_part_left::<T, K, O, STRICT>(vp0, lt0, piv, pv[0], ord);
        simd_v4_key_to_part_left::<T, K, O, STRICT>(vp1, lt1, piv, pv[0], ord);
        simd_v4_key_to_part_left::<T, K, O, STRICT>(vp2, lt2, piv, pv[0], ord);
        simd_v4_key_to_part_left::<T, K, O, STRICT>(vp3, lt3, piv, pv[0], ord);
        let (wl4, wr4) = simd_batch4_store_v4(v, wl, wr, vp0, lt0, vp1, lt1, vp2, lt2, vp3, lt3);
        part_step16_ok::<T, STRICT>(
            sb,
            v.view(),
            s0,
            lo as int,
            wl as int,
            rl0 as int,
            rr0 as int,
            wr as int,
            hi as int,
            buf0,
            take_l,
            c0,
            c1,
            c2,
            c3,
            vp0,
            lt0 as int,
            vp1,
            lt1 as int,
            vp2,
            lt2 as int,
            vp3,
            lt3 as int,
            piv,
        );
        wl = wl4;
        wr = wr4;
    }
    ghost let st0 = v.view();
    let (wl1, wr1) = simd_part_tail4_and_1_v4::<T, K, O, M, STRICT>(v, lo, wl, rl, rr, wr, hi, piv, piv_k, pv, ord);
    ghost let sb0 = v.view();
    seq_eq_outside_trans(sb0, st0, s0, lo as int, hi as int);
    part_bag_add_buf_perm(
        sb0,
        st0,
        lo as int,
        wl1 as int,
        wr1 as int,
        wl as int,
        rl as int,
        rr as int,
        wr as int,
        hi as int,
        buf0,
    );
    perm_trans_cf(
        part_bag(sb0, lo as int, wl1 as int, wl1 as int, wl1 as int, wr1 as int, hi as int, buf0),
        part_bag(st0, lo as int, wl as int, rl as int, rr as int, wr as int, hi as int, buf0),
        s0.subrange(lo as int, hi as int),
    );
    let mid = simd_part_drain8_v4::<T, K, O, M, STRICT>(
        v,
        lo,
        wl1,
        wr1,
        hi,
        piv,
        pv,
        ord,
        l0,
        l1,
        l2,
        l3,
        r0,
        r1,
        r2,
        r3,
    );
    seq_eq_outside_trans(v.view(), sb0, s0, lo as int, hi as int);
    perm_trans_cf(
        v.view().subrange(lo as int, hi as int),
        part_bag(sb0, lo as int, wl1 as int, wl1 as int, wl1 as int, wr1 as int, hi as int, buf0),
        s0.subrange(lo as int, hi as int),
    );
    seq_perm_from_eq_outside_sub(v.view(), s0, lo as int, hi as int);
    return mid;
}

const fn simd_partition_v4<
    T: SimdElement + Ord + Copy,
    K: SimdMax,
    O: SimdOrder<T, K, 4>,
    M: SimdPartMask4<T>,
    const STRICT: usize
>(v: []mut T, lo: usize, hi: usize, piv: T, ord: O) usize
    requires lo <= hi && hi <= v.len()
    ensures |mid| lo <= mid && mid <= hi && v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures seq_perm(v.view(), old(v.view()))
    ensures |mid| STRICT != 0 ==> forall a in lo as int..mid as int { T::less(&v.view()[a], &piv) }
    ensures |mid| STRICT != 0 ==> forall b in mid as int..hi as int { !T::less(&v.view()[b], &piv) }
    ensures |mid| STRICT == 0 ==> forall a in lo as int..mid as int { !T::less(&piv, &v.view()[a]) }
    ensures |mid| STRICT == 0 ==> forall b in mid as int..hi as int { T::less(&piv, &v.view()[b]) }
    panics if false
{
    let n = hi.wrapping_sub(lo);
    if n < 32 {
        if n < 8 {
            return simd_part_scalar_ord::<T, K, O, STRICT>(v, lo, hi, piv, ord);
        }
        return simd_part_small_v4::<T, K, O, M, STRICT>(v, lo, hi, piv, ord);
    }
    return simd_part_large_v4::<T, K, O, M, STRICT>(v, lo, hi, piv, ord);
}

interface SimdSortKernel<T: Ord + Copy>: Copy {
    spec fn small_max_spec() usize;
    fn small_max(self: Self) usize
        ensures |r| r == Self::small_max_spec() && r >= 2;
    fn sort_small(self: Self, v: []mut T, lo: usize, hi: usize)
        requires lo <= hi && hi <= v.len() && hi - lo <= Self::small_max_spec()
        ensures v.view().len() == old(v.view()).len()
        ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
        ensures seq_perm(v.view(), old(v.view()))
        ensures seq_sorted_range::<T, OrdLess<T>>(v.view(), lo as int, hi as int);
    fn is_sorted_range(self: Self, v: []mut T, lo: usize, hi: usize) bool
        requires lo <= hi && hi <= v.len()
        ensures |r| v.view() == old(v.view()) && r == seq_sorted_range::<T, OrdLess<T>>(v.view(), lo as int, hi as int);
    fn partition_strict(self: Self, v: []mut T, lo: usize, hi: usize, piv: T) usize
        requires lo <= hi && hi <= v.len()
        ensures |mid| lo <= mid && mid <= hi && v.view().len() == old(v.view()).len()
        ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
        ensures seq_perm(v.view(), old(v.view()))
        ensures |mid| forall a in lo as int..mid as int { T::less(&v.view()[a], &piv) }
        ensures |mid| forall b in mid as int..hi as int { !T::less(&v.view()[b], &piv) };
    fn partition_nonstrict(self: Self, v: []mut T, lo: usize, hi: usize, piv: T) usize
        requires lo <= hi && hi <= v.len()
        ensures |mid| lo <= mid && mid <= hi && v.view().len() == old(v.view()).len()
        ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
        ensures seq_perm(v.view(), old(v.view()))
        ensures |mid| forall a in lo as int..mid as int { !T::less(&piv, &v.view()[a]) }
        ensures |mid| forall b in mid as int..hi as int { T::less(&piv, &v.view()[b]) };
}

const fn simd_kernel_partition_by<T: Ord + Copy, S: SimdSortKernel<T>>(
    kern: S,
    v: []mut T,
    lo: usize,
    hi: usize,
    pi: usize,
) usize
    requires lo <= pi && pi < hi && hi <= v.len()
    ensures |r| lo <= r && r < hi && v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures seq_perm(v.view(), old(v.view()))
    ensures |r| range_lt_elem::<T, OrdLess<T>>(v.view(), lo as int, r as int, r as int)
    ensures |r| elem_le_range::<T, OrdLess<T>>(v.view(), r as int, r as int + 1, hi as int)
{
    ghost let s0 = v.view();
    slice_swap(v, lo, pi);
    ghost let s1 = v.view();
    swap_eq_outside_cf(s0, s1, lo as int, hi as int, lo as int, pi as int);
    let piv = unsafe v.ptr[lo];
    let mid = kern.partition_strict(v, lo + 1, hi, piv);
    ghost let s2 = v.view();
    seq_perm_trans(s2, s1, s0);
    seq_eq_outside_at(s2, s1, lo as int + 1, hi as int, lo as int);
    seq_eq_outside_widen(s2, s1, lo as int + 1, hi as int, lo as int, hi as int);
    seq_eq_outside_trans(s2, s1, s0, lo as int, hi as int);
    let r = mid - 1;
    slice_swap(v, lo, r);
    swap_eq_outside_cf(s2, v.view(), lo as int, hi as int, lo as int, r as int);
    seq_perm_trans(v.view(), s2, s0);
    seq_eq_outside_trans(v.view(), s2, s0, lo as int, hi as int);
    part_by_finish::<T, OrdLess<T>>(s2, v.view(), lo as int, r as int, hi as int);
    return r;
}

const fn simd_kernel_partition_equal<T: Ord + Copy, S: SimdSortKernel<T>>(
    kern: S,
    v: []mut T,
    lo: usize,
    hi: usize,
    pi: usize,
) usize
    requires lo <= pi && pi < hi && hi <= v.len()
    ensures |r| 1 <= r && r <= hi - lo && v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures seq_perm(v.view(), old(v.view()))
    ensures v.view()[lo as int] == old(v.view())[pi as int]
    ensures |r| forall q in lo as int..lo as int + r as int { !T::less(&v.view()[lo as int], &v.view()[q]) }
    ensures |r| forall q in lo as int + r as int..hi as int { T::less(&v.view()[lo as int], &v.view()[q]) }
{
    ghost let s0 = v.view();
    slice_swap(v, lo, pi);
    ghost let s1 = v.view();
    swap_eq_outside_cf(s0, s1, lo as int, hi as int, lo as int, pi as int);
    let piv = unsafe v.ptr[lo];
    let mid = kern.partition_nonstrict(v, lo + 1, hi, piv);
    ghost let s2 = v.view();
    seq_perm_trans(s2, s1, s0);
    seq_eq_outside_at(s2, s1, lo as int + 1, hi as int, lo as int);
    seq_eq_outside_widen(s2, s1, lo as int + 1, hi as int, lo as int, hi as int);
    seq_eq_outside_trans(s2, s1, s0, lo as int, hi as int);
    T::less_irrefl(&piv);
    return mid - lo;
}

@derive(Copy)
// `SimdSortKernel<T>` driver for 2-lane (64-bit element) vectorized base sort and partitioning.
struct SimdKernelV2<T, K, O: Copy> {
    ord: O,
}

extend<T: SimdElement + Ord + Copy, K: SimdMax, O: SimdOrder<T, K, 2>> SimdKernelV2<T, K, O> as SimdSortKernel<T> {
    spec fn small_max_spec() usize {
        return 16;
    }

    @always_inline
    pub const fn small_max(self: Self) usize {
        return 16;
    }

    @always_inline
    pub const fn sort_small(self: Self, v: []mut T, lo: usize, hi: usize) {
        simd_sort_small_v2::<T, K, O>(v, lo, hi, self.ord);
    }

    @always_inline
    pub const fn is_sorted_range(self: Self, v: []mut T, lo: usize, hi: usize) bool {
        return simd_is_sorted_mut_vec::<T, K, 2, O>(v, lo, hi, self.ord);
    }

    @always_inline
    pub const fn partition_strict(self: Self, v: []mut T, lo: usize, hi: usize, piv: T) usize {
        return simd_partition_v2::<T, K, O, 1>(v, lo, hi, piv, self.ord);
    }

    @always_inline
    pub const fn partition_nonstrict(self: Self, v: []mut T, lo: usize, hi: usize, piv: T) usize {
        return simd_partition_v2::<T, K, O, 0>(v, lo, hi, piv, self.ord);
    }
}

@derive(Copy)
// `SimdSortKernel<T>` driver for 4-lane (32-bit element) vectorized base sort and partitioning.
struct SimdKernelV4<T, K, O: Copy> {
    ord: O,
}

extend<T: SimdElement + Ord + Copy, K: SimdMax, O: SimdOrder<T, K, 4>> SimdKernelV4<T, K, O> as SimdSortKernel<T> {
    spec fn small_max_spec() usize {
        return 32;
    }

    @always_inline
    pub const fn small_max(self: Self) usize {
        return 32;
    }

    @always_inline
    pub const fn sort_small(self: Self, v: []mut T, lo: usize, hi: usize) {
        simd_sort_small_v4::<T, K, O>(v, lo, hi, self.ord);
    }

    @always_inline
    pub const fn is_sorted_range(self: Self, v: []mut T, lo: usize, hi: usize) bool {
        return simd_is_sorted_mut_vec::<T, K, 4, O>(v, lo, hi, self.ord);
    }

    @always_inline
    pub const fn partition_strict(self: Self, v: []mut T, lo: usize, hi: usize, piv: T) usize {
        return simd_partition_v4::<T, K, O, SimdPartMask32, 1>(v, lo, hi, piv, self.ord);
    }

    @always_inline
    pub const fn partition_nonstrict(self: Self, v: []mut T, lo: usize, hi: usize, piv: T) usize {
        return simd_partition_v4::<T, K, O, SimdPartMask32, 0>(v, lo, hi, piv, self.ord);
    }
}

@derive(Copy)
// `SimdSortKernel<T>` driver for 16-lane (8-bit integer) vectorized bitonic base sort and partitioning.
struct SimdKernelV16Bit<T: Copy> {
    max_val: T, // padding sentinel for partial 16-byte tail lanes
}

extend<T: SimdMax> SimdKernelV16Bit<T> as SimdSortKernel<T> {
    spec fn small_max_spec() usize {
        return 64;
    }

    @always_inline
    pub const fn small_max(self: Self) usize {
        return 64;
    }

    @always_inline
    pub const fn sort_small(self: Self, v: []mut T, lo: usize, hi: usize) {
        simd_sort_small_v8::<T>(v, lo, hi, T::max_value());
    }

    @always_inline
    pub const fn is_sorted_range(self: Self, v: []mut T, lo: usize, hi: usize) bool {
        return simd_is_sorted_mut_vec::<T, T, 8, SimdIntOrder<T, 8>>(
            v,
            lo,
            hi,
            SimdIntOrder::<T, 8> { max_val: self.max_val },
        );
    }

    @always_inline
    pub const fn partition_strict(self: Self, v: []mut T, lo: usize, hi: usize, piv: T) usize {
        return simd_partition_v4::<T, T, SimdIntOrder<T, 4>, SimdPartMask16, 1>(
            v,
            lo,
            hi,
            piv,
            SimdIntOrder::<T, 4> { max_val: self.max_val },
        );
    }

    @always_inline
    pub const fn partition_nonstrict(self: Self, v: []mut T, lo: usize, hi: usize, piv: T) usize {
        return simd_partition_v4::<T, T, SimdIntOrder<T, 4>, SimdPartMask16, 0>(
            v,
            lo,
            hi,
            piv,
            SimdIntOrder::<T, 4> { max_val: self.max_val },
        );
    }
}

// Vectorized pattern-defeating quicksort (`simd_pdq`) over `v[lo0..hi0]` parameterized by `SimdSortKernel`.
// Dispatches small ranges to SIMD sorting networks, partitions large ranges via vectorized block
// partitioning, handles equal-pivot runs via `has_pred0`, and falls back to heapsort when `limit0 == 0`.
fn simd_pdq<T: Ord + Copy, S: SimdSortKernel<T>>(
    v: []mut T,
    lo0: usize,
    hi0: usize,
    kern: S,
    has_pred0: bool,
    pred0: usize,
    limit0: u32,
)
    requires lo0 <= hi0 && hi0 <= v.len()
    requires !has_pred0 || pred0 < lo0
    requires cell_free::<T>() && has_pred0 ==> elem_le_range::<T, OrdLess<T>>(
        v.view(),
        pred0 as int,
        lo0 as int,
        hi0 as int,
    )
    ensures v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> seq_eq_outside(v.view(), old(v.view()), lo0 as int, hi0 as int)
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    ensures cell_free::<T>() ==> seq_sorted_range::<T, OrdLess<T>>(v.view(), lo0 as int, hi0 as int)
    decreases hi0 as int - lo0 as int
    panics if true
{
    let less = OrdLess::<T> {};
    ghost let s0 = v.view();
    seq_perm_refl(s0);
    seq_eq_outside_refl(s0, lo0 as int, hi0 as int);
    seq_sorted_range_small::<T, OrdLess<T>>(s0, lo0 as int, lo0 as int);
    seq_sorted_range_small::<T, OrdLess<T>>(s0, hi0 as int, hi0 as int);
    range_le_empty::<T, OrdLess<T>>(s0, lo0 as int, lo0 as int, lo0 as int, hi0 as int);
    range_le_empty::<T, OrdLess<T>>(s0, lo0 as int, hi0 as int, hi0 as int, hi0 as int);
    let mut lo = lo0;
    let mut hi = hi0;
    let mut has_pred = has_pred0;
    let mut pred = pred0;
    let mut limit = limit0;
    let mut was_balanced = true;
    let small_max = kern.small_max();
    while lo < hi
        invariant lo0 <= lo && lo <= hi && hi <= hi0 && hi0 <= v.len()
        invariant !has_pred || pred < lo
        invariant v.view().len() == s0.len()
        invariant cell_free::<T>() ==> seq_eq_outside(v.view(), s0, lo0 as int, hi0 as int)
        invariant cell_free::<T>() ==> seq_perm(v.view(), s0)
        invariant cell_free::<T>() ==> seq_sorted_range::<T, OrdLess<T>>(v.view(), lo0 as int, lo as int)
        invariant cell_free::<T>() ==> seq_sorted_range::<T, OrdLess<T>>(v.view(), hi as int, hi0 as int)
        invariant cell_free::<T>() ==> range_le::<T, OrdLess<T>>(v.view(), lo0 as int, lo as int, lo as int, hi0 as int)
        invariant cell_free::<T>() ==> range_le::<T, OrdLess<T>>(v.view(), lo0 as int, hi as int, hi as int, hi0 as int)
        invariant cell_free::<T>() && has_pred ==> elem_le_range::<T, OrdLess<T>>(
            v.view(),
            pred as int,
            lo as int,
            hi as int,
        )
        decreases hi as int - lo as int
    {
        let n = hi - lo;
        if n <= small_max {
            ghost let sb = v.view();
            kern.sort_small(v, lo, hi);
            pdq_keep_cf::<T, OrdLess<T>>(
                v.view(),
                sb,
                s0,
                lo0 as int,
                lo as int,
                hi as int,
                hi0 as int,
                has_pred,
                pred as int,
            );
            pdq_finish_cf::<T, OrdLess<T>>(v.view(), lo0 as int, lo as int, hi as int, hi0 as int);
            return;
        }
        if limit == 0 {
            ghost let sb = v.view();
            pdq_heapsort(v, lo, hi, less);
            pdq_keep_cf::<T, OrdLess<T>>(
                v.view(),
                sb,
                s0,
                lo0 as int,
                lo as int,
                hi as int,
                hi0 as int,
                has_pred,
                pred as int,
            );
            pdq_finish_cf::<T, OrdLess<T>>(v.view(), lo0 as int, lo as int, hi as int, hi0 as int);
            return;
        }
        if !was_balanced {
            ghost let sb = v.view();
            sort_break_patterns(v, lo, hi);
            pdq_keep_cf::<T, OrdLess<T>>(
                v.view(),
                sb,
                s0,
                lo0 as int,
                lo as int,
                hi as int,
                hi0 as int,
                has_pred,
                pred as int,
            );
            limit -= 1;
        }
        let (pi0, swaps) = sort_choose_pivot(v, lo, hi, less);
        let mut pi = pi0;
        let mut likely_sorted = swaps == 0;
        if swaps >= SORT_PIVOT_SWAPS_MAX {
            ghost let sb = v.view();
            seq_reverse_slice(v, lo, hi);
            seq_eq_outside_from_take_skip(v.view(), sb, lo as int, hi as int);
            pdq_keep_cf::<T, OrdLess<T>>(
                v.view(),
                sb,
                s0,
                lo0 as int,
                lo as int,
                hi as int,
                hi0 as int,
                has_pred,
                pred as int,
            );
            pi = lo + (hi - 1 - pi0);
            likely_sorted = true;
        }
        if was_balanced && likely_sorted {
            if kern.is_sorted_range(v, lo, hi) {
                pdq_finish_cf::<T, OrdLess<T>>(v.view(), lo0 as int, lo as int, hi as int, hi0 as int);
                return;
            }
            if n >= SORT_NINTHER_MIN {
                ghost let sb = v.view();
                let done = sort_partial_insertion(v, lo, hi, less);
                pdq_keep_cf::<T, OrdLess<T>>(
                    v.view(),
                    sb,
                    s0,
                    lo0 as int,
                    lo as int,
                    hi as int,
                    hi0 as int,
                    has_pred,
                    pred as int,
                );
                if done {
                    pdq_finish_cf::<T, OrdLess<T>>(v.view(), lo0 as int, lo as int, hi as int, hi0 as int);
                    return;
                }
            }
        }
        if has_pred && !less.lt(&unsafe v.ptr[pred], &unsafe v.ptr[pi]) {
            ghost let sb = v.view();
            let k = simd_kernel_partition_equal(kern, v, lo, hi, pi);
            pdq_eq_step_cf::<T, OrdLess<T>>(
                less,
                v.view(),
                sb,
                s0,
                lo0 as int,
                lo as int,
                (lo + k) as int,
                hi as int,
                hi0 as int,
                pred as int,
            );
            lo += k;
            continue;
        }
        ghost let sb_part = v.view();
        let mid = simd_kernel_partition_by(kern, v, lo, hi, pi);
        pdq_keep_cf::<T, OrdLess<T>>(
            v.view(),
            sb_part,
            s0,
            lo0 as int,
            lo as int,
            hi as int,
            hi0 as int,
            has_pred,
            pred as int,
        );
        let left_n = mid - lo;
        let right_n = hi - mid - 1;
        was_balanced = left_n.min(right_n) >= n / 8;
        if left_n < right_n {
            ghost let sb_rec = v.view();
            if has_pred {
                elem_le_sub_cf::<T, OrdLess<T>>(v.view(), pred as int, lo as int, mid as int, hi as int);
            }
            simd_pdq(v, lo, mid, kern, has_pred, pred, limit);
            pdq_left_cf::<T, OrdLess<T>>(
                less,
                v.view(),
                sb_rec,
                s0,
                lo0 as int,
                lo as int,
                mid as int,
                hi as int,
                hi0 as int,
                has_pred,
                pred as int,
            );
            has_pred = true;
            pred = mid;
            lo = mid + 1;
        } else {
            ghost let sb_rec = v.view();
            simd_pdq(v, mid + 1, hi, kern, true, mid, limit);
            pdq_right_cf::<T, OrdLess<T>>(
                less,
                v.view(),
                sb_rec,
                s0,
                lo0 as int,
                lo as int,
                mid as int,
                hi as int,
                hi0 as int,
                has_pred,
                pred as int,
            );
            hi = mid;
        }
    }
    seq_sorted_range_small::<T, OrdLess<T>>(v.view(), lo as int, hi as int);
    pdq_finish_cf::<T, OrdLess<T>>(v.view(), lo0 as int, lo as int, hi as int, hi0 as int);
}

fn simd_sort_with<T: Ord + Copy, S: SimdSortKernel<T>>(v: []mut T, kern: S)
    ensures v.view().len() == old(v.view()).len()
    ensures seq_perm(v.view(), old(v.view()))
    ensures seq_sorted(v.view())
    panics if true
{
    let n = v.len();
    if n < 2 {
        seq_perm_refl(v.view());
        seq_sorted_range_small::<T, OrdLess<T>>(v.view(), 0, n as int);
        seq_sorted_range_to_ord::<T>(v.view());
        return;
    }
    if n <= kern.small_max() {
        kern.sort_small(v, 0, n);
        seq_sorted_range_to_ord::<T>(v.view());
        return;
    }
    let limit = 64 - (n as u64).leading_zeros() as u32;
    simd_pdq(v, 0, n, kern, false, 0, limit);
    seq_sorted_range_to_ord::<T>(v.view());
}

fn simd_select_with<T: Ord + Copy, S: SimdSortKernel<T>>(v: []mut T, k: usize, kern: S)
    requires k < v.len()
    ensures v.view().len() == old(v.view()).len()
    ensures seq_perm(v.view(), old(v.view()))
    ensures forall a in 0..k as int { !T::less(&v.view()[k as int], &v.view()[a]) }
    ensures forall b in k as int + 1..v.view().len() as int { !T::less(&v.view()[b], &v.view()[k as int]) }
    panics if true
{
    let less = OrdLess::<T> {};
    ghost let s0 = v.view();
    let n0 = v.len();
    seq_perm_refl(s0);
    seq_eq_outside_refl(s0, 0, n0 as int);
    range_le_empty::<T, OrdLess<T>>(s0, 0, 0, 0, n0 as int);
    range_le_empty::<T, OrdLess<T>>(s0, 0, n0 as int, n0 as int, n0 as int);
    let mut lo: usize = 0;
    let mut hi = n0;
    let mut has_pred = false;
    let mut pred: usize = 0;
    let mut limit = 64 - (n0 as u64).leading_zeros() as u32;
    let small_max = kern.small_max();
    while lo < hi
        invariant lo <= k && k < hi && hi <= n0 && n0 == v.len()
        invariant !has_pred || pred < lo
        invariant v.view().len() == s0.len()
        invariant cell_free::<T>() ==> seq_perm(v.view(), s0)
        invariant cell_free::<T>() ==> seq_eq_outside(v.view(), s0, 0, n0 as int)
        invariant cell_free::<T>() ==> range_le::<T, OrdLess<T>>(v.view(), 0, lo as int, lo as int, hi as int)
        invariant cell_free::<T>() ==> range_le::<T, OrdLess<T>>(v.view(), lo as int, hi as int, hi as int, n0 as int)
        invariant cell_free::<T>() && has_pred ==> elem_le_range::<T, OrdLess<T>>(
            v.view(),
            pred as int,
            lo as int,
            hi as int,
        )
        decreases hi as int - lo as int
    {
        let n = hi - lo;
        if n <= small_max {
            ghost let sb = v.view();
            kern.sort_small(v, lo, hi);
            select_keep_cf::<T, OrdLess<T>>(
                v.view(),
                sb,
                s0,
                0,
                lo as int,
                hi as int,
                n0 as int,
                lo as int,
                hi as int,
                has_pred,
                pred as int,
            );
            select_finish_sorted_cf::<T, OrdLess<T>>(less, v.view(), 0, lo as int, k as int, hi as int, n0 as int);
            seq_partitioned_ord::<T>(v.view(), k as int);
            return;
        }
        if limit == 0 {
            ghost let sb = v.view();
            select_mom(v, lo, hi, k, less);
            select_keep_cf::<T, OrdLess<T>>(
                v.view(),
                sb,
                s0,
                0,
                lo as int,
                hi as int,
                n0 as int,
                lo as int,
                hi as int,
                has_pred,
                pred as int,
            );
            select_widen_cf::<T, OrdLess<T>>(v.view(), 0, lo as int, k as int, hi as int, n0 as int);
            seq_partitioned_ord::<T>(v.view(), k as int);
            return;
        }
        let (pi, _) = sort_choose_pivot(v, lo, hi, less);
        if has_pred && !less.lt(&unsafe v.ptr[pred], &unsafe v.ptr[pi]) {
            ghost let sb = v.view();
            let eq = simd_kernel_partition_equal(kern, v, lo, hi, pi);
            select_eq_step_cf::<T, OrdLess<T>>(
                less,
                v.view(),
                sb,
                s0,
                lo as int,
                (lo + eq) as int,
                hi as int,
                n0 as int,
                pred as int,
            );
            if k < lo + eq {
                select_widen_cf::<T, OrdLess<T>>(v.view(), 0, lo as int, k as int, hi as int, n0 as int);
                seq_partitioned_ord::<T>(v.view(), k as int);
                return;
            }
            lo += eq;
            continue;
        }
        ghost let sb_part = v.view();
        let mid = simd_kernel_partition_by(kern, v, lo, hi, pi);
        select_keep_cf::<T, OrdLess<T>>(
            v.view(),
            sb_part,
            s0,
            0,
            lo as int,
            hi as int,
            n0 as int,
            lo as int,
            hi as int,
            has_pred,
            pred as int,
        );
        if (mid - lo).min(hi - mid - 1) < n / 8 {
            limit -= 1;
        }
        if k == mid {
            select_finish_piv_cf::<T, OrdLess<T>>(less, v.view(), 0, lo as int, mid as int, hi as int, n0 as int);
            seq_partitioned_ord::<T>(v.view(), k as int);
            return;
        }
        if k < mid {
            select_narrow_left_cf::<T, OrdLess<T>>(
                less,
                v.view(),
                0,
                lo as int,
                mid as int,
                hi as int,
                n0 as int,
                has_pred,
                pred as int,
            );
            hi = mid;
        } else {
            select_narrow_right_cf::<T, OrdLess<T>>(less, v.view(), 0, lo as int, mid as int, hi as int, n0 as int);
            has_pred = true;
            pred = mid;
            lo = mid + 1;
        }
    }
}

@always_inline
const fn simd_is_sorted_bridge<T: Ord, E: SimdElement + Ord + Copy, K: SimdMax, const N: usize, O: SimdOrder<E, K, N>>(
    v: []T,
    ord: O,
) bool
    requires sizeof(T) == sizeof(E) && type_info::<T>().kind == type_info::<E>().kind && (type_info::<E>().kind == TypeTag::Int || type_info::<
        E
    >().kind == TypeTag::Uint || type_info::<E>().kind == TypeTag::Float) && type_info::<T>().name.len() <= 3 && type_info::<
        E
    >().name.len() <= 3
    ensures |r| r == seq_sorted(v.view())
    panics if false
{
    let ve = unsafe Slice::<E> { ptr: v.ptr as *const E, len: v.len };
    seq_sorted_range_eq_ord::<E>(ve.view());
    return simd_is_sorted_vec::<E, K, N, O>(ve, 0, ve.len, ord);
}

@always_inline
const fn simd_is_sorted_dispatch<T: Ord>(v: []T) (bool, bool)
    ensures |r| r.0 ==> r.1 == seq_sorted(v.view())
    panics if false
{
    let ti = type_info::<T>();
    if ti.name.len() > 3 {
        return (false, false);
    }
    let k = ti.kind;
    let sz = sizeof(T);
    if k == TypeTag::Int {
        if sz == 4 {
            return (
                true,
                simd_is_sorted_bridge::<T, i32, i32, 4, SimdIntOrder<i32, 4>>(
                    v,
                    SimdIntOrder::<i32, 4> { max_val: i32::MAX },
                )
            );
        }
        if sz == 8 {
            return (
                true,
                simd_is_sorted_bridge::<T, i64, i64, 2, SimdIntOrder<i64, 2>>(
                    v,
                    SimdIntOrder::<i64, 2> { max_val: i64::MAX },
                )
            );
        }
        if sz == 2 {
            return (
                true,
                simd_is_sorted_bridge::<T, i16, i16, 8, SimdIntOrder<i16, 8>>(
                    v,
                    SimdIntOrder::<i16, 8> { max_val: i16::MAX },
                )
            );
        }
        if sz == 1 {
            return (
                true,
                simd_is_sorted_bridge::<T, i8, i8, 16, SimdIntOrder<i8, 16>>(
                    v,
                    SimdIntOrder::<i8, 16> { max_val: i8::MAX },
                )
            );
        }
    } else if k == TypeTag::Uint {
        if sz == 4 {
            return (
                true,
                simd_is_sorted_bridge::<T, u32, u32, 4, SimdIntOrder<u32, 4>>(
                    v,
                    SimdIntOrder::<u32, 4> { max_val: u32::MAX },
                )
            );
        }
        if sz == 8 {
            return (
                true,
                simd_is_sorted_bridge::<T, u64, u64, 2, SimdIntOrder<u64, 2>>(
                    v,
                    SimdIntOrder::<u64, 2> { max_val: u64::MAX },
                )
            );
        }
        if sz == 2 {
            return (
                true,
                simd_is_sorted_bridge::<T, u16, u16, 8, SimdIntOrder<u16, 8>>(
                    v,
                    SimdIntOrder::<u16, 8> { max_val: u16::MAX },
                )
            );
        }
        if sz == 1 {
            return (
                true,
                simd_is_sorted_bridge::<T, u8, u8, 16, SimdIntOrder<u8, 16>>(
                    v,
                    SimdIntOrder::<u8, 16> { max_val: u8::MAX },
                )
            );
        }
    } else if k == TypeTag::Float {
        if sz == 4 {
            return (true, simd_is_sorted_bridge::<T, f32, u32, 4, SimdF32Order>(v, SimdF32Order {}));
        }
        if sz == 8 {
            return (true, simd_is_sorted_bridge::<T, f64, u64, 2, SimdF64Order>(v, SimdF64Order {}));
        }
    }
    return (false, false);
}

@always_inline
const fn simd_is_sorted_mut_dispatch<T: Ord>(v: []mut T) (bool, bool)
    ensures |r| v.view() == old(v.view()) && (r.0 ==> r.1 == seq_sorted(v.view()))
    panics if false
{
    return simd_is_sorted_dispatch(unsafe Slice::<T> { ptr: v.ptr, len: v.len });
}

@always_inline
fn simd_sort_bridge<T: Ord, E: Ord + Copy, S: SimdSortKernel<E>>(v: []mut T, kern: S)
    requires sizeof(T) == sizeof(E) && type_info::<T>().kind == type_info::<E>().kind && (type_info::<E>().kind == TypeTag::Int || type_info::<
        E
    >().kind == TypeTag::Uint || type_info::<E>().kind == TypeTag::Float) && type_info::<T>().name.len() <= 3 && type_info::<
        E
    >().name.len() <= 3
    ensures v.view().len() == old(v.view()).len()
    ensures seq_perm(v.view(), old(v.view()))
    ensures seq_sorted(v.view())
    panics if true
{
    let ve = unsafe SliceMut::<E> { ptr: v.ptr as *mut E, len: v.len };
    simd_sort_with::<E, S>(ve, kern);
}

@always_inline
const fn simd_sort_u8_bridge<T: Ord>(v: []mut T)
    requires sizeof(T) == 1 && type_info::<T>().kind == TypeTag::Uint && type_info::<T>().name.len() <= 3
    ensures v.view().len() == old(v.view()).len()
    ensures seq_perm(v.view(), old(v.view()))
    ensures seq_sorted(v.view())
    panics if false
{
    let ve = unsafe SliceMut::<u8> { ptr: v.ptr as *mut u8, len: v.len };
    simd_sort_count_u8(ve);
}

@always_inline
const fn simd_sort_i8_bridge<T: Ord>(v: []mut T)
    requires sizeof(T) == 1 && type_info::<T>().kind == TypeTag::Int && type_info::<T>().name.len() <= 3
    ensures v.view().len() == old(v.view()).len()
    ensures seq_perm(v.view(), old(v.view()))
    ensures seq_sorted(v.view())
    panics if false
{
    let ve = unsafe SliceMut::<i8> { ptr: v.ptr as *mut i8, len: v.len };
    simd_sort_count_i8(ve);
}

@always_inline
fn simd_sort_dispatch<T: Ord>(v: []mut T) bool
    ensures v.view().len() == old(v.view()).len()
    ensures |handled| handled ==> seq_perm(v.view(), old(v.view())) && seq_sorted(v.view())
    ensures |handled| !handled ==> v.view() == old(v.view())
    panics if true
{
    let ti = type_info::<T>();
    if ti.name.len() > 3 {
        return false;
    }
    let k = ti.kind;
    let sz = sizeof(T);
    if k == TypeTag::Int {
        if sz == 4 {
            simd_sort_bridge::<T, i32, SimdKernelV4<i32, i32, SimdIntOrder<i32, 4>>>(
                v,
                SimdKernelV4::<i32, i32, SimdIntOrder<i32, 4>> { ord: SimdIntOrder::<i32, 4> { max_val: i32::MAX } },
            );
            return true;
        }
        if sz == 8 {
            simd_sort_bridge::<T, i64, SimdKernelV2<i64, i64, SimdIntOrder<i64, 2>>>(
                v,
                SimdKernelV2::<i64, i64, SimdIntOrder<i64, 2>> { ord: SimdIntOrder::<i64, 2> { max_val: i64::MAX } },
            );
            return true;
        }
        if sz == 2 {
            simd_sort_bridge::<T, i16, SimdKernelV16Bit<i16>>(v, SimdKernelV16Bit::<i16> { max_val: i16::MAX });
            return true;
        }
        if sz == 1 {
            simd_sort_i8_bridge::<T>(v);
            return true;
        }
    } else if k == TypeTag::Uint {
        if sz == 4 {
            simd_sort_bridge::<T, u32, SimdKernelV4<u32, u32, SimdIntOrder<u32, 4>>>(
                v,
                SimdKernelV4::<u32, u32, SimdIntOrder<u32, 4>> { ord: SimdIntOrder::<u32, 4> { max_val: u32::MAX } },
            );
            return true;
        }
        if sz == 8 {
            simd_sort_bridge::<T, u64, SimdKernelV2<u64, u64, SimdIntOrder<u64, 2>>>(
                v,
                SimdKernelV2::<u64, u64, SimdIntOrder<u64, 2>> { ord: SimdIntOrder::<u64, 2> { max_val: u64::MAX } },
            );
            return true;
        }
        if sz == 2 {
            simd_sort_bridge::<T, u16, SimdKernelV16Bit<u16>>(v, SimdKernelV16Bit::<u16> { max_val: u16::MAX });
            return true;
        }
        if sz == 1 {
            simd_sort_u8_bridge::<T>(v);
            return true;
        }
    } else if k == TypeTag::Float {
        if sz == 4 {
            simd_sort_bridge::<T, f32, SimdKernelV4<f32, u32, SimdF32Order>>(
                v,
                SimdKernelV4::<f32, u32, SimdF32Order> { ord: SimdF32Order {} },
            );
            return true;
        }
        if sz == 8 {
            simd_sort_bridge::<T, f64, SimdKernelV2<f64, u64, SimdF64Order>>(
                v,
                SimdKernelV2::<f64, u64, SimdF64Order> { ord: SimdF64Order {} },
            );
            return true;
        }
    }
    return false;
}

@always_inline
fn simd_select_bridge<T: Ord, E: Ord + Copy, S: SimdSortKernel<E>>(v: []mut T, k: usize, kern: S)
    requires k < v.len() && sizeof(T) == sizeof(E) && type_info::<T>().kind == type_info::<E>().kind && (type_info::<E>().kind == TypeTag::Int || type_info::<
        E
    >().kind == TypeTag::Uint || type_info::<E>().kind == TypeTag::Float) && type_info::<T>().name.len() <= 3 && type_info::<
        E
    >().name.len() <= 3
    ensures v.view().len() == old(v.view()).len()
    ensures seq_perm(v.view(), old(v.view()))
    ensures forall a in 0..k as int { !T::less(&v.view()[k as int], &v.view()[a]) }
    ensures forall b in k as int + 1..v.view().len() as int { !T::less(&v.view()[b], &v.view()[k as int]) }
    panics if true
{
    let ve = unsafe SliceMut::<E> { ptr: v.ptr as *mut E, len: v.len };
    simd_select_with::<E, S>(ve, k, kern);
}

@always_inline
fn simd_select_dispatch<T: Ord>(v: []mut T, k: usize) bool
    requires k < v.len()
    ensures v.view().len() == old(v.view()).len()
    ensures |handled| handled ==> seq_perm(v.view(), old(v.view())) && forall a in 0..k as int {
        !T::less(&v.view()[k as int], &v.view()[a])
    } && forall b in k as int + 1..v.view().len() as int { !T::less(&v.view()[b], &v.view()[k as int]) }
    ensures |handled| !handled ==> v.view() == old(v.view())
    panics if true
{
    let ti = type_info::<T>();
    if ti.name.len() > 3 {
        return false;
    }
    let tag = ti.kind;
    let sz = sizeof(T);
    if tag == TypeTag::Int {
        if sz == 4 {
            simd_select_bridge::<T, i32, SimdKernelV4<i32, i32, SimdIntOrder<i32, 4>>>(
                v,
                k,
                SimdKernelV4::<i32, i32, SimdIntOrder<i32, 4>> { ord: SimdIntOrder::<i32, 4> { max_val: i32::MAX } },
            );
            return true;
        }
        if sz == 8 {
            simd_select_bridge::<T, i64, SimdKernelV2<i64, i64, SimdIntOrder<i64, 2>>>(
                v,
                k,
                SimdKernelV2::<i64, i64, SimdIntOrder<i64, 2>> { ord: SimdIntOrder::<i64, 2> { max_val: i64::MAX } },
            );
            return true;
        }
        if sz == 2 {
            simd_select_bridge::<T, i16, SimdKernelV16Bit<i16>>(v, k, SimdKernelV16Bit::<i16> { max_val: i16::MAX });
            return true;
        }
        if sz == 1 {
            simd_sort_i8_bridge::<T>(v);

            assert forall a in 0..k as int { !T::less(&v.view()[k as int], &v.view()[a]) } && forall b in k as int + 1..v.view().len() as int {
                !T::less(&v.view()[b], &v.view()[k as int])
            } by {
                seq_sorted_range_from_less::<T, OrdLess<T>>(v.view(), 0, v.view().len());
                partitioned_from_sorted::<T, OrdLess<T>>(OrdLess::<T> {}, v.view(), 0, k as int, v.view().len());
                seq_partitioned_ord::<T>(v.view(), k as int);
            };
            return true;
        }
    } else if tag == TypeTag::Uint {
        if sz == 4 {
            simd_select_bridge::<T, u32, SimdKernelV4<u32, u32, SimdIntOrder<u32, 4>>>(
                v,
                k,
                SimdKernelV4::<u32, u32, SimdIntOrder<u32, 4>> { ord: SimdIntOrder::<u32, 4> { max_val: u32::MAX } },
            );
            return true;
        }
        if sz == 8 {
            simd_select_bridge::<T, u64, SimdKernelV2<u64, u64, SimdIntOrder<u64, 2>>>(
                v,
                k,
                SimdKernelV2::<u64, u64, SimdIntOrder<u64, 2>> { ord: SimdIntOrder::<u64, 2> { max_val: u64::MAX } },
            );
            return true;
        }
        if sz == 2 {
            simd_select_bridge::<T, u16, SimdKernelV16Bit<u16>>(v, k, SimdKernelV16Bit::<u16> { max_val: u16::MAX });
            return true;
        }
        if sz == 1 {
            simd_sort_u8_bridge::<T>(v);

            assert forall a in 0..k as int { !T::less(&v.view()[k as int], &v.view()[a]) } && forall b in k as int + 1..v.view().len() as int {
                !T::less(&v.view()[b], &v.view()[k as int])
            } by {
                seq_sorted_range_from_less::<T, OrdLess<T>>(v.view(), 0, v.view().len());
                partitioned_from_sorted::<T, OrdLess<T>>(OrdLess::<T> {}, v.view(), 0, k as int, v.view().len());
                seq_partitioned_ord::<T>(v.view(), k as int);
            };
            return true;
        }
    } else if tag == TypeTag::Float {
        if sz == 4 {
            simd_select_bridge::<T, f32, SimdKernelV4<f32, u32, SimdF32Order>>(
                v,
                k,
                SimdKernelV4::<f32, u32, SimdF32Order> { ord: SimdF32Order {} },
            );
            return true;
        }
        if sz == 8 {
            simd_select_bridge::<T, f64, SimdKernelV2<f64, u64, SimdF64Order>>(
                v,
                k,
                SimdKernelV2::<f64, u64, SimdF64Order> { ord: SimdF64Order {} },
            );
            return true;
        }
    }
    return false;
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
