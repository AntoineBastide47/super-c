import std::spec::arith;

// Slice<T> / SliceMut<T>: borrowed (ptr, len) views over a contiguous run of `T`. Non-owning; they
// never allocate or resize; the backing storage outlives them. `Slice<T>` is read-only; `SliceMut<T>`
// permits in-place writes and is exclusive like Rust's `&mut [T]` (not `Copy`). These are the prelude
// types `[]T` and `[]mut T` lower to (the `[]` sugar and array->slice coercion are wired separately);
// the two public fields make them plain fat pointers, so `s.ptr` / `s.len` read directly, with the
// methods mirroring the `str` / `Vector` surface. Building a view or writing a field needs `unsafe`.

import std::spec::seq as *;
import std::spec::arith as arith;

/// A borrowed, read-only view over `len` consecutive `T` at `ptr`.
pub struct Slice<'a, T> {
    pub ptr: *const T, // first element
    pub len: usize, // number of elements
}

extend<T> Slice<T> {
    /// Number of elements (the field and this method are the same value).
    pub const fn len(self: &Slice<T>) usize {
        return self.len;
    }

    /// True when the view has no elements.
    pub const fn is_empty(self: &Slice<T>) bool {
        return self.len == 0;
    }

    /// Bounds-checked borrow of the element at `i`: panics when `i >= len`. Returns `&T` (not `T` by
    /// value): a by-value copy would duplicate ownership of a `Free` element and double-free it.
    pub const fn get(self: &Slice<T>, i: usize) &T {
        if i >= self.len {
            panic("Slice::get: index out of bounds");
        }
        return &unsafe self.ptr[i];
    }

    /// Bounds-checked borrow: panics when `i >= len`.
    pub const fn at(self: &Slice<T>, i: usize) &T {
        if i >= self.len {
            panic("Slice::at: index out of bounds");
        }
        return &unsafe self.ptr[i];
    }

    /// Unchecked borrow: the caller PROVES `i < len` (hot loops with an established bound). Out of
    /// range is undefined behavior, hence `unsafe`.
    pub unsafe const fn get_unsafe(self: &Slice<T>, i: usize) &T {
        return &self.ptr[i];
    }

    /// Bounds-checked borrow: `Some(&elem)` when `i < len`, else `None`.
    pub const fn get_checked(self: &Slice<T>, i: usize) Option<&T> {
        if i >= self.len {
            return None;
        }
        return Some(&unsafe self.ptr[i]);
    }

    /// Borrows the first element; panics when the slice is empty.
    pub const fn first(self: &Slice<T>) &T {
        if self.len == 0 {
            panic("Slice::first on an empty slice");
        }
        return &unsafe self.ptr[0];
    }

    /// Borrows the last element; panics when the slice is empty.
    pub const fn last(self: &Slice<T>) &T {
        if self.len == 0 {
            panic("Slice::last on an empty slice");
        }
        return &unsafe self.ptr[self.len - 1];
    }

    /// A read-only pointer to the first element (the view's backing storage).
    pub const fn as_ptr(self: &Slice<T>) *const T {
        return self.ptr;
    }
}

/// A borrowed, writable view over `len` consecutive `T` at `ptr`.
pub struct SliceMut<'a, T> {
    pub ptr: *mut T, // first element
    pub len: usize, // number of elements
}

extend<T> SliceMut<T> {
    /// Number of elements in the view.
    pub const fn len(self: &SliceMut<T>) usize {
        return self.len;
    }

    pub const fn is_empty(self: &SliceMut<T>) bool {
        return self.len == 0;
    }

    /// Bounds-checked borrow: panics when `i >= len`. Returns `&T` (not `T` by value) so a `Free`
    /// element is never copied out into a second owner.
    pub const fn get(self: &SliceMut<T>, i: usize) &T {
        if i >= self.len {
            panic("SliceMut::get: index out of bounds");
        }
        return &unsafe self.ptr[i];
    }

    /// Bounds-checked borrow: panics when `i >= len`.
    pub const fn at(self: &SliceMut<T>, i: usize) &T {
        if i >= self.len {
            panic("SliceMut::at: index out of bounds");
        }
        return &unsafe self.ptr[i];
    }

    /// Unchecked borrow: the caller PROVES `i < len` (hot loops with an established bound). Out of
    /// range is undefined behavior, hence `unsafe`.
    pub unsafe const fn get_unsafe(self: &SliceMut<T>, i: usize) &T {
        return &self.ptr[i];
    }

    /// Bounds-checked shared borrow: `Some(&elem)` when `i < len`, else `None`.
    pub const fn get_checked(self: &SliceMut<T>, i: usize) Option<&T> {
        if i >= self.len {
            return None;
        }
        return Some(&unsafe self.ptr[i]);
    }

    /// Overwrite the element at `i`, freeing the replaced one: panics when `i >= len`. Takes the view by
    /// value, as a call argument does: it is reborrowed for the call, so it needs no `mut` binding, and a
    /// live borrow of an element from `get` rejects the call, as it rejects `s[i] = v`.
    pub const fn set(self: SliceMut<T>, i: usize, value: T) {
        if i >= self.len {
            panic("SliceMut::set: index out of bounds");
        }
        // A store through the raw pointer frees nothing, so the replaced element is freed first.
        unsafe self.ptr[i].free();
        unsafe self.ptr[i] = value;
    }

    /// Borrows the first element; panics when the slice is empty.
    pub const fn first(self: &SliceMut<T>) &T {
        if self.len == 0 {
            panic("SliceMut::first on an empty slice");
        }
        return &unsafe self.ptr[0];
    }

    /// Borrows the last element; panics when the slice is empty.
    pub const fn last(self: &SliceMut<T>) &T {
        if self.len == 0 {
            panic("SliceMut::last on an empty slice");
        }
        return &unsafe self.ptr[self.len - 1];
    }

    /// Pointer to the first element; never dereferenced for an empty view.
    pub const fn as_ptr(self: &SliceMut<T>) *const T {
        return self.ptr;
    }

    /// Takes `&self` for the same reason as `set`: the mutable view exposes its `*mut T` without needing a
    /// mutable binding, so `[]mut T` value parameters can hand the pointer to FFI without a redundant `mut`.
    pub const fn as_mut_ptr(self: &SliceMut<T>) *mut T {
        return self.ptr;
    }
}

// Index conformances: the `[]` operator on a view calls them. Bounds-checked (panic) like the rest of
// the surface; `get_unsafe` is the unchecked tier. `index_range` honors the written bounds: `..=`
// includes `r.end`; an open end arrives as `len()`. A shared view's element and sub-view borrow what
// the view borrows, not the view itself.
extend<T> Slice<T> as Index<T, []T> {
    pub const fn index<'a>(self: &Slice<'a, T>, i: usize) &'a T {
        if i >= self.len {
            panic_parts(type_info::<Self>().qualified_name, "[i]: index out of bounds");
        }
        return &unsafe self.ptr[i];
    }
    @always_inline
    pub const fn index_range<'a>(self: &Slice<'a, T>, r: Range<usize>) []'a T {
        // An inclusive end validates before `end + 1`, so `end == usize::MAX` cannot wrap past the
        // check. One comparison per guard: the bounds-check pass removes each it proves.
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
        // An inclusive end validates before `end + 1`, so `end == usize::MAX` cannot wrap past the
        // check. One comparison per guard: the bounds-check pass removes each it proves.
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
        // An inclusive end validates before `end + 1`, so `end == usize::MAX` cannot wrap past the
        // check. One comparison per guard: the bounds-check pass removes each it proves.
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

// ---- Shared sequence algorithms ------------------------------------------------------------------------
//
// One implementation of sorting, selection, heaps, searching and rearrangement serves every contiguous
// container: `Vector`, `Array` and `StaticVector` call these through their views. The algorithms move
// elements bitwise through raw pointers and never copy one: a slot read hands its value to exactly one
// destination. A comparator that panics aborts the process (there is no unwinding), so no caller can
// observe a partly moved sequence.
//
// Complexity (n = length; the bounds are the C++ <algorithm> requirements or better):
//   sort, sort_by, sort_by_key        O(n log n) comparisons in the worst case, O(n) on sorted, reversed
//                                     or all-equal input; not stable; no allocation; O(log n) stack.
//   sort_stable*                      O(n log n) comparisons in the worst case, O(n) on sorted or
//                                     strictly reversed input; stable; one scratch block of n elements.
//                                     Builtin integers in their natural order: O(n) (radix).
//   sort_stable_in_place*             O(n log n) comparisons and O(n log^2 n) moves in the worst case,
//                                     O(n) on sorted or strictly reversed input; stable; no heap memory
//                                     (a 4 KiB stack buffer); O(log n) stack.
//   select_nth_unstable*              O(n) comparisons on average and in the worst case; no allocation.
//   heapify / push_heap / pop_heap    O(n) / O(log n) / O(log n); sort_heap O(n log n).
//   binary_search*, partition_point   O(log n) comparisons; the sequence must be ordered by the same key.
//   partition                         O(n) predicate calls, each element moved at most once; not stable.
//   partition_dedup*                  O(n) comparisons; keeps the first of each run of equal elements.
//   reverse, rotate_left, rotate_right   O(n) moves.
//
// Sorting is pattern-defeating quicksort (Peters, arXiv:2106.05123): insertion sort below 21 elements,
// a median-of-three or Tukey-ninther pivot, a branchless Lomuto partition with a moving gap for elements
// up to 96 bytes and a Hoare partition above, an equal-elements partition when the pivot equals the
// previous one, pattern breaking after an unbalanced partition, and heapsort once the bad partitions
// exceed log2(n), which bounds the worst case. The stable sort is Powersort (Munro and Wild, ESA 2018)
// over natural runs (extended to at least 16 elements by insertion sort) with a branchless buffered merge
// using scratch for half the input; integers in their natural order take a least-significant-digit radix
// sort instead from 512 elements. The in-place stable sort is blitsort's rotate quicksort (van den Hoven):
// a stable partition through a 4 KiB stack buffer around a median of 9 or of about n^(1/3) samples,
// halves joined by one rotation when a run exceeds the buffer, rotations through the buffer when a side
// or the sides' difference fits it, and a strict split that ends every copy of a repeated pivot. Runs up
// to 96 elements, runs of mostly one key and runs past 2 log2(n) levels take the same Powersort merge
// engine, falling back to an in-place merge by symmetric comparisons and rotations (Kim and Kutzner,
// ESA 2004) when a run exceeds the stack buffer. Selection is introselect: quickselect with the same
// partitions, falling back to the median of medians (Blum et al., 1973) for a linear worst case.

const SORT_INSERTION_MAX: usize = 20; // at or below this length, insertion sort
const SORT_NINTHER_MIN: usize = 50; // from this length the pivot is Tukey's ninther
const SORT_PIVOT_SWAPS_MAX: usize = 12; // every pivot comparison swapped: the input looks descending
const SORT_PARTIAL_STEPS: usize = 5; // out-of-order pairs a partial insertion sort fixes before giving up
const SORT_PARTIAL_SHIFT_MIN: usize = 50; // below this length a partial insertion sort does not shift
const SORT_LOMUTO_SIZE_MAX: usize = 96; // largest element the branchless partition moves twice per step
const STABLE_BLOCK: usize = 16; // the stable sort insertion sorts blocks of this length before merging
const STABLE_STACK_BYTES: usize = 4096; // the in-place stable sort's and rotations' stack buffer
const ROTATE_DIRECT_BYTES: usize = 256; // a rotation of at most this many bytes uses no buffer
const STABLE_QUICK_MIN: usize = 96; // at or below this length the in-place stable sort merges
const STABLE_SAMPLE_MIN: usize = 2048; // above this length the in-place pivot is a median of n^(1/3) samples
const SORT_RADIX_MIN: usize = 512; // from this length a stable sort of integers in their order is a radix sort
const SELECT_SMALL: usize = 10; // at or below this length, selection sorts

// The strict order a sort follows: `lt(a, b)` when `a` goes before `b`. Passed by value through the
// recursion, so every comparison is a direct call the C compiler inlines. When `ordered()` holds (such
// as `OrdLess`), `lt` matches `lt_spec` and satisfies strict weak ordering; otherwise (arbitrary `sort_by`
// comparators) algorithms still stay in bounds and produce a permutation of the input.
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

// The natural order of `Ord`.
@derive(Copy)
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

// The order of a three-way comparator: negative means before.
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

// The order of a key.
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

// Non-decreasing under `L::lt_spec`.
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
    requires cell_free::<T>() && L::ordered() && heap_from::<T, L>(sb, root, n) && (i > root ==> !L::lt_spec(
        &sb[(i - 1) / 2],
        &x,
    )) && (2 * i + 1 < n ==> !L::lt_spec(&x, &sb[2 * i + 1])) && (2 * i + 2 < n ==> !L::lt_spec(&x, &sb[2 * i + 2])) ==> true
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
    // At most one of `a` and `b` can have an element equivalent to `x`.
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
    // Strict decrease across all pairs in `a`.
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
                // `pos < i` implies `a[i] < a[pos]`, contradicting both equivalent to `x`.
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

// The predicate a partition pass splits by against a fixed pivot element: elements that pass go first.
interface SortPivotPred<T>: Copy {
    spec fn holds(x: &T, piv: &T) bool;
    spec fn pure() bool;
    fn test(self: Self, x: &T, piv: &T) bool
        ensures |r| Self::pure() ==> r == Self::holds(x, piv)
        panics if true;
}

// Less than the pivot.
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

// Not greater than the pivot.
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

// The predicate a partition pass splits by: elements that pass go first.
interface SortPred<T>: Copy {
    fn test(self: Self, x: &T) bool;
}

// A caller's predicate.
struct FnPred<P> {
    pub f: P,
}

extend<T, P: fn(&T) bool> FnPred<P> as SortPred<T> {
    @always_inline
    pub fn test(self: FnPred<P>, x: &T) bool {
        return self.f(x);
    }
}

// Where an element lies from the target of a search: negative before it, zero on it, positive after.
interface SortProbe<T>: Copy {
    fn probe(self: Self, e: &T) i32;
}

// A caller's probe.
struct FnProbe<F> {
    pub f: F,
}

extend<T, F: fn(&T) i32> FnProbe<F> as SortProbe<T> {
    @always_inline
    pub fn probe(self: FnProbe<F>, e: &T) i32 {
        return self.f(e);
    }
}

// The target key in the order of a key.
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

// Whether two adjacent elements belong to one run of a deduplication.
interface SortSame<T>: Copy {
    fn same(self: Self, earlier: &T, later: &T) bool;
}

// A caller's relation.
struct FnSame<F> {
    pub f: F,
}

extend<T, F: fn(&T, &T) bool> FnSame<F> as SortSame<T> {
    @always_inline
    pub fn same(self: FnSame<F>, earlier: &T, later: &T) bool {
        return self.f(earlier, later);
    }
}

// Equal keys.
struct KeySame<K, F> {
    pub f: F,
}

extend<T, K: Eq, F: fn(&T) K> KeySame<K, F> as SortSame<T> {
    @always_inline
    pub fn same(self: KeySame<K, F>, earlier: &T, later: &T) bool {
        return self.f(earlier) == self.f(later);
    }
}

// Exchange two slots of slice `v`.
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

// Reverse `v[lo..hi)` in place.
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

// Insert `v[i]` into the sorted prefix `v[lo..i)`, after every element it does not precede (stable).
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

// Insert `v[lo]` into the sorted suffix `v[lo + 1..hi)`, before every element that does not precede it (stable).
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

// Restore the max-heap order of `v[0..n)` below `root` by moving the hole down to a leaf along the
// larger children, then the value back up (Floyd): about log2(n) comparisons instead of 2 * log2(n).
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
        // `i < n / 2` is `2 * i + 1 < n`, the first child in the heap.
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

// Move `v[i0]` up the max-heap `v[0..i0]`.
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

// Move the largest element of the heap `v[0..n)` to `v[n - 1]`; `v[0..n - 1)` stays a heap.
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

// Order three indices in `[lo, hi)` so `v[b]` is their median, counting the swaps of indices.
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

// A pivot index in `[lo, hi)` and how many pivot comparisons swapped: none means the input looks
// ascending, SORT_PIVOT_SWAPS_MAX or more that it looks descending.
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
            // Tukey's ninther: each of the three becomes the median of itself and its neighbours.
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

// Swap three elements at pseudo-random positions around the middle of `v[lo..hi)`: after an unbalanced
// partition this breaks the patterns an adversary or a regular input built for the pivot rule.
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
        // xorshift64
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

// Sort a nearly sorted `v[lo..hi)` by fixing at most a few out-of-order pairs: true when it is sorted.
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

// Move the elements of `v[lo..hi)` that satisfy `pred(_, &v[piv])` before the others, by a branchless
// Lomuto pass: the slot of the first element is a gap that walks right, so each step is two moves and
// no branch. Returns how many satisfy `pred`. `piv` lies outside `[lo, hi)`.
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

// Hoare partition of `v[lo..hi)` against `v[piv]`: moves only misplaced elements (for large `T` or
// descending runs). Always in bounds and a permutation for any predicate.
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

// Hoare partition of `v[lo..hi)`: moves elements satisfying `left` before the others, returning the
// split offset relative to `lo` (`0..=hi - lo`). Always in bounds and a permutation for any predicate.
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

// Remove unused `part_hoare`.

// Partition `v[lo..hi)` around the pivot at `pi`: elements less than it, the pivot at the returned
// index `mid` (`lo <= mid < hi`), the rest. Also reports whether the input was already partitioned.
// With `hoare`, the Hoare pass: on descending input it swaps mirror pairs, so both sides come out
// ascending, where the gap pass would move every element.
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

// Partition `v[lo..hi)` around the pivot at `pi` known to equal every element not greater than it (the
// previous pivot is not less than it): the elements equal to it first. Returns how many, pivot
// included.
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

// Max-heap predicate on subrange `v[lo..lo + n)` from node `start`.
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

// Top-down sift-down on `v[lo..lo + n)` from `root` for the PDQSort worst-case heapsort fallback.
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

// Heapsort `v[lo..hi)` in place: O(n log n) worst-case fallback for PDQSort.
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

// Pattern-defeating quicksort of `v[lo0..hi0)`. When `has_pred0` is true, `v[pred0]` is a pivot to the
// left of `lo0` that is not greater than any element in `[lo0, hi0)`. After `limit0` unbalanced
// partitions the rest is heapsorted.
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
            pdq_heapsort(v, lo, hi, less);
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
            // Descending input: reversed, it is ascending.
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
        // Recurse into the shorter side and loop on the longer one: O(log n) stack.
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

// Copy one element from `src[si]` to non-overlapping `dst[di]` without dropping the old slot.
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

// Move one element within `v` from `si` to `di` without dropping the old slot.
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

// Merge runs `v[a..m)` and `v[m..b)` into disjoint `d[0..b - a)`, stable: an element of `v[m..b)`
// goes first only when it is less. Always produces a permutation of `v[a..b)` even for a non-SWO comparator.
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

// Merge runs `v[a..m)` and `v[m..b)` into disjoint `d[0..b - a)`, stable, from both ends at once
// (two independent comparison chains for `min(la, lb)` steps, then the remainder). If a non-SWO
// comparator causes the front and back cursors to cross, falls back to `stable_merge_linear` so the
// output is always a valid permutation.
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

// Merge the sorted runs `v[a..m)` and `v[m..b)` in place through `buf`, which holds the shorter run,
// stable: the shorter run moves to `buf`, then the merge fills `v[a..b)` from the end the other run
// does not occupy.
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

// Merge the sorted runs `v[a..m)` and `v[m..b)` in place, stable, by symmetric comparisons and
// rotations (Kim and Kutzner, "Stable Minimum Storage Merging by Symmetric Comparisons", ESA 2004):
// O(m log(n / m + 1)) comparisons for the shorter run m, and no memory beyond O(log n) stack. A
// sub-merge whose shorter run fits `buf.len()` elements is the buffered merge.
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
        // One element on the left: binary search its place in the right run, then shift it there.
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
        // One element on the right: its place is after every left element not greater than it.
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

// Position of the most significant differing bit of the binary expansions of `(s1 + e1) / (2 * n)` and
// `(e1 + e2) / (2 * n)` for adjacent runs `[s1, e1)` and `[e1, e2)` in `[0, n)` (Powersort, Munro and
// Wild, ESA 2018).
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

// Scan the next natural run starting at `start` in `v[lo..hi)`: non-decreasing as is, or strictly
// descending reversed in place (preserving stability). Short runs are extended to `STABLE_BLOCK` by
// insertion sort. Returns the run's end index.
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

// Merge adjacent sorted runs `v[a..m)` and `v[m..b)` using `buf` when the shorter side fits, else in
// place via `stable_symmerge`. Skips pairs already in order.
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

// Stable Powersort (Munro and Wild, ESA 2018) of `v[lo..hi)` using `buf`: scans natural runs, merges
// them in optimal binary-tree order, and uses buffered merge when the shorter run fits `buf` or
// `stable_symmerge` otherwise.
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

// Stable sort of `v[0..v.len())` with scratch from `alloc`. Input that is one ascending or strictly
// descending run finishes in n - 1 comparisons without allocating; all other inputs run Powersort
// with scratch for `n` elements.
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
    while asc < n && !less.lt(&unsafe v.ptr[asc], &unsafe v.ptr[asc - 1])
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
    if asc == 1 {
        let mut desc: usize = 1;
        while desc < n && less.lt(&unsafe v.ptr[desc], &unsafe v.ptr[desc - 1])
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
    // `n * sizeof(T)` stays within `isize::MAX`: the `requires` bounds `n` by the quotient.
    arith::mul_le(n as int, isize::MAX as int / sizeof(T) as int, sizeof(T) as int);
    arith::div_mod(isize::MAX as int, sizeof(T) as int);
    let mut alloc = alloc0;
    let buf = (unsafe alloc.alloc(n * sizeof(T), alignof(T))) as *mut T;
    stable_powersort(v, 0, n, less, unsafe SliceMut::<T> { ptr: buf, len: n });
    unsafe alloc.dealloc(buf, n * sizeof(T), alignof(T));
}

// Verified LSD radix sort moved below `sort_stable_in_place_impl`.

// Merge moved above `powersort_power`.

// Copy `count` elements from `src[si..si + count)` to non-overlapping `dst[di..di + count)`.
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

// Move `count` elements within `v` from `[si..si + count)` to `[di..di + count)` (may overlap).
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

// Conjoined triple-reversal rotation (Branch 5 of `stable_rotate_slice`, 0 buffer).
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
    unsafe {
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
            let t = v.ptr[lo + b];
            v.ptr[lo + b] = v.ptr[lo + a];
            v.ptr[lo + a] = v.ptr[lo + c];
            v.ptr[lo + c] = v.ptr[lo + d];
            v.ptr[lo + d] = t;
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
            let t = v.ptr[lo + c];
            v.ptr[lo + c] = v.ptr[lo + d];
            v.ptr[lo + d] = v.ptr[lo + a];
            v.ptr[lo + a] = t;
            a += 1;
            c += 1;
        }
        ghost let sb = v.view();
        rot_trinity_mid_l(s0, sb, lo as int, hi as int, left as int, a as int, c as int, d as int);
        seq_reverse_slice(v, lo + a, lo + d);
        rot_trinity_after_rev(s0, sb, v.view(), lo as int, hi as int, left as int, a as int, d as int);
    }
}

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
    unsafe {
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
            let t = v.ptr[lo + b];
            v.ptr[lo + b] = v.ptr[lo + a];
            v.ptr[lo + a] = v.ptr[lo + c];
            v.ptr[lo + c] = v.ptr[lo + d];
            v.ptr[lo + d] = t;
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
            let t = v.ptr[lo + b];
            v.ptr[lo + b] = v.ptr[lo + a];
            v.ptr[lo + a] = v.ptr[lo + d];
            v.ptr[lo + d] = t;
            a += 1;
        }
        ghost let sb = v.view();
        rot_trinity_mid_r(s0, sb, lo as int, hi as int, left as int, a as int, b as int, d as int);
        seq_reverse_slice(v, lo + a, lo + d);
        rot_trinity_after_rev(s0, sb, v.view(), lo as int, hi as int, left as int, a as int, d as int);
    }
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

// Rotate `v[lo..hi)` left by `left` (blitsort's trinity rotation). When the shorter side fits `buf`,
// it waits there while one `memmove` shifts the other side: n moves at memory speed. When the sides
// differ by at most `buf.len()`, that difference waits in `buf` while the sides trade places pairwise:
// about n moves. Otherwise a conjoined triple reversal: each element moves once, through four-element
// cycles.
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
    let n = hi - lo;
    seq_eq_outside_refl(s0, lo as int, hi as int);
    part_base_init::<T, P>(s0, buf.view(), p0, lo as int, hi as int);
    let mut m: usize = 0;
    let mut i: usize = 0;
    while i < n
        invariant 0 <= m && m <= i && i <= n
        invariant v.view().len() == s0.len() && piv.view().len() == p0.len() && buf.view().len() == old(buf.view()).len()
        invariant cell_free::<T>() ==> piv.view() == p0 && seq_eq_outside(v.view(), s0, lo as int, hi as int)
        invariant cell_free::<T>() ==> forall q in (lo + i) as int..hi as int { v.view()[q] == s0[q] }
        invariant cell_free::<T>() ==> part_base_perm(
            v.view(),
            buf.view(),
            s0,
            lo as int,
            hi as int,
            i as int,
            m as int,
        )
        invariant cell_free::<T>() && P::pure() ==> part_base_inv::<T, P>(
            v.view(),
            buf.view(),
            s0,
            p0,
            lo as int,
            hi as int,
            i as int,
            m as int,
        )
        decreases n as int - i as int
    {
        let go = left.test(&unsafe v.ptr[lo + i], &unsafe piv.ptr[0]);
        ghost let v_pre = v.view();
        ghost let b_pre = buf.view();
        slice_copy_one(buf, i - m, v, lo + i);
        slice_copy_one(v, lo + m, buf, i - m);
        part_base_step_cf::<T, P>(
            s0,
            v_pre,
            v.view(),
            b_pre,
            buf.view(),
            p0,
            lo as int,
            hi as int,
            i as int,
            m as int,
            go,
        );
        m += go as usize;
        i += 1;
    }
    ghost let v_mid = v.view();
    slice_copy(v, lo + m, buf, 0, n - m);
    part_base_finish_cf::<T, P>(s0, v_mid, buf.view(), v.view(), p0, lo as int, hi as int, m as int);
    return lo + m;
}

// Stable partition of `v[lo..hi)`: the elements that satisfy `left` keep their order at the front,
// the others theirs after them; returns the split index `r` in `lo..=hi`. A run of at most
// `buf.len()` elements takes one branchless pass; a longer run partitions its halves and joins them
// with one rotation: O(n log(n / room)) moves.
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

// Copy a pivot for `v[lo..hi)` to `piv[0]`: the median of 9 spread samples up to STABLE_SAMPLE_MIN
// elements, else of about the cube root of n samples (32 up to `buf.len()`), sorted in `buf`. False
// when the larger sample's ends are equal: the run is then mostly one key, which a quicksort serves
// badly.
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
            let a = stable_partition_pivot(v, lo, hi, piv, BelowLess::<T, L> { less: less }, buf);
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
        let a = stable_partition_pivot(v, lo, hi, piv, UpToLess::<T, L> { less: less }, buf);
        ghost let s1 = v.view();
        quick_part_upto_cf::<T, L>(less, s0, sb_u, s1, pv, lo as int, a as int, hi as int, hi0 as int);
        if a == hi {
            // The pivot is the largest key: its copies end the run.
            let a2 = stable_partition_pivot(v, lo, hi, piv, BelowLess::<T, L> { less: less }, buf);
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

// Stable quicksort of `v[lo..hi0)` in place (blitsort's rotate quicksort): split by a sampled pivot
// with `stable_partition_pivot`, recurse into the greater side, loop on the rest. When a later pivot
// equals the one before it (every element of the rest is at most that one), a strict split ends all
// its copies at once, so many equal keys cost linear time. A run of at most STABLE_QUICK_MIN
// elements, a run of mostly one key and a run past `depth0` levels take Powersort: O(n log n)
// comparisons in the worst case. Pivot copies live in this frame: elements of at most 64 bytes.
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

// Stable sort of `v[0..v.len())` with no heap memory: a STABLE_STACK_BYTES stack buffer serves the
// partitions, rotations and short merges. Sorted input and strictly descending input end after one pass.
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
    while i < n && !less.lt(&unsafe v.ptr[i], &unsafe v.ptr[i - 1])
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
        while j < n && less.lt(&unsafe v.ptr[j], &unsafe v.ptr[j - 1])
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
    // The buffer holds whole elements of an alignment it meets, else none.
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

// Unsigned order-preserving byte key of a builtin 1..=8-byte integer (`k ^ sign_bit` for signed)
// or IEEE-754 f32/f64 (`f32_total_key`/`f64_total_key`).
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

// Stable least-significant-digit radix sort of builtin 1..=8-byte integers and IEEE-754 floats through `buf`.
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
    if n >= 32 && !(unsafe v.ptr[1].cmp(&unsafe v.ptr[0]) < 0) {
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
    while i < n && !(unsafe v.ptr[i].cmp(&unsafe v.ptr[i - 1]) < 0)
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
        while j < n && unsafe v.ptr[j].cmp(&unsafe v.ptr[j - 1]) < 0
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

// Median of medians: reorder `v[lo0..hi0)` so `v[k]` holds the element sorted order puts there in
// linear time whatever the input.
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
        // The median of each group of five moves to the front.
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

// Introselect: reorder `v[0..v.len())` so `v[k]` holds the element sorted order puts there, nothing
// before it greater and nothing after it less.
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
        // Samples in order or all reversed: the Hoare pass, which moves nothing already on its side,
        // where the branchless pass writes every element.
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

// Move the first element of every run that `same` joins to the front, in order: the kept length.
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
        if !same.same(&unsafe v.ptr[w - 1], &unsafe v.ptr[r]) {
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

// Rotate `v` left by `mid`: `stable_rotate_slice` through a stack buffer, or with none when the
// sequence is at most ROTATE_DIRECT_BYTES (zeroing the buffer would cost more than it saves).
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

// Binary search of `v[0..n)` ordered by `cmp`: `Ok` of a match or `Err` of the insertion point. The
// bisection keeps no early exit, so each halving is one comparison and a conditional move.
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

/// Restore the max-heap order of `v` after its first element changed (a heap's top, modified in
/// place): one sift down, O(log n). For `std::collections::heap`.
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
    /// A borrowing iterator over the elements in order, double-ended, with an exact size.
    pub const fn iter(self: &Slice<T>) VecIter<T>
        ensures |r| r.idx == 0 && r.stop == self.len && r.data == self.ptr
    {
        return VecIter::<T> { data: self.ptr, idx: 0, stop: self.len };
    }

    /// The views `[0, mid)` and `[mid, len)`; panics when `mid > len`.
    pub const fn split_at(self: &Slice<T>, mid: usize) ([]T, []T) {
        if mid > self.len {
            panic("Slice::split_at: index out of bounds");
        }
        return (
            unsafe Slice::<T> { ptr: self.ptr, len: mid },
            unsafe Slice::<T> { ptr: self.ptr + mid, len: self.len - mid }
        );
    }

    /// Binary search of a sequence ordered by `cmp(element)` (negative: the element comes before the
    /// target): `Ok(i)` of a matching element (any one when several match), or `Err(i)`, where the
    /// target would be inserted to keep the order. O(log n).
    pub fn binary_search_by<F: fn(&T) i32>(self: &Slice<T>, cmp: F) Result<usize, usize> {
        return seq_bisect(self.ptr, self.len, FnProbe::<F> { f: cmp });
    }

    /// `binary_search_by` on a key that orders the sequence.
    pub fn binary_search_by_key<K: Ord, F: fn(&T) K>(self: &Slice<T>, key: &K, f: F) Result<usize, usize> {
        return seq_bisect(self.ptr, self.len, KeyProbe::<K, F> { key: key, f: f });
    }

    /// The index of the first element for which `pred` is false, in a sequence where every element
    /// that satisfies it comes first (C++ partition_point, lower_bound). O(log n).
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

    /// True when `cmp` orders every adjacent pair (`cmp(a, b) <= 0`).
    pub fn is_sorted_by<F: fn(&T, &T) i32>(self: &Slice<T>, cmp: F) bool {
        let mut i: usize = 1;
        while i < self.len {
            if cmp(&unsafe self.ptr[i - 1], &unsafe self.ptr[i]) > 0 {
                return false;
            }
            i += 1;
        }
        return true;
    }

    /// True when the keys of adjacent elements never decrease.
    pub fn is_sorted_by_key<K: Ord, F: fn(&T) K>(self: &Slice<T>, key: F) bool {
        let mut i: usize = 1;
        while i < self.len {
            if key(&unsafe self.ptr[i]) < key(&unsafe self.ptr[i - 1]) {
                return false;
            }
            i += 1;
        }
        return true;
    }

    /// True when every element that satisfies `pred` comes before every one that does not.
    pub fn is_partitioned<P: fn(&T) bool>(self: &Slice<T>, pred: P) bool {
        let mut i: usize = 0;
        while i < self.len && pred(&unsafe self.ptr[i]) {
            i += 1;
        }
        while i < self.len {
            if pred(&unsafe self.ptr[i]) {
                return false;
            }
            i += 1;
        }
        return true;
    }

    /// True when the sequence is a max-heap under `cmp` (every parent not less than its children).
    pub fn is_heap_by<F: fn(&T, &T) i32>(self: &Slice<T>, cmp: F) bool {
        let mut i: usize = 1;
        while i < self.len {
            if cmp(&unsafe self.ptr[(i - 1) / 2], &unsafe self.ptr[i]) < 0 {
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
    /// Binary search of an ascending sequence for `x` (see `binary_search_by`). O(log n).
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

    /// True when the elements never decrease.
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
            if (unsafe self.ptr[i]).cmp(&unsafe self.ptr[i - 1]) < 0 {
                return false;
            }
            i += 1;
        }
        return true;
    }

    /// True when the sequence is a max-heap.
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
            if (unsafe self.ptr[(i - 1) / 2]).cmp(&unsafe self.ptr[i]) < 0 {
                return false;
            }
            i += 1;
        }
        return true;
    }
}

extend<T: Eq> Slice<T> {
    /// True when an element equals `x`. O(n).
    pub const fn contains(self: &Slice<T>, x: &T) bool
        ensures |r| r == exists i in 0..self.len() as int { T::equiv(&self.view()[i], x) }
        panics if false
    {
        for i in 0..self.len
            invariant forall k in 0..i as int { !T::equiv(&self.view()[k], x) }
        {
            if unsafe self.ptr[i] == *x {
                return true;
            }
        }
        return false;
    }

    /// True when the sequence begins with `prefix`.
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
            if unsafe self.ptr[i] != unsafe prefix.ptr[i] {
                return false;
            }
        }
        return true;
    }

    /// True when the sequence ends with `suffix`.
    pub const fn ends_with(self: &Slice<T>, suffix: []T) bool
        ensures |r| r == (suffix.len() <= self.len() && seq_equiv(
            self.view().skip((self.len() - suffix.len()) as int),
            suffix.view(),
        ))
        panics if false
    {
        if suffix.len > self.len {
            return false;
        }
        let off = self.len - suffix.len;
        for i in 0..suffix.len
            invariant forall k in 0..i as int { T::equiv(&self.view()[off as int + k], &suffix.view()[k]) }
        {
            if unsafe self.ptr[off + i] != unsafe suffix.ptr[i] {
                return false;
            }
        }
        return true;
    }
}

extend<T: Eq> Slice<T> as Eq {
    /// The same length, and equivalent elements in order.
    spec fn equiv(self: &Slice<T>, other: &Slice<T>) bool {
        return seq_equiv(self.view(), other.view());
    }

    pub fn eq(self: &Slice<T>, other: &Slice<T>) bool {
        if self.len != other.len {
            return false;
        }
        // Integers and booleans are equal when their bytes are: one `memcmp`, which the optimizer expands
        // for a length it knows.
        let k = type_info::<T>().kind;
        if k == TypeTag::Int || k == TypeTag::Uint || k == TypeTag::Bool {
            return self.len == 0 || unsafe memcmp(self.ptr, other.ptr, self.len * sizeof(T)) == 0;
        }
        for i in 0..self.len
            invariant forall k in 0..i as int { T::equiv(&self.view()[k], &other.view()[k]) }
        {
            if unsafe self.ptr[i] != unsafe other.ptr[i] {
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

// Lexicographic: the first unequal element decides, then the length.
extend<T: Ord> Slice<T> as Ord {
    /// The elements' lexicographic order (`seq_less`).
    spec fn less(self: &Slice<T>, other: &Slice<T>) bool {
        return seq_less(self.view(), other.view());
    }

    pub fn cmp(self: &Slice<T>, other: &Slice<T>) i32 {
        let n = self.len.min(other.len);
        for i in 0..n
            invariant forall k in 0..i as int { T::equiv(&self.view()[k], &other.view()[k]) }
        {
            let c = (unsafe self.ptr[i]).cmp(&unsafe other.ptr[i]);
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

    /// The length, then every element, as `Vector::hash_into`.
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
            (unsafe self.ptr[i]).hash_into(h);
        }
    }
}

extend<T: Format> Slice<T> as Format {
    /// `[e0, e1, ...]` with each element rendered through its own `fmt`.
    pub fn fmt(self: &Slice<T>) String {
        let mut s = String::from_str("[");
        for i in 0..self.len {
            if i > 0 {
                s.push_str(", ");
            }
            let es = (unsafe self.ptr[i]).fmt();
            s.push_string(&es);
        }
        s.push_str("]");
        return s;
    }
}

/// A borrowing iterator over the elements of a `[]mut T`, yielding `&mut T` in order. Double-ended,
/// with an exact size.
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

// The mutating algorithms take the view by value: it is reborrowed for the call, as a `[]mut T`
// argument is, so they need no `mut` binding and conflict with any live borrow of an element.
extend<T> SliceMut<T> {
    /// The read-only view of the same elements.
    pub const fn as_slice(self: &SliceMut<T>) []T {
        return unsafe Slice::<T> { ptr: self.ptr, len: self.len };
    }

    /// A borrowing iterator over the elements, yielding `&mut T`.
    pub const fn iter_mut(self: SliceMut<T>) SliceIterMut<T>
        ensures |r| r.idx == 0 && r.stop == self.len && r.data == self.ptr
    {
        return SliceIterMut::<T> { data: self.ptr, idx: 0, stop: self.len };
    }

    /// The writable views `[0, mid)` and `[mid, len)`; panics when `mid > len`.
    pub const fn split_at_mut(self: SliceMut<T>, mid: usize) ([]mut T, []mut T) {
        if mid > self.len {
            panic("SliceMut::split_at_mut: index out of bounds");
        }
        return (
            unsafe SliceMut::<T> { ptr: self.ptr, len: mid },
            unsafe SliceMut::<T> { ptr: self.ptr + mid, len: self.len - mid }
        );
    }

    /// Exchange the elements at `i` and `j`; panics when either is out of bounds.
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

    /// Reverse the order of the elements.
    pub const fn reverse(self: SliceMut<T>)
        ensures self.view().len() == old(self.view()).len()
        ensures forall k in 0..self.len() as int { self.view()[k] == old(self.view())[self.len() as int - 1 - k] }
        ensures seq_perm(self.view(), old(self.view()))
        panics if false
    {
        seq_reverse_slice(self, 0, self.len);
    }

    /// Rotate so the element at `mid` comes first; panics when `mid > len`. O(n).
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

    /// Rotate so the last `k` elements come first; panics when `k > len`. O(n).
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

    /// Exchange every element with the one at the same index of `other`; panics on a length mismatch.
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

    /// Sort by `cmp` (negative: `a` before `b`), unstable: pattern-defeating quicksort, O(n log n)
    /// worst case, no allocation.
    pub const fn sort_by<F: fn(&T, &T) i32>(self: SliceMut<T>, cmp: F)
        ensures self.view().len() == old(self.view()).len()
        ensures cell_free::<T>() ==> seq_perm(self.view(), old(self.view()))
        panics if true
    {
        sort_unstable(self, 0, self.len, CmpLess::<T, F> { f: cmp });
    }

    /// Sort by a key, unstable. The key is computed twice per comparison.
    pub const fn sort_by_key<K: Ord, F: fn(&T) K>(self: SliceMut<T>, key: F)
        ensures self.view().len() == old(self.view()).len()
        ensures cell_free::<T>() ==> seq_perm(self.view(), old(self.view()))
        panics if true
    {
        sort_unstable(self, 0, self.len, KeyLess::<T, K, F> { f: key });
    }

    /// Stable sort by `cmp` with scratch for `len` elements from the C heap.
    pub fn sort_stable_by<F: fn(&T, &T) i32>(self: SliceMut<T>, cmp: F)
        ensures self.view().len() == old(self.view()).len()
        ensures cell_free::<T>() ==> seq_perm(self.view(), old(self.view()))
        panics if true
    {
        sort_stable_impl(self, Global {}, CmpLess::<T, F> { f: cmp });
    }

    /// Stable sort by `cmp` with scratch for `len` elements from `alloc`, released before return.
    pub fn sort_stable_by_in<A: Allocator, F: fn(&T, &T) i32>(self: SliceMut<T>, alloc: A, cmp: F)
        ensures self.view().len() == old(self.view()).len()
        ensures cell_free::<T>() ==> seq_perm(self.view(), old(self.view()))
        panics if true
    {
        sort_stable_impl(self, alloc, CmpLess::<T, F> { f: cmp });
    }

    /// Stable sort by a key. The key is computed twice per comparison.
    pub fn sort_stable_by_key<K: Ord, F: fn(&T) K>(self: SliceMut<T>, key: F)
        ensures self.view().len() == old(self.view()).len()
        ensures cell_free::<T>() ==> seq_perm(self.view(), old(self.view()))
        panics if true
    {
        sort_stable_impl(self, Global {}, KeyLess::<T, K, F> { f: key });
    }

    /// Stable sort by `cmp` in place: no heap memory (a 4 KiB stack buffer), O(n log n) comparisons and
    /// O(n log^2 n) moves in the worst case. Slower than `sort_stable_by` (about 1.25x on a million
    /// random keys), which borrows a scratch block of `len` elements.
    pub fn sort_stable_in_place_by<F: fn(&T, &T) i32>(self: SliceMut<T>, cmp: F)
        ensures self.view().len() == old(self.view()).len()
        ensures cell_free::<T>() ==> seq_perm(self.view(), old(self.view()))
        panics if true
    {
        sort_stable_in_place_impl(self, CmpLess::<T, F> { f: cmp });
    }

    /// Stable sort by a key in place, as `sort_stable_in_place_by`.
    pub fn sort_stable_in_place_by_key<K: Ord, F: fn(&T) K>(self: SliceMut<T>, key: F)
        ensures self.view().len() == old(self.view()).len()
        ensures cell_free::<T>() ==> seq_perm(self.view(), old(self.view()))
        panics if true
    {
        sort_stable_in_place_impl(self, KeyLess::<T, K, F> { f: key });
    }

    /// Stable sort by a key with scratch from `alloc`.
    pub fn sort_stable_by_key_in<A: Allocator, K: Ord, F: fn(&T) K>(self: SliceMut<T>, alloc: A, key: F)
        ensures self.view().len() == old(self.view()).len()
        ensures cell_free::<T>() ==> seq_perm(self.view(), old(self.view()))
        panics if true
    {
        sort_stable_impl(self, alloc, KeyLess::<T, K, F> { f: key });
    }

    /// Reorder so the element at `k` is the one sorted order puts there, with nothing greater before it
    /// and nothing less after it (C++ nth_element); panics when `k >= len`. O(n) worst case.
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

    /// `select_nth_unstable_by` on a key.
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

    /// Move every element that satisfies `pred` before every one that does not, and return how many
    /// satisfy it. Not stable; each element moves at most once. O(n).
    pub fn partition<P: fn(&T) bool>(self: SliceMut<T>, pred: P) usize
        ensures |r| r <= self.len() && self.view().len() == old(self.view()).len()
        ensures cell_free::<T>() ==> seq_perm(self.view(), old(self.view()))
        panics if true
    {
        return part_hoare_slice(self, 0, self.len, FnPred::<P> { f: pred });
    }

    /// Keep the first element of every run of consecutive elements that `same(earlier, later)` joins,
    /// in order, at the front; move the others behind them. Returns the length of the kept prefix. O(n).
    pub fn partition_dedup_by<F: fn(&T, &T) bool>(self: SliceMut<T>, same: F) usize
        ensures |r| r <= self.len() && self.view().len() == old(self.view()).len()
        ensures cell_free::<T>() ==> seq_perm(self.view(), old(self.view()))
        panics if true
    {
        return seq_dedup(self, FnSame::<F> { f: same });
    }

    /// `partition_dedup_by` on a key.
    pub fn partition_dedup_by_key<K: Eq, F: fn(&T) K>(self: SliceMut<T>, key: F) usize
        ensures |r| r <= self.len() && self.view().len() == old(self.view()).len()
        ensures cell_free::<T>() ==> seq_perm(self.view(), old(self.view()))
        panics if true
    {
        return seq_dedup(self, KeySame::<K, F> { f: key });
    }

    /// Reorder into a max-heap under `cmp` (C++ make_heap). O(n).
    pub fn heapify_by<F: fn(&T, &T) i32>(self: SliceMut<T>, cmp: F)
        ensures self.view().len() == old(self.view()).len()
        ensures cell_free::<T>() ==> seq_perm(self.view(), old(self.view()))
        panics if true
    {
        heap_make(self, self.len, CmpLess::<T, F> { f: cmp });
    }

    /// Restore the heap after the last element was appended to the heap `[0, len - 1)` (C++ push_heap).
    /// O(log n).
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

    /// Move the largest element of the heap to the end; `[0, len - 1)` stays a heap (C++ pop_heap).
    /// O(log n).
    pub fn pop_heap_by<F: fn(&T, &T) i32>(self: SliceMut<T>, cmp: F)
        ensures self.view().len() == old(self.view()).len()
        ensures cell_free::<T>() ==> seq_perm(self.view(), old(self.view()))
        panics if true
    {
        heap_pop(self, self.len, CmpLess::<T, F> { f: cmp });
    }

    /// Sort a heap in ascending order (C++ sort_heap). O(n log n).
    pub fn sort_heap_by<F: fn(&T, &T) i32>(self: SliceMut<T>, cmp: F)
        ensures self.view().len() == old(self.view()).len()
        ensures cell_free::<T>() ==> seq_perm(self.view(), old(self.view()))
        panics if true
    {
        heap_sort(self, self.len, CmpLess::<T, F> { f: cmp });
    }
}

// SIMD sorting, partitioning, selection, and sortedness kernels for the ten primitive `SimdElement`
// numeric types (`i8`, `u8`, `i16`, `u16`, `i32`, `u32`, `i64`, `u64`, `f32`, `f64`).
//
// Each 4-lane (`i32`/`u32`/`f32`) or 4x2B (`i16`/`u16`) partition packs both `< piv` (lanes `0..lt`)
// and `>= piv` (lanes `lt..4`) in ONE `swizzle_or_zero` (`TBL`/`PSHUFB`) lookup, then stores to both
// write pointers without branches or a stack buffer (400 bytes of rodata tables total); 64-bit uses
// a zero-spill branchless Lomuto partition, and 8-bit uses a 16-lane network (`<= 64`) or 256-bucket
// counting sort with 16-byte SIMD fills (`> 64`). Floats convert in registers via `f32_total_key`/
// `f64_total_key` so memory loads and stores stay at the element type (`f32`/`f64`) under
// `-fstrict-aliasing` while matching `Ord` on `-0.0`, `+0.0`, and every NaN payload.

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

// Branchless SIMD total-order key bijection for `f32x4` and `f64x2`, matching `f32_total_key` and
// `f64_total_key` in `std/core.spc`.
@always_inline
const fn simd_f32_key_scalar(x: f32) u32
    panics if false
{
    let b = x.to_bits();
    if b >> 31 != 0 {
        return b ^ 0xFFFF_FFFFu32;
    }
    return b ^ 0x8000_0000u32;
}

@always_inline
const fn simd_f64_key_scalar(x: f64) u64
    panics if false
{
    let b = x.to_bits();
    if b >> 63 != 0 {
        return b ^ 0xFFFF_FFFF_FFFF_FFFFu64;
    }
    return b ^ 0x8000_0000_0000_0000u64;
}

@always_inline
const fn simd_f32_to_key(v: Simd<f32, 4>) Simd<u32, 4>
    panics if false
{
    let b = v.to_bits();
    let s = b.bitcast::<i32, 4>().wrapping_shr(Simd::<i32, 4>::splat(31));
    let mask = s.bitcast::<u32, 4>().wrapping_shr(Simd::<u32, 4>::splat(1)) | Simd::<u32, 4>::splat(0x8000_0000u32);
    return b ^ mask;
}

@always_inline
const fn simd_f32_from_key(k: Simd<u32, 4>) Simd<f32, 4>
    panics if false
{
    let s = k.bitcast::<i32, 4>().wrapping_shr(Simd::<i32, 4>::splat(31));
    let inv = s.bitcast::<u32, 4>() ^ Simd::<u32, 4>::splat(0xFFFF_FFFFu32);
    let mask = inv.wrapping_shr(Simd::<u32, 4>::splat(1)) | Simd::<u32, 4>::splat(0x8000_0000u32);
    return Simd::<f32, 4>::from_bits(k ^ mask);
}

@always_inline
const fn simd_f64_to_key(v: Simd<f64, 2>) Simd<u64, 2>
    panics if false
{
    let b = v.to_bits();
    let s = b.bitcast::<i64, 2>().wrapping_shr(Simd::<i64, 2>::splat(63));
    let mask = s.bitcast::<u64, 2>().wrapping_shr(Simd::<u64, 2>::splat(1)) | Simd::<u64, 2>::splat(
        0x8000_0000_0000_0000u64,
    );
    return b ^ mask;
}

@always_inline
const fn simd_f64_from_key(k: Simd<u64, 2>) Simd<f64, 2>
    panics if false
{
    let s = k.bitcast::<i64, 2>().wrapping_shr(Simd::<i64, 2>::splat(63));
    let inv = s.bitcast::<u64, 2>() ^ Simd::<u64, 2>::splat(0xFFFF_FFFF_FFFF_FFFFu64);
    let mask = inv.wrapping_shr(Simd::<u64, 2>::splat(1)) | Simd::<u64, 2>::splat(0x8000_0000_0000_0000u64);
    return Simd::<f64, 2>::from_bits(k ^ mask);
}

// Key adapter between a `SimdElement` value `T` and an integer vector lane `K` whose `<` matches `T::Ord`.
interface SimdOrder<T: SimdElement + Ord + Copy, K: SimdInt + Ord + Copy, const N: usize>: Copy {
    fn to_key(self: Self, x: T) K;
    fn key_max(self: Self) K;
    fn v_to_key(self: Self, v: Simd<T, N>) Simd<K, N>;
    fn v_from_key(self: Self, k: Simd<K, N>) Simd<T, N>;
}

@derive(Copy)
struct SimdIntOrder<T: Copy> {
    max_val: T,
}

extend<T: SimdInt + Ord + Copy, const N: usize> SimdIntOrder<T> as SimdOrder<T, T, N> {
    @always_inline
    pub const fn to_key(self: Self, x: T) T {
        return x;
    }

    @always_inline
    pub const fn key_max(self: Self) T {
        return self.max_val;
    }

    @always_inline
    pub const fn v_to_key(self: Self, v: Simd<T, N>) Simd<T, N> {
        return v;
    }

    @always_inline
    pub const fn v_from_key(self: Self, k: Simd<T, N>) Simd<T, N> {
        return k;
    }
}

@derive(Copy)
struct SimdF32Order {}

extend SimdF32Order as SimdOrder<f32, u32, 4> {
    @always_inline
    pub const fn to_key(self: Self, x: f32) u32 {
        return simd_f32_key_scalar(x);
    }

    @always_inline
    pub const fn key_max(self: Self) u32 {
        return u32::MAX;
    }

    @always_inline
    pub const fn v_to_key(self: Self, v: Simd<f32, 4>) Simd<u32, 4> {
        return simd_f32_to_key(v);
    }

    @always_inline
    pub const fn v_from_key(self: Self, k: Simd<u32, 4>) Simd<f32, 4> {
        return simd_f32_from_key(k);
    }
}

@derive(Copy)
struct SimdF64Order {}

extend SimdF64Order as SimdOrder<f64, u64, 2> {
    @always_inline
    pub const fn to_key(self: Self, x: f64) u64 {
        return simd_f64_key_scalar(x);
    }

    @always_inline
    pub const fn key_max(self: Self) u64 {
        return u64::MAX;
    }

    @always_inline
    pub const fn v_to_key(self: Self, v: Simd<f64, 2>) Simd<u64, 2> {
        return simd_f64_to_key(v);
    }

    @always_inline
    pub const fn v_from_key(self: Self, k: Simd<u64, 2>) Simd<f64, 2> {
        return simd_f64_from_key(k);
    }
}

// Vectorized sortedness check over `v[lo..hi)` for any `SimdOrder`.
@trusted
const fn simd_is_sorted_vec<T: SimdElement + Ord + Copy, K: SimdInt + Ord + Copy, const N: usize, O: SimdOrder<T, K, N>>(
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
    while i.wrapping_add(N) < hi {
        let a = ord.v_to_key(unsafe load_unaligned::<T, N>(v.ptr + i));
        let b = ord.v_to_key(unsafe load_unaligned::<T, N>(v.ptr + i.wrapping_add(1)));
        if a.greater_than(b).any() {
            return false;
        }
        i = i.wrapping_add(N);
    }
    while i.wrapping_add(1) < hi {
        if ord.to_key(unsafe v.ptr[i]) > ord.to_key(unsafe v.ptr[i.wrapping_add(1)]) {
            return false;
        }
        i = i.wrapping_add(1);
    }
    return true;
}

@trusted
@always_inline
const fn simd_is_sorted_mut_vec<
    T: SimdElement + Ord + Copy,
    K: SimdInt + Ord + Copy,
    const N: usize,
    O: SimdOrder<T, K, N>
>(v: []mut T, lo: usize, hi: usize, ord: O) bool
    requires lo <= hi && hi <= v.len()
    ensures |r| v.view() == old(v.view()) && r == seq_sorted_range::<T, OrdLess<T>>(v.view(), lo as int, hi as int)
    panics if false
{
    return simd_is_sorted_vec::<T, K, N, O>(unsafe Slice::<T> { ptr: v.ptr, len: v.len }, lo, hi, ord);
}

// --- 2-lane (`i64`, `u64`, `f64`) bitonic sorting networks (up to 16 elements in 8 registers) ---

@always_inline
const fn simd_sort_v2<K: SimdInt>(v: Simd<K, 2>) Simd<K, 2>
    panics if false
{
    let m1 = Mask::<2>::from_array([false, true]);
    let s1 = swizzle(v, [1, 0]);
    return m1.choose(v.max(s1), v.min(s1));
}

@always_inline
const fn simd_merge2_v2<K: SimdInt>(a: Simd<K, 2>, b: Simd<K, 2>) (Simd<K, 2>, Simd<K, 2>)
    panics if false
{
    let br = swizzle(b, [1, 0]);
    return (simd_sort_v2(a.min(br)), simd_sort_v2(a.max(br)));
}

@always_inline
const fn simd_sort4_v2<K: SimdInt>(v0: Simd<K, 2>, v1: Simd<K, 2>) (Simd<K, 2>, Simd<K, 2>)
    panics if false
{
    return simd_merge2_v2(simd_sort_v2(v0), simd_sort_v2(v1));
}

@always_inline
const fn simd_merge4_v2<K: SimdInt>(a0: Simd<K, 2>, a1: Simd<K, 2>, b0: Simd<K, 2>, b1: Simd<K, 2>) (
    Simd<K, 2>,
    Simd<K, 2>,
    Simd<K, 2>,
    Simd<K, 2>
)
    panics if false
{
    let rb0 = swizzle(b1, [1, 0]);
    let rb1 = swizzle(b0, [1, 0]);
    let x0 = a0.min(rb0);
    let y0 = a0.max(rb0);
    let x1 = a1.min(rb1);
    let y1 = a1.max(rb1);
    return (simd_sort_v2(x0.min(x1)), simd_sort_v2(x0.max(x1)), simd_sort_v2(y0.min(y1)), simd_sort_v2(y0.max(y1)));
}

@always_inline
const fn simd_sort8_v2<K: SimdInt>(v0: Simd<K, 2>, v1: Simd<K, 2>, v2: Simd<K, 2>, v3: Simd<K, 2>) (
    Simd<K, 2>,
    Simd<K, 2>,
    Simd<K, 2>,
    Simd<K, 2>
)
    panics if false
{
    let (a0, a1) = simd_sort4_v2(v0, v1);
    let (b0, b1) = simd_sort4_v2(v2, v3);
    return simd_merge4_v2(a0, a1, b0, b1);
}

@always_inline
const fn simd_merge8_v2<K: SimdInt>(
    a0: Simd<K, 2>,
    a1: Simd<K, 2>,
    a2: Simd<K, 2>,
    a3: Simd<K, 2>,
    b0: Simd<K, 2>,
    b1: Simd<K, 2>,
    b2: Simd<K, 2>,
    b3: Simd<K, 2>,
) (Simd<K, 2>, Simd<K, 2>, Simd<K, 2>, Simd<K, 2>, Simd<K, 2>, Simd<K, 2>, Simd<K, 2>, Simd<K, 2>)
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
    return (
        simd_sort_v2(p0.min(p1)),
        simd_sort_v2(p0.max(p1)),
        simd_sort_v2(p2.min(p3)),
        simd_sort_v2(p2.max(p3)),
        simd_sort_v2(q0.min(q1)),
        simd_sort_v2(q0.max(q1)),
        simd_sort_v2(q2.min(q3)),
        simd_sort_v2(q2.max(q3))
    );
}

@trusted
const fn simd_sort_small_v2<T: SimdElement + Ord + Copy, K: SimdInt + Ord + Copy, O: SimdOrder<T, K, 2>>(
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
    let n = hi.wrapping_sub(lo);
    if n < 2 {
        return;
    }
    let p = unsafe (v.ptr + lo);
    if n == 2 {
        let a = unsafe p[0];
        let b = unsafe p[1];
        if ord.to_key(a) > ord.to_key(b) {
            unsafe p[0] = b;
            unsafe p[1] = a;
        }
        return;
    }
    let max_k = ord.key_max();
    if n <= 4 {
        let v0 = ord.v_to_key(unsafe load_unaligned::<T, 2>(p));
        let mut buf: [K; 2] = [max_k; 2];
        let bp = (&mut buf[0]) as *mut K;
        for i in 2..n {
            unsafe bp[i.wrapping_sub(2)] = ord.to_key(unsafe p[i]);
        }
        let (r0, r1) = simd_sort4_v2(v0, Simd::<K, 2>::from_array(buf));
        unsafe store_unaligned(p, ord.v_from_key(r0));
        let s1 = ord.v_from_key(r1).to_array();
        let sp = (&s1[0]) as *const T;
        for i in 2..n {
            unsafe p[i] = unsafe sp[i.wrapping_sub(2)];
        }
        return;
    }
    if n <= 8 {
        let v0 = ord.v_to_key(unsafe load_unaligned::<T, 2>(p));
        let v1 = ord.v_to_key(unsafe load_unaligned::<T, 2>(p + 2));
        let mut buf: [K; 4] = [max_k; 4];
        let bp = (&mut buf[0]) as *mut K;
        for i in 4..n {
            unsafe bp[i.wrapping_sub(4)] = ord.to_key(unsafe p[i]);
        }
        let (r0, r1, r2, r3) = simd_sort8_v2(
            v0,
            v1,
            unsafe load_unaligned::<K, 2>(bp),
            unsafe load_unaligned::<K, 2>(bp + 2),
        );
        unsafe store_unaligned(p, ord.v_from_key(r0));
        unsafe store_unaligned(p + 2, ord.v_from_key(r1));
        let mut out: [T; 4] = [unsafe p[0]; 4];
        let op = (&mut out[0]) as *mut T;
        unsafe store_unaligned(op, ord.v_from_key(r2));
        unsafe store_unaligned(op + 2, ord.v_from_key(r3));
        for i in 4..n {
            unsafe p[i] = unsafe op[i.wrapping_sub(4)];
        }
        return;
    }
    let (a0, a1, a2, a3) = simd_sort8_v2(
        ord.v_to_key(unsafe load_unaligned::<T, 2>(p)),
        ord.v_to_key(unsafe load_unaligned::<T, 2>(p + 2)),
        ord.v_to_key(unsafe load_unaligned::<T, 2>(p + 4)),
        ord.v_to_key(unsafe load_unaligned::<T, 2>(p + 6)),
    );
    let mut b_buf: [K; 8] = [max_k; 8];
    let bp = (&mut b_buf[0]) as *mut K;
    for i in 8..n {
        unsafe bp[i.wrapping_sub(8)] = ord.to_key(unsafe p[i]);
    }
    let (b0, b1, b2, b3) = simd_sort8_v2(
        unsafe load_unaligned::<K, 2>(bp),
        unsafe load_unaligned::<K, 2>(bp + 2),
        unsafe load_unaligned::<K, 2>(bp + 4),
        unsafe load_unaligned::<K, 2>(bp + 6),
    );
    let (r0, r1, r2, r3, r4, r5, r6, r7) = simd_merge8_v2(a0, a1, a2, a3, b0, b1, b2, b3);
    unsafe store_unaligned(p, ord.v_from_key(r0));
    unsafe store_unaligned(p + 2, ord.v_from_key(r1));
    unsafe store_unaligned(p + 4, ord.v_from_key(r2));
    unsafe store_unaligned(p + 6, ord.v_from_key(r3));
    let mut out: [T; 8] = [unsafe p[0]; 8];
    let op = (&mut out[0]) as *mut T;
    unsafe store_unaligned(op, ord.v_from_key(r4));
    unsafe store_unaligned(op + 2, ord.v_from_key(r5));
    unsafe store_unaligned(op + 4, ord.v_from_key(r6));
    unsafe store_unaligned(op + 6, ord.v_from_key(r7));
    for i in 8..n {
        unsafe p[i] = unsafe op[i.wrapping_sub(8)];
    }
}

// --- 4-lane (`i32`, `u32`, `f32`) bitonic sorting networks (up to 32 elements in 8 registers) ---

@always_inline
const fn simd_clean_v4<K: SimdInt>(v: Simd<K, 4>) Simd<K, 4>
    panics if false
{
    let m2 = Mask::<4>::from_array([false, false, true, true]);
    let m1 = Mask::<4>::from_array([false, true, false, true]);
    let s2 = swizzle(v, [2, 3, 0, 1]);
    let v1 = m2.choose(v.max(s2), v.min(s2));
    let s1 = swizzle(v1, [1, 0, 3, 2]);
    return m1.choose(v1.max(s1), v1.min(s1));
}

@always_inline
const fn simd_sort_v4<K: SimdInt>(v: Simd<K, 4>) Simd<K, 4>
    panics if false
{
    let m1 = Mask::<4>::from_array([false, true, false, true]);
    let m2 = Mask::<4>::from_array([false, false, true, true]);
    let s1 = swizzle(v, [1, 0, 3, 2]);
    let v1 = m1.choose(v.max(s1), v.min(s1));
    let s2 = swizzle(v1, [3, 2, 1, 0]);
    let v2 = m2.choose(v1.max(s2), v1.min(s2));
    let s3 = swizzle(v2, [1, 0, 3, 2]);
    return m1.choose(v2.max(s3), v2.min(s3));
}

@always_inline
const fn simd_merge2_v4<K: SimdInt>(a: Simd<K, 4>, b: Simd<K, 4>) (Simd<K, 4>, Simd<K, 4>)
    panics if false
{
    let br = swizzle(b, [3, 2, 1, 0]);
    return (simd_clean_v4(a.min(br)), simd_clean_v4(a.max(br)));
}

@always_inline
const fn simd_merge4_v4<K: SimdInt>(a0: Simd<K, 4>, a1: Simd<K, 4>, b0: Simd<K, 4>, b1: Simd<K, 4>) (
    Simd<K, 4>,
    Simd<K, 4>,
    Simd<K, 4>,
    Simd<K, 4>
)
    panics if false
{
    let rb0 = swizzle(b1, [3, 2, 1, 0]);
    let rb1 = swizzle(b0, [3, 2, 1, 0]);
    let x0 = a0.min(rb0);
    let y0 = a0.max(rb0);
    let x1 = a1.min(rb1);
    let y1 = a1.max(rb1);
    return (simd_clean_v4(x0.min(x1)), simd_clean_v4(x0.max(x1)), simd_clean_v4(y0.min(y1)), simd_clean_v4(y0.max(y1)));
}

@always_inline
const fn simd_sort16_v4<K: SimdInt>(v0: Simd<K, 4>, v1: Simd<K, 4>, v2: Simd<K, 4>, v3: Simd<K, 4>) (
    Simd<K, 4>,
    Simd<K, 4>,
    Simd<K, 4>,
    Simd<K, 4>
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
    let t0 = interleave_low(b0, c1);
    let t1 = interleave_high(b0, c1);
    let t2 = interleave_low(c2, b3);
    let t3 = interleave_high(c2, b3);
    let s0 = shuffle(t0, t2, [0, 1, 4, 5]);
    let s1 = shuffle(t0, t2, [2, 3, 6, 7]);
    let s2 = shuffle(t1, t3, [0, 1, 4, 5]);
    let s3 = shuffle(t1, t3, [2, 3, 6, 7]);
    let (m0, m1) = simd_merge2_v4(s0, s1);
    let (m2, m3) = simd_merge2_v4(s2, s3);
    return simd_merge4_v4(m0, m1, m2, m3);
}

@always_inline
const fn simd_merge8_v4<K: SimdInt>(
    a0: Simd<K, 4>,
    a1: Simd<K, 4>,
    a2: Simd<K, 4>,
    a3: Simd<K, 4>,
    b0: Simd<K, 4>,
    b1: Simd<K, 4>,
    b2: Simd<K, 4>,
    b3: Simd<K, 4>,
) (Simd<K, 4>, Simd<K, 4>, Simd<K, 4>, Simd<K, 4>, Simd<K, 4>, Simd<K, 4>, Simd<K, 4>, Simd<K, 4>)
    panics if false
{
    let rb0 = swizzle(b3, [3, 2, 1, 0]);
    let rb1 = swizzle(b2, [3, 2, 1, 0]);
    let rb2 = swizzle(b1, [3, 2, 1, 0]);
    let rb3 = swizzle(b0, [3, 2, 1, 0]);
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
    return (
        simd_clean_v4(p0.min(p1)),
        simd_clean_v4(p0.max(p1)),
        simd_clean_v4(p2.min(p3)),
        simd_clean_v4(p2.max(p3)),
        simd_clean_v4(q0.min(q1)),
        simd_clean_v4(q0.max(q1)),
        simd_clean_v4(q2.min(q3)),
        simd_clean_v4(q2.max(q3))
    );
}

@trusted
const fn simd_sort_small_v4<T: SimdElement + Ord + Copy, K: SimdInt + Ord + Copy, O: SimdOrder<T, K, 4>>(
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
    let n = hi.wrapping_sub(lo);
    if n < 2 {
        return;
    }
    let p = unsafe (v.ptr + lo);
    if n == 2 {
        let a = unsafe p[0];
        let b = unsafe p[1];
        if ord.to_key(a) > ord.to_key(b) {
            unsafe p[0] = b;
            unsafe p[1] = a;
        }
        return;
    }
    let max_k = ord.key_max();
    let max_v = Simd::<K, 4>::splat(max_k);
    if n <= 4 {
        let mut buf: [K; 4] = [max_k; 4];
        let bp = (&mut buf[0]) as *mut K;
        for i in 0..n {
            unsafe bp[i] = ord.to_key(unsafe p[i]);
        }
        let s = ord.v_from_key(simd_sort_v4(Simd::<K, 4>::from_array(buf))).to_array();
        let sp = (&s[0]) as *const T;
        for i in 0..n {
            unsafe p[i] = unsafe sp[i];
        }
        return;
    }
    if n <= 8 {
        let v0 = simd_sort_v4(ord.v_to_key(unsafe load_unaligned::<T, 4>(p)));
        let mut buf: [K; 4] = [max_k; 4];
        let bp = (&mut buf[0]) as *mut K;
        for i in 4..n {
            unsafe bp[i.wrapping_sub(4)] = ord.to_key(unsafe p[i]);
        }
        let v1 = simd_sort_v4(Simd::<K, 4>::from_array(buf));
        let (r0, r1) = simd_merge2_v4(v0, v1);
        unsafe store_unaligned(p, ord.v_from_key(r0));
        let s1 = ord.v_from_key(r1).to_array();
        let sp = (&s1[0]) as *const T;
        for i in 4..n {
            unsafe p[i] = unsafe sp[i.wrapping_sub(4)];
        }
        return;
    }
    if n <= 16 {
        let v0 = ord.v_to_key(unsafe load_unaligned::<T, 4>(p));
        let v1 = ord.v_to_key(unsafe load_unaligned::<T, 4>(p + 4));
        let mut v2 = max_v;
        let mut v3 = max_v;
        if n >= 12 {
            v2 = ord.v_to_key(unsafe load_unaligned::<T, 4>(p + 8));
            if n == 16 {
                v3 = ord.v_to_key(unsafe load_unaligned::<T, 4>(p + 12));
            } else {
                let mut buf: [K; 4] = [max_k; 4];
                let bp = (&mut buf[0]) as *mut K;
                for i in 12..n {
                    unsafe bp[i.wrapping_sub(12)] = ord.to_key(unsafe p[i]);
                }
                v3 = Simd::<K, 4>::from_array(buf);
            }
        } else {
            let mut buf: [K; 4] = [max_k; 4];
            let bp = (&mut buf[0]) as *mut K;
            for i in 8..n {
                unsafe bp[i.wrapping_sub(8)] = ord.to_key(unsafe p[i]);
            }
            v2 = Simd::<K, 4>::from_array(buf);
        }
        let (r0, r1, r2, r3) = simd_sort16_v4(v0, v1, v2, v3);
        unsafe store_unaligned(p, ord.v_from_key(r0));
        unsafe store_unaligned(p + 4, ord.v_from_key(r1));
        if n >= 12 {
            unsafe store_unaligned(p + 8, ord.v_from_key(r2));
            if n == 16 {
                unsafe store_unaligned(p + 12, ord.v_from_key(r3));
            } else {
                let s3 = ord.v_from_key(r3).to_array();
                let sp = (&s3[0]) as *const T;
                for i in 12..n {
                    unsafe p[i] = unsafe sp[i.wrapping_sub(12)];
                }
            }
        } else {
            let s2 = ord.v_from_key(r2).to_array();
            let sp = (&s2[0]) as *const T;
            for i in 8..n {
                unsafe p[i] = unsafe sp[i.wrapping_sub(8)];
            }
        }
        return;
    }
    let (a0, a1, a2, a3) = simd_sort16_v4(
        ord.v_to_key(unsafe load_unaligned::<T, 4>(p)),
        ord.v_to_key(unsafe load_unaligned::<T, 4>(p + 4)),
        ord.v_to_key(unsafe load_unaligned::<T, 4>(p + 8)),
        ord.v_to_key(unsafe load_unaligned::<T, 4>(p + 12)),
    );
    let mut b_buf: [K; 16] = [max_k; 16];
    let bp = (&mut b_buf[0]) as *mut K;
    for i in 16..n {
        unsafe bp[i.wrapping_sub(16)] = ord.to_key(unsafe p[i]);
    }
    let (b0, b1, b2, b3) = simd_sort16_v4(
        unsafe load_unaligned::<K, 4>(bp),
        unsafe load_unaligned::<K, 4>(bp + 4),
        unsafe load_unaligned::<K, 4>(bp + 8),
        unsafe load_unaligned::<K, 4>(bp + 12),
    );
    let (r0, r1, r2, r3, r4, r5, r6, r7) = simd_merge8_v4(a0, a1, a2, a3, b0, b1, b2, b3);
    unsafe store_unaligned(p, ord.v_from_key(r0));
    unsafe store_unaligned(p + 4, ord.v_from_key(r1));
    unsafe store_unaligned(p + 8, ord.v_from_key(r2));
    unsafe store_unaligned(p + 12, ord.v_from_key(r3));
    let mut out: [T; 16] = [unsafe p[0]; 16];
    let op = (&mut out[0]) as *mut T;
    unsafe store_unaligned(op, ord.v_from_key(r4));
    unsafe store_unaligned(op + 4, ord.v_from_key(r5));
    unsafe store_unaligned(op + 8, ord.v_from_key(r6));
    unsafe store_unaligned(op + 12, ord.v_from_key(r7));
    for i in 16..n {
        unsafe p[i] = unsafe op[i.wrapping_sub(16)];
    }
}

// --- 8-lane (`i16`, `u16`) bitonic sorting networks (up to 64 elements in 8 registers) ---

@always_inline
const fn simd_clean_v8<K: SimdInt>(v: Simd<K, 8>) Simd<K, 8>
    panics if false
{
    let m4 = Mask::<8>::from_array([false, false, false, false, true, true, true, true]);
    let m2 = Mask::<8>::from_array([false, false, true, true, false, false, true, true]);
    let m1 = Mask::<8>::from_array([false, true, false, true, false, true, false, true]);
    let s4 = swizzle(v, [4, 5, 6, 7, 0, 1, 2, 3]);
    let v1 = m4.choose(v.max(s4), v.min(s4));
    let s2 = swizzle(v1, [2, 3, 0, 1, 6, 7, 4, 5]);
    let v2 = m2.choose(v1.max(s2), v1.min(s2));
    let s1 = swizzle(v2, [1, 0, 3, 2, 5, 4, 7, 6]);
    return m1.choose(v2.max(s1), v2.min(s1));
}

@always_inline
const fn simd_sort_v8<K: SimdInt>(v: Simd<K, 8>) Simd<K, 8>
    panics if false
{
    let m1 = Mask::<8>::from_array([false, true, false, true, false, true, false, true]);
    let m2 = Mask::<8>::from_array([false, false, true, true, false, false, true, true]);
    let m4 = Mask::<8>::from_array([false, false, false, false, true, true, true, true]);
    let s1 = swizzle(v, [1, 0, 3, 2, 5, 4, 7, 6]);
    let v1 = m1.choose(v.max(s1), v.min(s1));
    let s2 = swizzle(v1, [3, 2, 1, 0, 7, 6, 5, 4]);
    let v2 = m2.choose(v1.max(s2), v1.min(s2));
    let s3 = swizzle(v2, [1, 0, 3, 2, 5, 4, 7, 6]);
    let v3 = m1.choose(v2.max(s3), v2.min(s3));
    let s4 = swizzle(v3, [7, 6, 5, 4, 3, 2, 1, 0]);
    let v4 = m4.choose(v3.max(s4), v3.min(s4));
    let s5 = swizzle(v4, [2, 3, 0, 1, 6, 7, 4, 5]);
    let v5 = m2.choose(v4.max(s5), v4.min(s5));
    let s6 = swizzle(v5, [1, 0, 3, 2, 5, 4, 7, 6]);
    return m1.choose(v5.max(s6), v5.min(s6));
}

@always_inline
const fn simd_merge2_v8<K: SimdInt>(a: Simd<K, 8>, b: Simd<K, 8>) (Simd<K, 8>, Simd<K, 8>)
    panics if false
{
    let br = swizzle(b, [7, 6, 5, 4, 3, 2, 1, 0]);
    return (simd_clean_v8(a.min(br)), simd_clean_v8(a.max(br)));
}

@always_inline
const fn simd_merge4_v8<K: SimdInt>(a0: Simd<K, 8>, a1: Simd<K, 8>, b0: Simd<K, 8>, b1: Simd<K, 8>) (
    Simd<K, 8>,
    Simd<K, 8>,
    Simd<K, 8>,
    Simd<K, 8>
)
    panics if false
{
    let rb0 = swizzle(b1, [7, 6, 5, 4, 3, 2, 1, 0]);
    let rb1 = swizzle(b0, [7, 6, 5, 4, 3, 2, 1, 0]);
    let x0 = a0.min(rb0);
    let y0 = a0.max(rb0);
    let x1 = a1.min(rb1);
    let y1 = a1.max(rb1);
    return (simd_clean_v8(x0.min(x1)), simd_clean_v8(x0.max(x1)), simd_clean_v8(y0.min(y1)), simd_clean_v8(y0.max(y1)));
}

@always_inline
const fn simd_merge8_v8<K: SimdInt>(
    a0: Simd<K, 8>,
    a1: Simd<K, 8>,
    a2: Simd<K, 8>,
    a3: Simd<K, 8>,
    b0: Simd<K, 8>,
    b1: Simd<K, 8>,
    b2: Simd<K, 8>,
    b3: Simd<K, 8>,
) (Simd<K, 8>, Simd<K, 8>, Simd<K, 8>, Simd<K, 8>, Simd<K, 8>, Simd<K, 8>, Simd<K, 8>, Simd<K, 8>)
    panics if false
{
    let rb0 = swizzle(b3, [7, 6, 5, 4, 3, 2, 1, 0]);
    let rb1 = swizzle(b2, [7, 6, 5, 4, 3, 2, 1, 0]);
    let rb2 = swizzle(b1, [7, 6, 5, 4, 3, 2, 1, 0]);
    let rb3 = swizzle(b0, [7, 6, 5, 4, 3, 2, 1, 0]);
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
    return (
        simd_clean_v8(p0.min(p1)),
        simd_clean_v8(p0.max(p1)),
        simd_clean_v8(p2.min(p3)),
        simd_clean_v8(p2.max(p3)),
        simd_clean_v8(q0.min(q1)),
        simd_clean_v8(q0.max(q1)),
        simd_clean_v8(q2.min(q3)),
        simd_clean_v8(q2.max(q3))
    );
}

@trusted
const fn simd_sort_small_v8<T: SimdInt + Ord + Copy>(v: []mut T, lo: usize, hi: usize, max_val: T)
    requires lo <= hi && hi <= v.len() && hi - lo <= 64
    ensures v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures seq_perm(v.view(), old(v.view()))
    ensures seq_sorted_range::<T, OrdLess<T>>(v.view(), lo as int, hi as int)
    panics if false
{
    let n = hi.wrapping_sub(lo);
    if n < 2 {
        return;
    }
    let p = unsafe (v.ptr + lo);
    if n == 2 {
        let a = unsafe p[0];
        let b = unsafe p[1];
        if a > b {
            unsafe p[0] = b;
            unsafe p[1] = a;
        }
        return;
    }
    if n <= 8 {
        let mut buf: [T; 8] = [max_val; 8];
        let bp = (&mut buf[0]) as *mut T;
        for i in 0..n {
            unsafe bp[i] = unsafe p[i];
        }
        let s = simd_sort_v8(Simd::<T, 8>::from_array(buf)).to_array();
        let sp = (&s[0]) as *const T;
        for i in 0..n {
            unsafe p[i] = unsafe sp[i];
        }
        return;
    }
    if n <= 16 {
        let v0 = simd_sort_v8(unsafe load_unaligned::<T, 8>(p));
        let mut buf: [T; 8] = [max_val; 8];
        let bp = (&mut buf[0]) as *mut T;
        for i in 8..n {
            unsafe bp[i.wrapping_sub(8)] = unsafe p[i];
        }
        let v1 = simd_sort_v8(Simd::<T, 8>::from_array(buf));
        let (r0, r1) = simd_merge2_v8(v0, v1);
        unsafe store_unaligned(p, r0);
        let s1 = r1.to_array();
        let sp = (&s1[0]) as *const T;
        for i in 8..n {
            unsafe p[i] = unsafe sp[i.wrapping_sub(8)];
        }
        return;
    }
    if n <= 32 {
        let (a0, a1) = simd_merge2_v8(
            simd_sort_v8(unsafe load_unaligned::<T, 8>(p)),
            simd_sort_v8(unsafe load_unaligned::<T, 8>(p + 8)),
        );
        let mut buf: [T; 16] = [max_val; 16];
        let bp = (&mut buf[0]) as *mut T;
        for i in 16..n {
            unsafe bp[i.wrapping_sub(16)] = unsafe p[i];
        }
        let (b0, b1) = simd_merge2_v8(
            simd_sort_v8(unsafe load_unaligned::<T, 8>(bp)),
            simd_sort_v8(unsafe load_unaligned::<T, 8>(bp + 8)),
        );
        let (r0, r1, r2, r3) = simd_merge4_v8(a0, a1, b0, b1);
        unsafe store_unaligned(p, r0);
        unsafe store_unaligned(p + 8, r1);
        unsafe store_unaligned(bp, r2);
        unsafe store_unaligned(bp + 8, r3);
        for i in 16..n {
            unsafe p[i] = unsafe bp[i.wrapping_sub(16)];
        }
        return;
    }
    let (l0, l1) = simd_merge2_v8(
        simd_sort_v8(unsafe load_unaligned::<T, 8>(p)),
        simd_sort_v8(unsafe load_unaligned::<T, 8>(p + 8)),
    );
    let (l2, l3) = simd_merge2_v8(
        simd_sort_v8(unsafe load_unaligned::<T, 8>(p + 16)),
        simd_sort_v8(unsafe load_unaligned::<T, 8>(p + 24)),
    );
    let (a0, a1, a2, a3) = simd_merge4_v8(l0, l1, l2, l3);
    let mut b_buf: [T; 32] = [max_val; 32];
    let bp = (&mut b_buf[0]) as *mut T;
    for i in 32..n {
        unsafe bp[i.wrapping_sub(32)] = unsafe p[i];
    }
    let (m0, m1) = simd_merge2_v8(
        simd_sort_v8(unsafe load_unaligned::<T, 8>(bp)),
        simd_sort_v8(unsafe load_unaligned::<T, 8>(bp + 8)),
    );
    let (m2, m3) = simd_merge2_v8(
        simd_sort_v8(unsafe load_unaligned::<T, 8>(bp + 16)),
        simd_sort_v8(unsafe load_unaligned::<T, 8>(bp + 24)),
    );
    let (b0, b1, b2, b3) = simd_merge4_v8(m0, m1, m2, m3);
    let (r0, r1, r2, r3, r4, r5, r6, r7) = simd_merge8_v8(a0, a1, a2, a3, b0, b1, b2, b3);
    unsafe store_unaligned(p, r0);
    unsafe store_unaligned(p + 8, r1);
    unsafe store_unaligned(p + 16, r2);
    unsafe store_unaligned(p + 24, r3);
    unsafe store_unaligned(bp, r4);
    unsafe store_unaligned(bp + 8, r5);
    unsafe store_unaligned(bp + 16, r6);
    unsafe store_unaligned(bp + 24, r7);
    for i in 32..n {
        unsafe p[i] = unsafe bp[i.wrapping_sub(32)];
    }
}

// --- 16-lane (`i8`, `u8`) bitonic sorting networks (up to 64 elements in 4 registers) + counting sort ---

@always_inline
const fn simd_clean_v16<K: SimdInt>(v: Simd<K, 16>) Simd<K, 16>
    panics if false
{
    let m8 = Mask::<16>::from_array(
        [false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true],
    );
    let m4 = Mask::<16>::from_array(
        [false, false, false, false, true, true, true, true, false, false, false, false, true, true, true, true],
    );
    let m2 = Mask::<16>::from_array(
        [false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true],
    );
    let m1 = Mask::<16>::from_array(
        [false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true],
    );
    let s8 = swizzle(v, [8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7]);
    let v1 = m8.choose(v.max(s8), v.min(s8));
    let s4 = swizzle(v1, [4, 5, 6, 7, 0, 1, 2, 3, 12, 13, 14, 15, 8, 9, 10, 11]);
    let v2 = m4.choose(v1.max(s4), v1.min(s4));
    let s2 = swizzle(v2, [2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9, 14, 15, 12, 13]);
    let v3 = m2.choose(v2.max(s2), v2.min(s2));
    let s1 = swizzle(v3, [1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14]);
    return m1.choose(v3.max(s1), v3.min(s1));
}

@always_inline
const fn simd_sort_v16<K: SimdInt>(v: Simd<K, 16>) Simd<K, 16>
    panics if false
{
    let m1 = Mask::<16>::from_array(
        [false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true],
    );
    let m2 = Mask::<16>::from_array(
        [false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true],
    );
    let m4 = Mask::<16>::from_array(
        [false, false, false, false, true, true, true, true, false, false, false, false, true, true, true, true],
    );
    let m8 = Mask::<16>::from_array(
        [false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true],
    );
    let s1 = swizzle(v, [1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14]);
    let v1 = m1.choose(v.max(s1), v.min(s1));
    let s2 = swizzle(v1, [3, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8, 15, 14, 13, 12]);
    let v2 = m2.choose(v1.max(s2), v1.min(s2));
    let s3 = swizzle(v2, [1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14]);
    let v3 = m1.choose(v2.max(s3), v2.min(s3));
    let s4 = swizzle(v3, [7, 6, 5, 4, 3, 2, 1, 0, 15, 14, 13, 12, 11, 10, 9, 8]);
    let v4 = m4.choose(v3.max(s4), v3.min(s4));
    let s5 = swizzle(v4, [2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9, 14, 15, 12, 13]);
    let v5 = m2.choose(v4.max(s5), v4.min(s5));
    let s6 = swizzle(v5, [1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14]);
    let v6 = m1.choose(v5.max(s6), v5.min(s6));
    let s7 = swizzle(v6, [15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]);
    let v7 = m8.choose(v6.max(s7), v6.min(s7));
    let s8 = swizzle(v7, [4, 5, 6, 7, 0, 1, 2, 3, 12, 13, 14, 15, 8, 9, 10, 11]);
    let v8 = m4.choose(v7.max(s8), v7.min(s8));
    let s9 = swizzle(v8, [2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9, 14, 15, 12, 13]);
    let v9 = m2.choose(v8.max(s9), v8.min(s9));
    let s10 = swizzle(v9, [1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14]);
    return m1.choose(v9.max(s10), v9.min(s10));
}

@always_inline
const fn simd_merge2_v16<K: SimdInt>(a: Simd<K, 16>, b: Simd<K, 16>) (Simd<K, 16>, Simd<K, 16>)
    panics if false
{
    let br = swizzle(b, [15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]);
    return (simd_clean_v16(a.min(br)), simd_clean_v16(a.max(br)));
}

@always_inline
const fn simd_merge4_v16<K: SimdInt>(a0: Simd<K, 16>, a1: Simd<K, 16>, b0: Simd<K, 16>, b1: Simd<K, 16>) (
    Simd<K, 16>,
    Simd<K, 16>,
    Simd<K, 16>,
    Simd<K, 16>
)
    panics if false
{
    let rb0 = swizzle(b1, [15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]);
    let rb1 = swizzle(b0, [15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]);
    let x0 = a0.min(rb0);
    let y0 = a0.max(rb0);
    let x1 = a1.min(rb1);
    let y1 = a1.max(rb1);
    return (
        simd_clean_v16(x0.min(x1)),
        simd_clean_v16(x0.max(x1)),
        simd_clean_v16(y0.min(y1)),
        simd_clean_v16(y0.max(y1))
    );
}

@trusted
const fn simd_sort_small_v16<T: SimdInt + Ord + Copy>(v: []mut T, lo: usize, hi: usize, max_val: T)
    requires lo <= hi && hi <= v.len() && hi - lo <= 64
    ensures v.view().len() == old(v.view()).len()
    ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
    ensures seq_perm(v.view(), old(v.view()))
    ensures seq_sorted_range::<T, OrdLess<T>>(v.view(), lo as int, hi as int)
    panics if false
{
    let n = hi.wrapping_sub(lo);
    if n < 2 {
        return;
    }
    let p = unsafe (v.ptr + lo);
    if n == 2 {
        let a = unsafe p[0];
        let b = unsafe p[1];
        if a > b {
            unsafe p[0] = b;
            unsafe p[1] = a;
        }
        return;
    }
    if n <= 16 {
        let mut buf: [T; 16] = [max_val; 16];
        let bp = (&mut buf[0]) as *mut T;
        for i in 0..n {
            unsafe bp[i] = unsafe p[i];
        }
        let s = simd_sort_v16(Simd::<T, 16>::from_array(buf)).to_array();
        let sp = (&s[0]) as *const T;
        for i in 0..n {
            unsafe p[i] = unsafe sp[i];
        }
        return;
    }
    if n <= 32 {
        let v0 = simd_sort_v16(unsafe load_unaligned::<T, 16>(p));
        let mut buf: [T; 16] = [max_val; 16];
        let bp = (&mut buf[0]) as *mut T;
        for i in 16..n {
            unsafe bp[i.wrapping_sub(16)] = unsafe p[i];
        }
        let v1 = simd_sort_v16(Simd::<T, 16>::from_array(buf));
        let (r0, r1) = simd_merge2_v16(v0, v1);
        unsafe store_unaligned(p, r0);
        let s1 = r1.to_array();
        let sp = (&s1[0]) as *const T;
        for i in 16..n {
            unsafe p[i] = unsafe sp[i.wrapping_sub(16)];
        }
        return;
    }
    let (a0, a1) = simd_merge2_v16(
        simd_sort_v16(unsafe load_unaligned::<T, 16>(p)),
        simd_sort_v16(unsafe load_unaligned::<T, 16>(p + 16)),
    );
    let mut b_buf: [T; 32] = [max_val; 32];
    let bp = (&mut b_buf[0]) as *mut T;
    for i in 32..n {
        unsafe bp[i.wrapping_sub(32)] = unsafe p[i];
    }
    let (b0, b1) = simd_merge2_v16(
        simd_sort_v16(unsafe load_unaligned::<T, 16>(bp)),
        simd_sort_v16(unsafe load_unaligned::<T, 16>(bp + 16)),
    );
    let (r0, r1, r2, r3) = simd_merge4_v16(a0, a1, b0, b1);
    unsafe store_unaligned(p, r0);
    unsafe store_unaligned(p + 16, r1);
    unsafe store_unaligned(bp, r2);
    unsafe store_unaligned(bp + 16, r3);
    for i in 32..n {
        unsafe p[i] = unsafe bp[i.wrapping_sub(32)];
    }
}

@trusted
const fn simd_sort_count_u8(v: []mut u8)
    ensures v.view().len() == old(v.view()).len()
    ensures seq_perm(v.view(), old(v.view()))
    ensures seq_sorted(v.view())
    panics if false
{
    let n = v.len();
    if n <= 64 {
        simd_sort_small_v16(v, 0, n, u8::MAX);
        return;
    }
    if simd_is_sorted_vec::<u8, u8, 16, SimdIntOrder<u8>>(
        unsafe Slice::<u8> { ptr: v.ptr, len: n },
        0,
        n,
        SimdIntOrder::<u8> { max_val: u8::MAX },
    ) {
        return;
    }
    let mut counts: [usize; 256] = [0; 256];
    let p = v.ptr;
    for i in 0..n {
        let b = (unsafe p[i]) as usize;
        counts[b] = counts[b].wrapping_add(1);
    }
    let mut pos: usize = 0;
    for b in 0..256usize {
        let mut c = counts[b];
        if c == 0 {
            continue;
        }
        let val = b as u8;
        if c >= 16 {
            let sv = Simd::<u8, 16>::splat(val);
            while c >= 16 {
                unsafe store_unaligned(p + pos, sv);
                pos = pos.wrapping_add(16);
                c = c.wrapping_sub(16);
            }
        }
        while c > 0 {
            unsafe p[pos] = val;
            pos = pos.wrapping_add(1);
            c = c.wrapping_sub(1);
        }
    }
}

@trusted
const fn simd_sort_count_i8(v: []mut i8)
    ensures v.view().len() == old(v.view()).len()
    ensures seq_perm(v.view(), old(v.view()))
    ensures seq_sorted(v.view())
    panics if false
{
    let n = v.len();
    if n <= 64 {
        simd_sort_small_v16(v, 0, n, i8::MAX);
        return;
    }
    if simd_is_sorted_vec::<i8, i8, 16, SimdIntOrder<i8>>(
        unsafe Slice::<i8> { ptr: v.ptr, len: n },
        0,
        n,
        SimdIntOrder::<i8> { max_val: i8::MAX },
    ) {
        return;
    }
    let mut counts: [usize; 256] = [0; 256];
    let p = v.ptr;
    for i in 0..n {
        let b = ((unsafe p[i]) as u8 ^ 0x80u8) as usize;
        counts[b] = counts[b].wrapping_add(1);
    }
    let mut pos: usize = 0;
    for b in 0..256usize {
        let mut c = counts[b];
        if c == 0 {
            continue;
        }
        let val = (b as u8 ^ 0x80u8) as i8;
        if c >= 16 {
            let sv = Simd::<i8, 16>::splat(val);
            while c >= 16 {
                unsafe store_unaligned(p + pos, sv);
                pos = pos.wrapping_add(16);
                c = c.wrapping_sub(16);
            }
        }
        while c > 0 {
            unsafe p[pos] = val;
            pos = pos.wrapping_add(1);
            c = c.wrapping_sub(1);
        }
    }
}

// --- 4-vector batched branchless two-sided in-place SIMD partitions (`v2`, `v4`, `v4_16`) ---

// Branchless Lomuto in-place partition for 64-bit elements (`i64`, `u64`, `f64`): uses only 5 live
// registers (zero stack spills) and streams sequentially forward for hardware prefetching while
// comparing `f64` through `f64_total_key` with zero strict-aliasing violations.
@trusted
const fn simd_partition_v2<
    T: SimdElement + Ord + Copy,
    K: SimdInt + Ord + Copy,
    O: SimdOrder<T, K, 2>,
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
    if lo == hi {
        return lo;
    }
    let base = v.ptr;
    let piv_k = ord.to_key(piv);
    let first = unsafe base[lo];
    let mut lt = lo;
    let mut i = lo.wrapping_add(1);
    while i < hi {
        let x = unsafe base[i];
        let xk = ord.to_key(x);
        let is_left = if STRICT != 0 {
            xk < piv_k
        } else {
            xk <= piv_k
        } as usize;
        unsafe base[i.wrapping_sub(1)] = unsafe base[lt];
        unsafe base[lt] = x;
        lt = lt.wrapping_add(is_left);
        i = i.wrapping_add(1);
    }
    let fk = ord.to_key(first);
    let f_left = if STRICT != 0 {
        fk < piv_k
    } else {
        fk <= piv_k
    } as usize;
    unsafe base[hi.wrapping_sub(1)] = unsafe base[lt];
    unsafe base[lt] = first;
    return lt.wrapping_add(f_left);
}

@always_inline
const fn simd_part_one_v4<
    T: SimdElement + Ord + Copy,
    K: SimdInt + Ord + Copy,
    O: SimdOrder<T, K, 4>,
    const STRICT: usize
>(cur: Simd<T, 4>, pv_key: Simd<K, 4>, ord: O) (Simd<T, 4>, usize)
    panics if false
{
    let ck = ord.v_to_key(cur);
    let m = if STRICT != 0 {
        ck.less_than(pv_key)
    } else {
        ck.less_equal(pv_key)
    };
    let bits = m.to_bits() as usize;
    let lt = (unsafe SIMD_POP4[bits]) as usize;
    let perm = unsafe load_unaligned::<u8, 16>((&SIMD_PERM4_32[0]) as *const u8 + bits.wrapping_mul(16));
    let vp = swizzle_or_zero(cur.bitcast::<u8, 16>(), perm).bitcast::<T, 4>();
    return (vp, lt);
}

@trusted
const fn simd_partition_v4<
    T: SimdElement + Ord + Copy,
    K: SimdInt + Ord + Copy,
    O: SimdOrder<T, K, 4>,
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
    let base = v.ptr;
    let piv_k = ord.to_key(piv);
    if n < 32 {
        if n < 8 {
            let mut w = lo;
            for i in lo..hi {
                let x = unsafe base[i];
                let xk = ord.to_key(x);
                let go_l = if STRICT != 0 {
                    xk < piv_k
                } else {
                    xk <= piv_k
                };
                if go_l {
                    unsafe base[i] = unsafe base[w];
                    unsafe base[w] = x;
                    w = w.wrapping_add(1);
                }
            }
            return w;
        }
        let pv = Simd::<K, 4>::splat(piv_k);
        let l0 = unsafe load_unaligned::<T, 4>(base + lo);
        let r0 = unsafe load_unaligned::<T, 4>(base + hi.wrapping_sub(4));
        let mut wl = lo;
        let mut rl = lo.wrapping_add(4);
        let mut rr = hi.wrapping_sub(4);
        let mut wr = hi;
        while rl.wrapping_add(4) <= rr {
            let take_l = rl.wrapping_sub(wl) <= wr.wrapping_sub(rr);
            let src = if take_l {
                rl
            } else {
                rr.wrapping_sub(4)
            };
            let cur = unsafe load_unaligned::<T, 4>(base + src);
            rl = rl.wrapping_add(
                if take_l {
                    4
                } else {
                    0
                },
            );
            rr = rr.wrapping_sub(
                if take_l {
                    0
                } else {
                    4
                },
            );
            let (vp, lt) = simd_part_one_v4::<T, K, O, STRICT>(cur, pv, ord);
            unsafe store_unaligned(base + wl, vp);
            unsafe store_unaligned(base + wr.wrapping_sub(4), vp);
            wl = wl.wrapping_add(lt);
            wr = wr.wrapping_sub(4usize.wrapping_sub(lt));
        }
        while rl < rr {
            let take_l = rl.wrapping_sub(wl) <= wr.wrapping_sub(rr);
            let src = if take_l {
                rl
            } else {
                rr.wrapping_sub(1)
            };
            let x = unsafe base[src];
            rl = rl.wrapping_add(
                if take_l {
                    1
                } else {
                    0
                },
            );
            rr = rr.wrapping_sub(
                if take_l {
                    0
                } else {
                    1
                },
            );
            let xk = ord.to_key(x);
            let g = if STRICT != 0 {
                xk < piv_k
            } else {
                xk <= piv_k
            } as usize;
            unsafe base[wl] = x;
            unsafe base[wr.wrapping_sub(1)] = x;
            wl = wl.wrapping_add(g);
            wr = wr.wrapping_sub(1usize.wrapping_sub(g));
        }
        let (vp0, lt0) = simd_part_one_v4::<T, K, O, STRICT>(l0, pv, ord);
        unsafe store_unaligned(base + wl, vp0);
        unsafe store_unaligned(base + wr.wrapping_sub(4), vp0);
        wl = wl.wrapping_add(lt0);
        let (vp1, lt1) = simd_part_one_v4::<T, K, O, STRICT>(r0, pv, ord);
        unsafe store_unaligned(base + wl, vp1);
        return wl.wrapping_add(lt1);
    }

    let pv = Simd::<K, 4>::splat(piv_k);
    let l0 = unsafe load_unaligned::<T, 4>(base + lo);
    let l1 = unsafe load_unaligned::<T, 4>(base + lo.wrapping_add(4));
    let l2 = unsafe load_unaligned::<T, 4>(base + lo.wrapping_add(8));
    let l3 = unsafe load_unaligned::<T, 4>(base + lo.wrapping_add(12));
    let r0 = unsafe load_unaligned::<T, 4>(base + hi.wrapping_sub(16));
    let r1 = unsafe load_unaligned::<T, 4>(base + hi.wrapping_sub(12));
    let r2 = unsafe load_unaligned::<T, 4>(base + hi.wrapping_sub(8));
    let r3 = unsafe load_unaligned::<T, 4>(base + hi.wrapping_sub(4));
    let mut wl = lo;
    let mut rl = lo.wrapping_add(16);
    let mut rr = hi.wrapping_sub(16);
    let mut wr = hi;

    while rl.wrapping_add(16) <= rr {
        let take_l = rl.wrapping_sub(wl) <= wr.wrapping_sub(rr);
        let src = if take_l {
            rl
        } else {
            rr.wrapping_sub(16)
        };
        let c0 = unsafe load_unaligned::<T, 4>(base + src);
        let c1 = unsafe load_unaligned::<T, 4>(base + src.wrapping_add(4));
        let c2 = unsafe load_unaligned::<T, 4>(base + src.wrapping_add(8));
        let c3 = unsafe load_unaligned::<T, 4>(base + src.wrapping_add(12));
        rl = rl.wrapping_add(
            if take_l {
                16
            } else {
                0
            },
        );
        rr = rr.wrapping_sub(
            if take_l {
                0
            } else {
                16
            },
        );

        let (vp0, lt0) = simd_part_one_v4::<T, K, O, STRICT>(c0, pv, ord);
        let (vp1, lt1) = simd_part_one_v4::<T, K, O, STRICT>(c1, pv, ord);
        let (vp2, lt2) = simd_part_one_v4::<T, K, O, STRICT>(c2, pv, ord);
        let (vp3, lt3) = simd_part_one_v4::<T, K, O, STRICT>(c3, pv, ord);

        let lt01 = lt0.wrapping_add(lt1);
        let lt012 = lt01.wrapping_add(lt2);
        let lt0123 = lt012.wrapping_add(lt3);
        let wl1 = wl.wrapping_add(lt0);
        let wl2 = wl.wrapping_add(lt01);
        let wl3 = wl.wrapping_add(lt012);
        let wl4 = wl.wrapping_add(lt0123);
        let wr1 = wr.wrapping_sub(4usize.wrapping_sub(lt0));
        let wr2 = wr.wrapping_sub(8usize.wrapping_sub(lt01));
        let wr3 = wr.wrapping_sub(12usize.wrapping_sub(lt012));
        let wr4 = wr.wrapping_sub(16usize.wrapping_sub(lt0123));

        unsafe store_unaligned(base + wl, vp0);
        unsafe store_unaligned(base + wl1, vp1);
        unsafe store_unaligned(base + wl2, vp2);
        unsafe store_unaligned(base + wl3, vp3);
        unsafe store_unaligned(base + wr.wrapping_sub(4), vp0);
        unsafe store_unaligned(base + wr1.wrapping_sub(4), vp1);
        unsafe store_unaligned(base + wr2.wrapping_sub(4), vp2);
        unsafe store_unaligned(base + wr3.wrapping_sub(4), vp3);
        wl = wl4;
        wr = wr4;
    }
    while rl.wrapping_add(4) <= rr {
        let take_l = rl.wrapping_sub(wl) <= wr.wrapping_sub(rr);
        let src = if take_l {
            rl
        } else {
            rr.wrapping_sub(4)
        };
        let cur = unsafe load_unaligned::<T, 4>(base + src);
        rl = rl.wrapping_add(
            if take_l {
                4
            } else {
                0
            },
        );
        rr = rr.wrapping_sub(
            if take_l {
                0
            } else {
                4
            },
        );
        let (vp, lt) = simd_part_one_v4::<T, K, O, STRICT>(cur, pv, ord);
        unsafe store_unaligned(base + wl, vp);
        unsafe store_unaligned(base + wr.wrapping_sub(4), vp);
        wl = wl.wrapping_add(lt);
        wr = wr.wrapping_sub(4usize.wrapping_sub(lt));
    }
    while rl < rr {
        let take_l = rl.wrapping_sub(wl) <= wr.wrapping_sub(rr);
        let src = if take_l {
            rl
        } else {
            rr.wrapping_sub(1)
        };
        let x = unsafe base[src];
        rl = rl.wrapping_add(
            if take_l {
                1
            } else {
                0
            },
        );
        rr = rr.wrapping_sub(
            if take_l {
                0
            } else {
                1
            },
        );
        let xk = ord.to_key(x);
        let g = if STRICT != 0 {
            xk < piv_k
        } else {
            xk <= piv_k
        } as usize;
        unsafe base[wl] = x;
        unsafe base[wr.wrapping_sub(1)] = x;
        wl = wl.wrapping_add(g);
        wr = wr.wrapping_sub(1usize.wrapping_sub(g));
    }
    let bufs: [Simd<T, 4>; 7] = [l0, l1, l2, l3, r0, r1, r2];
    let bp = (&bufs[0]) as *const Simd<T, 4>;
    for i in 0..7usize {
        let (vp, lt) = simd_part_one_v4::<T, K, O, STRICT>(unsafe bp[i], pv, ord);
        unsafe store_unaligned(base + wl, vp);
        unsafe store_unaligned(base + wr.wrapping_sub(4), vp);
        wl = wl.wrapping_add(lt);
        wr = wr.wrapping_sub(4usize.wrapping_sub(lt));
    }
    let (vpf, ltf) = simd_part_one_v4::<T, K, O, STRICT>(r3, pv, ord);
    unsafe store_unaligned(base + wl, vpf);
    return wl.wrapping_add(ltf);
}

@always_inline
const fn simd_part_one_v4_16<T: SimdInt, const STRICT: usize>(cur: Simd<T, 4>, pv: Simd<T, 4>) (Simd<T, 4>, usize)
    panics if false
{
    let m = if STRICT != 0 {
        cur.less_than(pv)
    } else {
        cur.less_equal(pv)
    };
    let bits = m.to_bits() as usize;
    let lt = (unsafe SIMD_POP4[bits]) as usize;
    let perm = unsafe load_unaligned::<u8, 8>((&SIMD_PERM4_16[0]) as *const u8 + bits.wrapping_mul(8));
    let vp = swizzle_or_zero(cur.bitcast::<u8, 8>(), perm).bitcast::<T, 4>();
    return (vp, lt);
}

@trusted
const fn simd_partition_v4_16<T: SimdInt + Ord + Copy, const STRICT: usize>(v: []mut T, lo: usize, hi: usize, piv: T) usize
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
    let base = v.ptr;
    if n < 32 {
        if n < 8 {
            let mut w = lo;
            for i in lo..hi {
                let x = unsafe base[i];
                let go_l = if STRICT != 0 {
                    x < piv
                } else {
                    x <= piv
                };
                if go_l {
                    unsafe base[i] = unsafe base[w];
                    unsafe base[w] = x;
                    w = w.wrapping_add(1);
                }
            }
            return w;
        }
        let pv = Simd::<T, 4>::splat(piv);
        let l0 = unsafe load_unaligned::<T, 4>(base + lo);
        let r0 = unsafe load_unaligned::<T, 4>(base + hi.wrapping_sub(4));
        let mut wl = lo;
        let mut rl = lo.wrapping_add(4);
        let mut rr = hi.wrapping_sub(4);
        let mut wr = hi;
        while rl.wrapping_add(4) <= rr {
            let take_l = rl.wrapping_sub(wl) <= wr.wrapping_sub(rr);
            let src = if take_l {
                rl
            } else {
                rr.wrapping_sub(4)
            };
            let cur = unsafe load_unaligned::<T, 4>(base + src);
            rl = rl.wrapping_add(
                if take_l {
                    4
                } else {
                    0
                },
            );
            rr = rr.wrapping_sub(
                if take_l {
                    0
                } else {
                    4
                },
            );
            let (vp, lt) = simd_part_one_v4_16::<T, STRICT>(cur, pv);
            unsafe store_unaligned(base + wl, vp);
            unsafe store_unaligned(base + wr.wrapping_sub(4), vp);
            wl = wl.wrapping_add(lt);
            wr = wr.wrapping_sub(4usize.wrapping_sub(lt));
        }
        while rl < rr {
            let take_l = rl.wrapping_sub(wl) <= wr.wrapping_sub(rr);
            let src = if take_l {
                rl
            } else {
                rr.wrapping_sub(1)
            };
            let x = unsafe base[src];
            rl = rl.wrapping_add(
                if take_l {
                    1
                } else {
                    0
                },
            );
            rr = rr.wrapping_sub(
                if take_l {
                    0
                } else {
                    1
                },
            );
            let g = if STRICT != 0 {
                x < piv
            } else {
                x <= piv
            } as usize;
            unsafe base[wl] = x;
            unsafe base[wr.wrapping_sub(1)] = x;
            wl = wl.wrapping_add(g);
            wr = wr.wrapping_sub(1usize.wrapping_sub(g));
        }
        let (vp0, lt0) = simd_part_one_v4_16::<T, STRICT>(l0, pv);
        unsafe store_unaligned(base + wl, vp0);
        unsafe store_unaligned(base + wr.wrapping_sub(4), vp0);
        wl = wl.wrapping_add(lt0);
        let (vp1, lt1) = simd_part_one_v4_16::<T, STRICT>(r0, pv);
        unsafe store_unaligned(base + wl, vp1);
        return wl.wrapping_add(lt1);
    }

    let pv = Simd::<T, 4>::splat(piv);
    let l0 = unsafe load_unaligned::<T, 4>(base + lo);
    let l1 = unsafe load_unaligned::<T, 4>(base + lo.wrapping_add(4));
    let l2 = unsafe load_unaligned::<T, 4>(base + lo.wrapping_add(8));
    let l3 = unsafe load_unaligned::<T, 4>(base + lo.wrapping_add(12));
    let r0 = unsafe load_unaligned::<T, 4>(base + hi.wrapping_sub(16));
    let r1 = unsafe load_unaligned::<T, 4>(base + hi.wrapping_sub(12));
    let r2 = unsafe load_unaligned::<T, 4>(base + hi.wrapping_sub(8));
    let r3 = unsafe load_unaligned::<T, 4>(base + hi.wrapping_sub(4));
    let mut wl = lo;
    let mut rl = lo.wrapping_add(16);
    let mut rr = hi.wrapping_sub(16);
    let mut wr = hi;

    while rl.wrapping_add(16) <= rr {
        let take_l = rl.wrapping_sub(wl) <= wr.wrapping_sub(rr);
        let src = if take_l {
            rl
        } else {
            rr.wrapping_sub(16)
        };
        let c0 = unsafe load_unaligned::<T, 4>(base + src);
        let c1 = unsafe load_unaligned::<T, 4>(base + src.wrapping_add(4));
        let c2 = unsafe load_unaligned::<T, 4>(base + src.wrapping_add(8));
        let c3 = unsafe load_unaligned::<T, 4>(base + src.wrapping_add(12));
        rl = rl.wrapping_add(
            if take_l {
                16
            } else {
                0
            },
        );
        rr = rr.wrapping_sub(
            if take_l {
                0
            } else {
                16
            },
        );

        let (vp0, lt0) = simd_part_one_v4_16::<T, STRICT>(c0, pv);
        let (vp1, lt1) = simd_part_one_v4_16::<T, STRICT>(c1, pv);
        let (vp2, lt2) = simd_part_one_v4_16::<T, STRICT>(c2, pv);
        let (vp3, lt3) = simd_part_one_v4_16::<T, STRICT>(c3, pv);

        let lt01 = lt0.wrapping_add(lt1);
        let lt012 = lt01.wrapping_add(lt2);
        let lt0123 = lt012.wrapping_add(lt3);
        let wl1 = wl.wrapping_add(lt0);
        let wl2 = wl.wrapping_add(lt01);
        let wl3 = wl.wrapping_add(lt012);
        let wl4 = wl.wrapping_add(lt0123);
        let wr1 = wr.wrapping_sub(4usize.wrapping_sub(lt0));
        let wr2 = wr.wrapping_sub(8usize.wrapping_sub(lt01));
        let wr3 = wr.wrapping_sub(12usize.wrapping_sub(lt012));
        let wr4 = wr.wrapping_sub(16usize.wrapping_sub(lt0123));

        unsafe store_unaligned(base + wl, vp0);
        unsafe store_unaligned(base + wl1, vp1);
        unsafe store_unaligned(base + wl2, vp2);
        unsafe store_unaligned(base + wl3, vp3);
        unsafe store_unaligned(base + wr.wrapping_sub(4), vp0);
        unsafe store_unaligned(base + wr1.wrapping_sub(4), vp1);
        unsafe store_unaligned(base + wr2.wrapping_sub(4), vp2);
        unsafe store_unaligned(base + wr3.wrapping_sub(4), vp3);
        wl = wl4;
        wr = wr4;
    }
    while rl.wrapping_add(4) <= rr {
        let take_l = rl.wrapping_sub(wl) <= wr.wrapping_sub(rr);
        let src = if take_l {
            rl
        } else {
            rr.wrapping_sub(4)
        };
        let cur = unsafe load_unaligned::<T, 4>(base + src);
        rl = rl.wrapping_add(
            if take_l {
                4
            } else {
                0
            },
        );
        rr = rr.wrapping_sub(
            if take_l {
                0
            } else {
                4
            },
        );
        let (vp, lt) = simd_part_one_v4_16::<T, STRICT>(cur, pv);
        unsafe store_unaligned(base + wl, vp);
        unsafe store_unaligned(base + wr.wrapping_sub(4), vp);
        wl = wl.wrapping_add(lt);
        wr = wr.wrapping_sub(4usize.wrapping_sub(lt));
    }
    while rl < rr {
        let take_l = rl.wrapping_sub(wl) <= wr.wrapping_sub(rr);
        let src = if take_l {
            rl
        } else {
            rr.wrapping_sub(1)
        };
        let x = unsafe base[src];
        rl = rl.wrapping_add(
            if take_l {
                1
            } else {
                0
            },
        );
        rr = rr.wrapping_sub(
            if take_l {
                0
            } else {
                1
            },
        );
        let g = if STRICT != 0 {
            x < piv
        } else {
            x <= piv
        } as usize;
        unsafe base[wl] = x;
        unsafe base[wr.wrapping_sub(1)] = x;
        wl = wl.wrapping_add(g);
        wr = wr.wrapping_sub(1usize.wrapping_sub(g));
    }
    let bufs: [Simd<T, 4>; 7] = [l0, l1, l2, l3, r0, r1, r2];
    let bp = (&bufs[0]) as *const Simd<T, 4>;
    for i in 0..7usize {
        let (vp, lt) = simd_part_one_v4_16::<T, STRICT>(unsafe bp[i], pv);
        unsafe store_unaligned(base + wl, vp);
        unsafe store_unaligned(base + wr.wrapping_sub(4), vp);
        wl = wl.wrapping_add(lt);
        wr = wr.wrapping_sub(4usize.wrapping_sub(lt));
    }
    let (vpf, ltf) = simd_part_one_v4_16::<T, STRICT>(r3, pv);
    unsafe store_unaligned(base + wl, vpf);
    return wl.wrapping_add(ltf);
}

// Proved pivot-placing partition wrappers matching `sort_partition_by` and `sort_partition_equal`.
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
    fn partition_by(self: Self, v: []mut T, lo: usize, hi: usize, pi: usize) usize
        requires lo <= pi && pi < hi && hi <= v.len()
        ensures |r| lo <= r && r < hi && v.view().len() == old(v.view()).len()
        ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
        ensures seq_perm(v.view(), old(v.view()))
        ensures |r| range_lt_elem::<T, OrdLess<T>>(v.view(), lo as int, r as int, r as int)
        ensures |r| elem_le_range::<T, OrdLess<T>>(v.view(), r as int, r as int + 1, hi as int);
    fn partition_equal(self: Self, v: []mut T, lo: usize, hi: usize, pi: usize) usize
        requires lo <= pi && pi < hi && hi <= v.len()
        ensures |r| 1 <= r && r <= hi - lo && v.view().len() == old(v.view()).len()
        ensures seq_eq_outside(v.view(), old(v.view()), lo as int, hi as int)
        ensures seq_perm(v.view(), old(v.view()))
        ensures v.view()[lo as int] == old(v.view())[pi as int]
        ensures |r| forall q in lo as int..lo as int + r as int { !T::less(&v.view()[lo as int], &v.view()[q]) }
        ensures |r| forall q in lo as int + r as int..hi as int { T::less(&v.view()[lo as int], &v.view()[q]) };
}

@derive(Copy)
struct SimdKernelV2<T, K, O: Copy> {
    ord: O,
}

extend<T: SimdElement + Ord + Copy, K: SimdInt + Ord + Copy, O: SimdOrder<T, K, 2>> SimdKernelV2<T, K, O> as SimdSortKernel<
    T
> {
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

    pub const fn partition_by(self: Self, v: []mut T, lo: usize, hi: usize, pi: usize) usize {
        ghost let s0 = v.view();
        slice_swap(v, lo, pi);
        ghost let s1 = v.view();
        swap_eq_outside_cf(s0, s1, lo as int, hi as int, lo as int, pi as int);
        let piv = unsafe v.ptr[lo];
        let mid = simd_partition_v2::<T, K, O, 1>(v, lo + 1, hi, piv, self.ord);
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

    pub const fn partition_equal(self: Self, v: []mut T, lo: usize, hi: usize, pi: usize) usize {
        ghost let s0 = v.view();
        slice_swap(v, lo, pi);
        ghost let s1 = v.view();
        swap_eq_outside_cf(s0, s1, lo as int, hi as int, lo as int, pi as int);
        let piv = unsafe v.ptr[lo];
        let mid = simd_partition_v2::<T, K, O, 0>(v, lo + 1, hi, piv, self.ord);
        ghost let s2 = v.view();
        seq_perm_trans(s2, s1, s0);
        seq_eq_outside_at(s2, s1, lo as int + 1, hi as int, lo as int);
        seq_eq_outside_widen(s2, s1, lo as int + 1, hi as int, lo as int, hi as int);
        seq_eq_outside_trans(s2, s1, s0, lo as int, hi as int);
        T::less_irrefl(&piv);
        return mid - lo;
    }
}

@derive(Copy)
struct SimdKernelV4<T, K, O: Copy> {
    ord: O,
}

extend<T: SimdElement + Ord + Copy, K: SimdInt + Ord + Copy, O: SimdOrder<T, K, 4>> SimdKernelV4<T, K, O> as SimdSortKernel<
    T
> {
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

    pub const fn partition_by(self: Self, v: []mut T, lo: usize, hi: usize, pi: usize) usize {
        ghost let s0 = v.view();
        slice_swap(v, lo, pi);
        ghost let s1 = v.view();
        swap_eq_outside_cf(s0, s1, lo as int, hi as int, lo as int, pi as int);
        let piv = unsafe v.ptr[lo];
        let mid = simd_partition_v4::<T, K, O, 1>(v, lo + 1, hi, piv, self.ord);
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

    pub const fn partition_equal(self: Self, v: []mut T, lo: usize, hi: usize, pi: usize) usize {
        ghost let s0 = v.view();
        slice_swap(v, lo, pi);
        ghost let s1 = v.view();
        swap_eq_outside_cf(s0, s1, lo as int, hi as int, lo as int, pi as int);
        let piv = unsafe v.ptr[lo];
        let mid = simd_partition_v4::<T, K, O, 0>(v, lo + 1, hi, piv, self.ord);
        ghost let s2 = v.view();
        seq_perm_trans(s2, s1, s0);
        seq_eq_outside_at(s2, s1, lo as int + 1, hi as int, lo as int);
        seq_eq_outside_widen(s2, s1, lo as int + 1, hi as int, lo as int, hi as int);
        seq_eq_outside_trans(s2, s1, s0, lo as int, hi as int);
        T::less_irrefl(&piv);
        return mid - lo;
    }
}

@derive(Copy)
struct SimdKernelV16Bit<T: Copy> {
    max_val: T,
}

extend<T: SimdInt + Ord + Copy> SimdKernelV16Bit<T> as SimdSortKernel<T> {
    spec fn small_max_spec() usize {
        return 64;
    }

    @always_inline
    pub const fn small_max(self: Self) usize {
        return 64;
    }

    @always_inline
    pub const fn sort_small(self: Self, v: []mut T, lo: usize, hi: usize) {
        simd_sort_small_v8::<T>(v, lo, hi, self.max_val);
    }

    @always_inline
    pub const fn is_sorted_range(self: Self, v: []mut T, lo: usize, hi: usize) bool {
        return simd_is_sorted_mut_vec::<T, T, 8, SimdIntOrder<T>>(
            v,
            lo,
            hi,
            SimdIntOrder::<T> { max_val: self.max_val },
        );
    }

    pub const fn partition_by(self: Self, v: []mut T, lo: usize, hi: usize, pi: usize) usize {
        ghost let s0 = v.view();
        slice_swap(v, lo, pi);
        ghost let s1 = v.view();
        swap_eq_outside_cf(s0, s1, lo as int, hi as int, lo as int, pi as int);
        let piv = unsafe v.ptr[lo];
        let mid = simd_partition_v4_16::<T, 1>(v, lo + 1, hi, piv);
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

    pub const fn partition_equal(self: Self, v: []mut T, lo: usize, hi: usize, pi: usize) usize {
        ghost let s0 = v.view();
        slice_swap(v, lo, pi);
        ghost let s1 = v.view();
        swap_eq_outside_cf(s0, s1, lo as int, hi as int, lo as int, pi as int);
        let piv = unsafe v.ptr[lo];
        let mid = simd_partition_v4_16::<T, 0>(v, lo + 1, hi, piv);
        ghost let s2 = v.view();
        seq_perm_trans(s2, s1, s0);
        seq_eq_outside_at(s2, s1, lo as int + 1, hi as int, lo as int);
        seq_eq_outside_widen(s2, s1, lo as int + 1, hi as int, lo as int, hi as int);
        seq_eq_outside_trans(s2, s1, s0, lo as int, hi as int);
        T::less_irrefl(&piv);
        return mid - lo;
    }
}

// Proved SIMD PDQSort: bitonic sorting networks at leaves, batched branchless two-sided SIMD
// partitions, vectorized presorted detection, equal-elements skipping, pattern-defeating shuffles,
// and heapsort fallback for guaranteed O(n log n) worst case.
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
            let k = kern.partition_equal(v, lo, hi, pi);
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
        let mid = kern.partition_by(v, lo, hi, pi);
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

// Proved SIMD introselect: batched branchless SIMD partitions, bitonic sorting networks at leaves,
// and median-of-medians fallback for guaranteed linear worst case.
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
            let eq = kern.partition_equal(v, lo, hi, pi);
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
        let mid = kern.partition_by(v, lo, hi, pi);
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

// Type-identity dispatch bridges: `type_info::<T>().name.len() <= 3` excludes `isize`/`usize` so every
// pointer cast is between identical types (no strict-aliasing violation on any target).

@trusted
@always_inline
const fn simd_is_sorted_bridge<
    T: Ord,
    E: SimdElement + Ord + Copy,
    K: SimdInt + Ord + Copy,
    const N: usize,
    O: SimdOrder<E, K, N>
>(v: []T, ord: O) bool
    requires sizeof(T) == sizeof(E) && type_info::<T>().name.len() <= 3
    ensures |r| r == seq_sorted(v.view())
    panics if false
{
    let ve = unsafe Slice::<E> { ptr: v.ptr as *const E, len: v.len };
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
                simd_is_sorted_bridge::<T, i32, i32, 4, SimdIntOrder<i32>>(v, SimdIntOrder::<i32> { max_val: i32::MAX })
            );
        }
        if sz == 8 {
            return (
                true,
                simd_is_sorted_bridge::<T, i64, i64, 2, SimdIntOrder<i64>>(v, SimdIntOrder::<i64> { max_val: i64::MAX })
            );
        }
        if sz == 2 {
            return (
                true,
                simd_is_sorted_bridge::<T, i16, i16, 8, SimdIntOrder<i16>>(v, SimdIntOrder::<i16> { max_val: i16::MAX })
            );
        }
        if sz == 1 {
            return (
                true,
                simd_is_sorted_bridge::<T, i8, i8, 16, SimdIntOrder<i8>>(v, SimdIntOrder::<i8> { max_val: i8::MAX })
            );
        }
    } else if k == TypeTag::Uint {
        if sz == 4 {
            return (
                true,
                simd_is_sorted_bridge::<T, u32, u32, 4, SimdIntOrder<u32>>(v, SimdIntOrder::<u32> { max_val: u32::MAX })
            );
        }
        if sz == 8 {
            return (
                true,
                simd_is_sorted_bridge::<T, u64, u64, 2, SimdIntOrder<u64>>(v, SimdIntOrder::<u64> { max_val: u64::MAX })
            );
        }
        if sz == 2 {
            return (
                true,
                simd_is_sorted_bridge::<T, u16, u16, 8, SimdIntOrder<u16>>(v, SimdIntOrder::<u16> { max_val: u16::MAX })
            );
        }
        if sz == 1 {
            return (
                true,
                simd_is_sorted_bridge::<T, u8, u8, 16, SimdIntOrder<u8>>(v, SimdIntOrder::<u8> { max_val: u8::MAX })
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

@trusted
@always_inline
const fn simd_is_sorted_mut_dispatch<T: Ord>(v: []mut T) (bool, bool)
    ensures |r| v.view() == old(v.view()) && (r.0 ==> r.1 == seq_sorted(v.view()))
    panics if false
{
    return simd_is_sorted_dispatch(unsafe Slice::<T> { ptr: v.ptr, len: v.len });
}

@trusted
@always_inline
fn simd_sort_bridge<T: Ord, E: Ord + Copy, S: SimdSortKernel<E>>(v: []mut T, kern: S)
    requires sizeof(T) == sizeof(E) && type_info::<T>().name.len() <= 3
    ensures v.view().len() == old(v.view()).len()
    ensures seq_perm(v.view(), old(v.view()))
    ensures seq_sorted(v.view())
    panics if true
{
    let ve = unsafe SliceMut::<E> { ptr: v.ptr as *mut E, len: v.len };
    simd_sort_with::<E, S>(ve, kern);
}

@trusted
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

@trusted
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
            simd_sort_bridge::<T, i32, SimdKernelV4<i32, i32, SimdIntOrder<i32>>>(
                v,
                SimdKernelV4::<i32, i32, SimdIntOrder<i32>> { ord: SimdIntOrder::<i32> { max_val: i32::MAX } },
            );
            return true;
        }
        if sz == 8 {
            simd_sort_bridge::<T, i64, SimdKernelV2<i64, i64, SimdIntOrder<i64>>>(
                v,
                SimdKernelV2::<i64, i64, SimdIntOrder<i64>> { ord: SimdIntOrder::<i64> { max_val: i64::MAX } },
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
            simd_sort_bridge::<T, u32, SimdKernelV4<u32, u32, SimdIntOrder<u32>>>(
                v,
                SimdKernelV4::<u32, u32, SimdIntOrder<u32>> { ord: SimdIntOrder::<u32> { max_val: u32::MAX } },
            );
            return true;
        }
        if sz == 8 {
            simd_sort_bridge::<T, u64, SimdKernelV2<u64, u64, SimdIntOrder<u64>>>(
                v,
                SimdKernelV2::<u64, u64, SimdIntOrder<u64>> { ord: SimdIntOrder::<u64> { max_val: u64::MAX } },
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

@trusted
@always_inline
fn simd_select_bridge<T: Ord, E: Ord + Copy, S: SimdSortKernel<E>>(v: []mut T, k: usize, kern: S)
    requires k < v.len() && sizeof(T) == sizeof(E) && type_info::<T>().name.len() <= 3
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
            simd_select_bridge::<T, i32, SimdKernelV4<i32, i32, SimdIntOrder<i32>>>(
                v,
                k,
                SimdKernelV4::<i32, i32, SimdIntOrder<i32>> { ord: SimdIntOrder::<i32> { max_val: i32::MAX } },
            );
            return true;
        }
        if sz == 8 {
            simd_select_bridge::<T, i64, SimdKernelV2<i64, i64, SimdIntOrder<i64>>>(
                v,
                k,
                SimdKernelV2::<i64, i64, SimdIntOrder<i64>> { ord: SimdIntOrder::<i64> { max_val: i64::MAX } },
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
            simd_select_bridge::<T, u32, SimdKernelV4<u32, u32, SimdIntOrder<u32>>>(
                v,
                k,
                SimdKernelV4::<u32, u32, SimdIntOrder<u32>> { ord: SimdIntOrder::<u32> { max_val: u32::MAX } },
            );
            return true;
        }
        if sz == 8 {
            simd_select_bridge::<T, u64, SimdKernelV2<u64, u64, SimdIntOrder<u64>>>(
                v,
                k,
                SimdKernelV2::<u64, u64, SimdIntOrder<u64>> { ord: SimdIntOrder::<u64> { max_val: u64::MAX } },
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
    /// Sort in ascending order, unstable: pattern-defeating quicksort, O(n log n) worst case, no
    /// allocation.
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

    /// Sort in ascending order, stable, with scratch for `len` elements from the C heap.
    pub fn sort_stable(self: SliceMut<T>)
        ensures self.view().len() == old(self.view()).len()
        ensures seq_perm(self.view(), old(self.view()))
        ensures seq_sorted(self.view())
        ensures seq_stable(self.view(), old(self.view()))
        panics if true
    {
        self.sort_stable_in(Global {});
    }

    /// Stable ascending sort in place, as `sort_stable_in_place_by`: no allocation.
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

    /// Stable ascending sort with scratch from `alloc`.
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

    /// `select_nth_unstable_by` in ascending order.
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

    /// Reorder into a max-heap. O(n).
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

    /// `push_heap_by` in the natural order.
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

    /// `pop_heap_by` in the natural order.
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

    /// `sort_heap_by` in the natural order.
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
    /// `partition_dedup_by` with `==`.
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
            if unsafe self.ptr[w - 1] != unsafe self.ptr[r] {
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
    /// Overwrite every element with a clone of `value` (the last takes `value` itself), freeing each
    /// replaced element.
    pub fn fill(self: SliceMut<T>, value: T) {
        if self.len == 0 {
            return;
        }
        // A store through the raw pointer frees nothing, so each replaced element is freed first.
        for i in 0..self.len - 1 {
            unsafe self.ptr[i].free();
            unsafe self.ptr[i] = value.clone();
        }
        unsafe self.ptr[self.len - 1].free();
        unsafe self.ptr[self.len - 1] = value;
    }

    /// Overwrite every element with a clone of the same element of `src`; panics on a length mismatch.
    pub fn clone_from_slice(self: SliceMut<T>, src: []T) {
        if self.len != src.len {
            panic("SliceMut::clone_from_slice: length mismatch");
        }
        for i in 0..self.len {
            unsafe self.ptr[i].free();
            unsafe self.ptr[i] = (unsafe src.ptr[i]).clone();
        }
    }
}

extend<T: Copy> SliceMut<T> {
    /// Copy every element of `src` in one block copy; panics on a length mismatch.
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
