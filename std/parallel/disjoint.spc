// Disjoint-index and disjoint-range witnesses plus parallel scatter, range, and tile combinators.
// [`Distinct`] proves pairwise element distinctness and [`DisjointRanges`] proves non-overlapping
// half-open `[lo, hi)` spans so `parallel for` and helpers can perform data-race-free concurrent
// writes into a shared mutable buffer.
import std::parallel::data as data;

/// Vector whose elements are guaranteed pairwise distinct.
pub struct Distinct<T> {
    items: Vector<T>,
}

extend<T: Ord + Eq + Copy> Distinct<T> {
    /// Validate pairwise distinctness while preserving original order, returning `None` on duplicates.
    ///
    /// Complexity: O(n log n) time, O(n) space.
    pub fn check(items: Vector<T>) Option<Distinct<T>> {
        if items.len() <= 1 {
            return Some(Distinct::<T> { items: items });
        }
        let mut sorted = Vector::<T>::new();
        sorted.reserve(items.len());
        for i in 0..items.len() {
            sorted.push(items[i]);
        }
        sorted.sort();
        for i in 1..sorted.len() {
            if sorted[i] == sorted[i - 1] {
                return None;
            }
        }
        return Some(Distinct::<T> { items: items });
    }
}

extend<T> Distinct<T> {
    /// Construct a [`Distinct`] witness without checking for duplicates.
    ///
    /// Safety: all elements of `items` must be pairwise distinct.
    pub unsafe const fn from_unchecked(items: Vector<T>) Distinct<T> {
        return Distinct::<T> { items: items };
    }

    /// Return `true` if no elements are stored.
    pub const fn is_empty(self: &Self) bool {
        return self.items.len() == 0;
    }

    /// Return a reference to the `i`-th element, or `None` if out of bounds.
    pub const fn get(self: &Self, i: usize) Option<&T> {
        if i >= self.items.len() {
            return None;
        }
        return Some(&self.items[i]);
    }

    /// Return all elements as a read-only slice.
    pub const fn as_slice(self: &Self) []T {
        return self.items.as_slice();
    }
}

extend<T> Distinct<T> as Len {
    pub const fn len(self: &Self) usize {
        return self.items.len();
    }
}

extend<T> Distinct<T> as Index<T, []T> {
    pub fn index(self: &Self, i: usize) &T {
        return &self.items[i];
    }

    pub fn index_range(self: &Self, r: Range<usize>) []T {
        return self.items.index_range(r);
    }
}

/// Vector of half-open `[lo, hi)` ranges guaranteed valid (`lo <= hi`) and pairwise disjoint.
pub struct DisjointRanges<T> {
    ranges: Vector<(T, T)>,
}

extend<T: Ord + Copy> DisjointRanges<T> {
    /// Validate that every `(lo, hi)` satisfies `lo <= hi` and all non-empty ranges are disjoint,
    /// preserving original order; returns `None` if any range is invalid or overlaps.
    ///
    /// Complexity: O(n log n) time, O(n) space.
    pub fn check(ranges: Vector<(T, T)>) Option<DisjointRanges<T>> {
        let mut non_empty = Vector::<(T, T)>::new();
        non_empty.reserve(ranges.len());
        for i in 0..ranges.len() {
            let r = ranges[i];
            let ord = r.0.cmp(&r.1);
            if ord > 0 {
                return None;
            }
            if ord < 0 {
                non_empty.push(r);
            }
        }
        if non_empty.len() > 1 {
            non_empty.sort_by(|a: &(T, T), b: &(T, T)| a.0.cmp(&b.0));
            for i in 1..non_empty.len() {
                if non_empty[i - 1].1.cmp(&non_empty[i].0) > 0 {
                    return None;
                }
            }
        }
        return Some(DisjointRanges::<T> { ranges: ranges });
    }
}

extend<T> DisjointRanges<T> {
    /// Construct [`DisjointRanges`] without checking validity or non-overlap.
    ///
    /// Safety: every `(lo, hi)` must satisfy `lo <= hi` and all non-empty ranges must be pairwise disjoint.
    pub unsafe const fn from_unchecked(ranges: Vector<(T, T)>) DisjointRanges<T> {
        return DisjointRanges::<T> { ranges: ranges };
    }

    /// Return `true` if no ranges are stored.
    pub const fn is_empty(self: &Self) bool {
        return self.ranges.len() == 0;
    }

    /// Return a reference to the `i`-th range, or `None` if out of bounds.
    pub const fn get(self: &Self, i: usize) Option<&(T, T)> {
        if i >= self.ranges.len() {
            return None;
        }
        return Some(&self.ranges[i]);
    }

    /// Return all ranges as a read-only slice.
    pub const fn as_slice(self: &Self) [](T, T) {
        return self.ranges.as_slice();
    }
}

extend<T> DisjointRanges<T> as Len {
    pub const fn len(self: &Self) usize {
        return self.ranges.len();
    }
}

extend<T> DisjointRanges<T> as Index<(T, T), [](T, T)> {
    pub fn index(self: &Self, i: usize) &(T, T) {
        return &self.ranges[i];
    }

    pub fn index_range(self: &Self, r: Range<usize>) [](T, T) {
        return self.ranges.index_range(r);
    }
}

/// Contiguous mutable buffer that `parallel for` can partition into disjoint element writes.
pub interface DisjointBuf {
    type Elem;
    /// Return raw mutable pointer and element length of the backing buffer.
    fn disjoint_parts(self: &mut Self) (*mut Self::Elem, usize);
}

extend<T: Send> SliceMut<T> as DisjointBuf {
    type Elem = T;
    pub fn disjoint_parts(self: &mut Self) (*mut T, usize) {
        return (self.ptr, self.len);
    }
}

extend<T: Send, A: Allocator> Vector<T, A> as DisjointBuf {
    type Elem = T;
    pub fn disjoint_parts(self: &mut Self) (*mut T, usize) {
        let s = self.as_mut_slice();
        return (s.ptr, s.len);
    }
}

extend<T: Send, const N: usize> Array<T, N> as DisjointBuf {
    type Elem = T;
    pub fn disjoint_parts(self: &mut Self) (*mut T, usize) {
        let s = self.as_mut_slice();
        return (s.ptr, s.len);
    }
}

extend<T: Send, const N: usize> StaticVector<T, N> as DisjointBuf {
    type Elem = T;
    pub fn disjoint_parts(self: &mut Self) (*mut T, usize) {
        let s = self.as_mut_slice();
        return (s.ptr, s.len);
    }
}

/// Non-owning raw slice handle for compiler-verified disjoint parallel writes.
@derive(Copy)
pub struct DisjointWrite<T> {
    ptr: *mut T,
    len: usize,
}

// Safety: callers guarantee every concurrent access targets a disjoint index while the backing buffer lives.
unsafe extend<T: Send> DisjointWrite<T> as Send {}
unsafe extend<T: Send> DisjointWrite<T> as Sync {}

/// Capture the raw pointer and length of `buf` for a scoped `parallel for` write; compiler lowering shim.
///
/// Safety: `buf` must outlive all accesses through the returned handle, and concurrent writes must be disjoint.
pub unsafe fn sugar_write_buf<B: DisjointBuf>(buf: &mut B) DisjointWrite<B::Elem> {
    let (p, n) = buf.disjoint_parts();
    return DisjointWrite::<B::Elem> { ptr: p, len: n };
}

/// Return a bounds-checked mutable element pointer into `w`; compiler lowering shim.
///
/// Safety: no other task may concurrently read or write element `idx`.
/// Panics: `idx >= w.len`.
pub unsafe const fn sugar_ptr_at<T>(w: &DisjointWrite<T>, idx: usize) *mut T {
    if idx >= w.len {
        panic("parallel for: disjoint write index out of bounds");
    }
    return w.ptr + idx;
}

/// Read the `i`-th index from a [`Distinct`] witness; compiler lowering shim.
pub const fn sugar_distinct_at(d: &Distinct<usize>, i: usize) usize {
    return d.items[i];
}

/// Read the `i`-th half-open range from a [`DisjointRanges`] witness; compiler lowering shim.
pub const fn sugar_range_at(r: &DisjointRanges<usize>, i: usize) (usize, usize) {
    return r.ranges[i];
}

/// Evaluate `f(i)` in parallel and write each result into `dst[indices[i]]`.
///
/// Panics: any index in `indices` is out of bounds for `dst`.
pub fn scatter<T: Send, F: fn(usize) T + Send + Sync>(dst: &mut []mut T, indices: &Distinct<usize>, f: F) {
    let dw = unsafe sugar_write_buf(dst);
    data::range(
        0..indices.len(),
        |i| {
            let idx = sugar_distinct_at(indices, i);
            let p = unsafe sugar_ptr_at(&dw, idx);
            unsafe {
                *p = f(i);
            }
        },
    );
}

/// Execute `f(i, subslice)` in parallel for each disjoint `[lo, hi)` range in `ranges`.
///
/// Panics: any range end exceeds `dst.len()`.
pub fn for_ranges<T: Send, F: fn(usize, []mut T) + Send + Sync>(dst: &mut []mut T, ranges: &DisjointRanges<usize>, f: F) {
    let dw = unsafe sugar_write_buf(dst);
    data::range(
        0..ranges.len(),
        |i| {
            let (lo, hi) = sugar_range_at(ranges, i);
            if hi > dw.len {
                panic("for_ranges: range out of bounds");
            }
            let sub = unsafe SliceMut::<T> { ptr: dw.ptr + lo, len: hi - lo };
            f(i, sub);
        },
    );
}

/// Execute `f(tile, subslice)` in parallel across `count` non-overlapping tiles of `width` at step `stride`.
///
/// Panics: `width > stride`, or the final tile extends past `dst.len()`.
pub fn for_tiles<T: Send, F: fn(usize, []mut T) + Send + Sync>(
    dst: &mut []mut T,
    count: usize,
    stride: usize,
    width: usize,
    f: F,
) {
    assert(width <= stride, "for_tiles: width must not exceed stride");
    if count == 0 {
        return;
    }
    let dw = unsafe sugar_write_buf(dst);
    if width > dw.len || stride != 0 && count - 1 > (dw.len - width) / stride {
        panic("for_tiles: tile out of bounds");
    }
    data::range(
        0..count,
        |tile| {
            let lo = tile * stride;
            let sub = unsafe SliceMut::<T> { ptr: dw.ptr + lo, len: width };
            f(tile, sub);
        },
    );
}
