// Provably disjoint write witnesses and parallel scatter/tile/range helpers.
//
// `Distinct<T>` witnesses that every element in its vector is pairwise distinct.
// `DisjointRanges<T>` witnesses that every half-open `[lo, hi)` range in its vector is valid (`lo <= hi`)
// and pairwise non-overlapping.
//
// `parallel for` uses these types (along with affine and tiled index proofs in `src/hir/lower.spc`) to
// allow safe direct writes (`out[i] = ...`, `out[2*i] = ...`, `out[i*S + j] = ...`, `out[d[i]] = ...`,
// `for j in r.0..r.1 { out[j] = ... }`) into a shared mutable buffer without data races.

import std::parallel::data as data;

/// A vector whose elements are proven pairwise distinct at construction time.
pub struct Distinct<T> {
    items: Vector<T>,
}

extend<T: Ord + Eq + Copy> Distinct<T> {
    /// Verify pairwise distinctness in O(n log n) while preserving element order.
    /// Returns `None` if any two elements are equal.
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
    /// Construct a `Distinct<T>` without checking. Caller must guarantee all elements are pairwise distinct.
    pub unsafe const fn from_unchecked(items: Vector<T>) Distinct<T> {
        return Distinct::<T> { items: items };
    }

    pub const fn is_empty(self: &Self) bool {
        return self.items.len() == 0;
    }

    pub const fn get(self: &Self, i: usize) Option<&T> {
        if i >= self.items.len() {
            return None;
        }
        return Some(&self.items[i]);
    }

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

/// A vector of half-open `[lo, hi)` ranges proven valid (`lo <= hi`) and pairwise disjoint.
pub struct DisjointRanges<T> {
    ranges: Vector<(T, T)>,
}

extend<T: Ord + Copy> DisjointRanges<T> {
    /// Verify that every `(lo, hi)` satisfies `lo <= hi` and all non-empty ranges are pairwise disjoint.
    /// Preserves caller order; returns `None` on any invalid or overlapping range.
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
    /// Construct `DisjointRanges<T>` without checking. Caller must guarantee `lo <= hi` and pairwise non-overlap.
    pub unsafe const fn from_unchecked(ranges: Vector<(T, T)>) DisjointRanges<T> {
        return DisjointRanges::<T> { ranges: ranges };
    }

    pub const fn is_empty(self: &Self) bool {
        return self.ranges.len() == 0;
    }

    pub const fn get(self: &Self, i: usize) Option<&(T, T)> {
        if i >= self.ranges.len() {
            return None;
        }
        return Some(&self.ranges[i]);
    }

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

/// Contiguous mutable buffers that `parallel for` can partition across disjoint element writes.
pub interface DisjointBuf {
    type Elem;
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

/// Non-owning handle over a mutable buffer whose element writes are proven disjoint across parallel iterations.
@derive(Copy)
pub struct DisjointWrite<T> {
    ptr: *mut T,
    len: usize,
}

unsafe extend<T: Send> DisjointWrite<T> as Send {}
unsafe extend<T: Send> DisjointWrite<T> as Sync {}

// Compiler-inserted shims for proven-disjoint `parallel for` writes (see `src/hir/lower.spc`).

/// Capture raw pointer and length of `buf` for the duration of a scoped `parallel for`.
/// Sound only when the compiler has proven all concurrent element accesses disjoint.
pub unsafe fn sugar_write_buf<B: DisjointBuf>(buf: &mut B) DisjointWrite<B::Elem> {
    let (p, n) = buf.disjoint_parts();
    return DisjointWrite::<B::Elem> { ptr: p, len: n };
}

/// Bounds-checked element pointer into a `DisjointWrite<T>`.
pub unsafe const fn sugar_ptr_at<T>(w: &DisjointWrite<T>, idx: usize) *mut T {
    if idx >= w.len {
        panic("parallel for: disjoint write index out of bounds");
    }
    return w.ptr + idx;
}

/// Read the `i`-th distinct index; enforces at typecheck time that `d` is `Distinct<usize>`.
pub const fn sugar_distinct_at(d: &Distinct<usize>, i: usize) usize {
    return d.items[i];
}

/// Read the `i`-th disjoint range; enforces at typecheck time that `r` is `DisjointRanges<usize>`.
pub const fn sugar_range_at(r: &DisjointRanges<usize>, i: usize) (usize, usize) {
    return r.ranges[i];
}

/// Write `f(i)` into `dst[indices[i]]` in parallel for every `i` in `0..indices.len()`.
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

/// Run `f(i, subslice)` in parallel for each disjoint range `ranges[i] = (lo, hi)` of `dst`.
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

/// Run `f(tile, subslice)` in parallel over `count` contiguous tiles of stride `stride` (each of width `width <= stride`).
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
