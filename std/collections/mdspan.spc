// Multidimensional views over a slice, after C++ <mdspan>. `MdSpan<'a, T, R>` reads and `MdSpanMut<'a, T, R>`
// writes the elements of a `[]'a T` or `[]'a mut T` through R run-time extents and R strides in element units:
// index tuple (i0, .., iR-1) is element `i0 * stride(0) + .. + iR-1 * stride(R-1)` of the slice. A view owns
// nothing, never allocates, and borrows its slice for `'a`: the slice cannot be moved, resized or written
// elsewhere while a view of it lives, so a view never dangles and no operation invalidates another view.
//
// Layouts, with the C++ names: `row_major` is `layout_right` (the last index is contiguous, strides are the
// products of the later extents), `col_major` is `layout_left` (the first index is contiguous), `strided` is
// `layout_stride` with caller strides. Unlike `layout_stride`, a stride may be 0, which repeats one element
// along that dimension (broadcasting); such a view is not unique, and writes through two index tuples that
// differ only there reach one element.
//
// Validation: every constructor checks, once, that the element count, every stride and the required span
// size (the largest offset plus one) fit `usize`, and that the largest offset is below the slice length. A
// failure returns `MdSpanError`: extents often come from user data, so a bad shape is an expected error, not a
// panic. A view with a zero extent has no elements and needs no slice elements; `strided` then accepts any
// strides, while the strides that `row_major` and `col_major` compute must still fit `usize`. After
// construction an in-range index tuple always maps inside the slice, so access needs no overflow check.
//
// Complexity: construction, `get`, `get_checked`, `get_mut`, `set`, `size`, `slice_dim` and `fix` are O(R)
// (`get` is R compares and one multiply-add chain); `is_unique`, `is_exhaustive` and `is_contiguous` are
// O(R^2). Iteration visits the index tuples in row-major order (the last index fastest, whatever the layout)
// at O(1) amortized per element when every extent is at least 2, O(R) in the worst case; it is
// double-ended with an exact size. `as_slice` gives the fastest walk over a contiguous view.
//
// Thread safety: `MdSpan` and `MdIter` are `Send` and `Sync` when `T` is `Sync`, as `&T` is; `MdSpanMut` is
// `Send` when `T` is `Send` and `Sync` when `T` is `Sync`, as `&mut T` is. `MdSpan` is `Copy`; `MdSpanMut` is
// exclusive like `[]mut T`: it moves, and its sub-views reborrow it.

import std::spec::arith;
import std::spec::seq as *;

/// Why a constructor rejected a shape.
@derive(Eq, Format)
pub enum MdSpanError {
    /// The element count, a stride, or the required span size (the largest offset plus one) does not fit
    /// `usize`.
    Overflow,
    /// The slice has `len` elements; the largest offset needs `required` (C++ `required_span_size`).
    TooShort { required: usize, len: usize },
}

// Extents and strides of a view. Invariant, set by `checked_span`: the element count and every offset of an
// in-range index tuple fit `usize`.
@derive(Copy)
struct Shape<const R: usize> {
    extents: [usize; R],
    strides: [usize; R],
}

spec fn av(a: []usize) Seq<usize> {
    return a.view();
}

// --- Pure mathematical model of multidimensional shapes and offsets over `Seq<usize>` ---

spec fn shape_non_empty(e: Seq<usize>, k: int) bool
    requires 0 <= k && k <= e.len()
    decreases k
{
    return if k == 0 {
        true
    } else {
        e[k - 1] > 0 && shape_non_empty(e, k - 1)
    };
}

spec fn shape_in_bounds(e: Seq<usize>, idx: Seq<usize>, k: int) bool
    requires 0 <= k && k <= e.len() && k <= idx.len()
    decreases k
{
    return if k == 0 {
        true
    } else {
        idx[k - 1] < e[k - 1] && shape_in_bounds(e, idx, k - 1)
    };
}

spec fn shape_prod(e: Seq<usize>, k: int) int
    requires 0 <= k && k <= e.len()
    decreases k
{
    return if k == 0 {
        1
    } else {
        shape_prod(e, k - 1) * e[k - 1] as int
    };
}

spec fn shape_max_off(e: Seq<usize>, st: Seq<usize>, k: int) int
    requires 0 <= k && k <= e.len() && k <= st.len()
    decreases k
{
    return if k == 0 {
        0
    } else {
        shape_max_off(e, st, k - 1) + if e[k - 1] > 0 {
            (e[k - 1] as int - 1) * st[k - 1] as int
        } else {
            0
        }
    };
}

spec fn shape_offset_sum(st: Seq<usize>, idx: Seq<usize>, k: int) int
    requires 0 <= k && k <= st.len() && k <= idx.len()
    decreases k
{
    return if k == 0 {
        0
    } else {
        shape_offset_sum(st, idx, k - 1) + idx[k - 1] as int * st[k - 1] as int
    };
}

spec fn shape_span(e: Seq<usize>, st: Seq<usize>) int
    requires e.len() == st.len()
{
    return if shape_non_empty(e, e.len()) {
        shape_max_off(e, st, e.len()) + 1
    } else {
        0
    };
}

spec fn shape_valid(e: Seq<usize>, st: Seq<usize>) bool
    requires e.len() == st.len()
{
    return !shape_non_empty(e, e.len()) || shape_prod(e, e.len()) <= usize::MAX as int && shape_max_off(e, st, e.len()) < usize::MAX as int;
}

lemma non_empty_prefix(e: Seq<usize>, k: int, n: int)
    requires 0 <= k && k <= n && n <= e.len() && shape_non_empty(e, n)
    ensures shape_non_empty(e, k)
    decreases n - k
{
    if k < n {
        non_empty_prefix(e, k, n - 1);
    }
}

lemma non_empty_at(e: Seq<usize>, k: int, j: int)
    requires 0 <= j && j < k && k <= e.len() && shape_non_empty(e, k)
    ensures e[j] > 0
    decreases k - j
{
    if j + 1 < k {
        non_empty_at(e, k - 1, j);
    }
}

lemma non_empty_zero(e: Seq<usize>, j: int, n: int)
    requires 0 <= j && j < n && n <= e.len() && e[j] == 0
    ensures !shape_non_empty(e, n)
    decreases n - j
{
    if j + 1 < n {
        non_empty_zero(e, j, n - 1);
    }
}

lemma in_bounds_non_empty(e: Seq<usize>, idx: Seq<usize>, k: int)
    requires 0 <= k && k <= e.len() && k <= idx.len() && shape_in_bounds(e, idx, k)
    ensures shape_non_empty(e, k)
    decreases k
{
    if k > 0 {
        in_bounds_non_empty(e, idx, k - 1);
    }
}

lemma in_bounds_at(e: Seq<usize>, idx: Seq<usize>, k: int, j: int)
    requires 0 <= j && j < k && k <= e.len() && k <= idx.len() && shape_in_bounds(e, idx, k)
    ensures idx[j] < e[j]
    decreases k - j
{
    if j + 1 < k {
        in_bounds_at(e, idx, k - 1, j);
    }
}

lemma in_bounds_fail(e: Seq<usize>, idx: Seq<usize>, j: int, n: int)
    requires 0 <= j && j < n && n <= e.len() && n <= idx.len() && idx[j] >= e[j]
    ensures !shape_in_bounds(e, idx, n)
    decreases n - j
{
    if j + 1 < n {
        in_bounds_fail(e, idx, j, n - 1);
    }
}

lemma in_bounds_keep(e: Seq<usize>, a: Seq<usize>, b: Seq<usize>, k: int)
    requires 0 <= k && k <= e.len() && k <= a.len() && k <= b.len() && shape_in_bounds(e, a, k)
    requires forall j in 0..k { b[j] == a[j] }
    ensures shape_in_bounds(e, b, k)
    decreases k
{
    if k > 0 {
        in_bounds_keep(e, a, b, k - 1);
    }
}

lemma in_bounds_set(e: Seq<usize>, a: Seq<usize>, b: Seq<usize>, pos: int, k: int)
    requires 0 <= k && k <= e.len() && k <= a.len() && k <= b.len() && shape_in_bounds(e, a, k)
    requires 0 <= pos && pos < e.len() && pos < b.len() && b[pos] < e[pos]
    requires forall j in 0..k { j == pos || b[j] == a[j] }
    ensures shape_in_bounds(e, b, k)
    decreases k
{
    if k > 0 {
        in_bounds_set(e, a, b, pos, k - 1);
    }
}

lemma prod_positive_low(e: Seq<usize>, k: int)
    requires 0 <= k && k <= e.len() && shape_non_empty(e, k)
    ensures shape_prod(e, k) >= 1
    decreases k
{
    if k > 0 {
        prod_positive_low(e, k - 1);
        arith::mul_le(1, e[k - 1] as int, shape_prod(e, k - 1));
    }
}

lemma prod_positive(e: Seq<usize>, k: int)
    requires 0 <= k && k <= e.len() && shape_non_empty(e, e.len())
    ensures shape_prod(e, k) >= 1 && shape_prod(e, k) <= shape_prod(e, e.len())
    decreases e.len() - k
{
    non_empty_prefix(e, k, e.len());
    prod_positive_low(e, k);
    if k < e.len() {
        non_empty_at(e, e.len(), k);
        prod_positive(e, k + 1);
        arith::mul_le(1, e[k] as int, shape_prod(e, k));
    }
}

lemma max_off_nonneg_low(e: Seq<usize>, st: Seq<usize>, k: int)
    requires 0 <= k && k <= e.len() && k <= st.len()
    ensures shape_max_off(e, st, k) >= 0
    decreases k
{
    if k > 0 {
        max_off_nonneg_low(e, st, k - 1);
    }
}

lemma max_off_nonneg(e: Seq<usize>, st: Seq<usize>, k: int)
    requires 0 <= k && k <= e.len() && e.len() == st.len()
    ensures shape_max_off(e, st, k) >= 0 && shape_max_off(e, st, k) <= shape_max_off(e, st, e.len())
    decreases e.len() - k
{
    max_off_nonneg_low(e, st, k);
    if k < e.len() {
        max_off_nonneg(e, st, k + 1);
    }
}

lemma max_off_term(e: Seq<usize>, st: Seq<usize>, k: int)
    requires 0 <= k && k < e.len() && e.len() == st.len() && e[k] > 0
    ensures (e[k] as int - 1) * st[k] as int <= shape_max_off(e, st, e.len())
{
    max_off_nonneg(e, st, k);
    max_off_nonneg(e, st, k + 1);
}

lemma offset_le_max(e: Seq<usize>, st: Seq<usize>, idx: Seq<usize>, k: int)
    requires 0 <= k && k <= e.len() && k <= st.len() && k <= idx.len() && shape_in_bounds(e, idx, k)
    ensures 0 <= shape_offset_sum(st, idx, k) && shape_offset_sum(st, idx, k) <= shape_max_off(e, st, k)
    decreases k
{
    if k > 0 {
        offset_le_max(e, st, idx, k - 1);
        arith::mul_le(idx[k - 1] as int, e[k - 1] as int - 1, st[k - 1] as int);
    }
}

spec fn sliced_match(se: Seq<usize>, ss: Seq<usize>, oe: Seq<usize>, os: Seq<usize>, d: int, lo: int, hi: int, k: int) bool
    requires se.len() == ss.len() && oe.len() == se.len() && os.len() == se.len()
    requires 0 <= d && d < se.len() && lo <= hi && 0 <= k && k <= se.len()
    decreases k
{
    return if k == 0 {
        true
    } else {
        os[k - 1] == ss[k - 1] && oe[k - 1] as int == if k - 1 == d {
            hi - lo
        } else {
            se[k - 1] as int
        } && sliced_match(se, ss, oe, os, d, lo, hi, k - 1)
    };
}

lemma sliced_match_build(
    se: Seq<usize>,
    ss: Seq<usize>,
    oe: Seq<usize>,
    os: Seq<usize>,
    d: int,
    lo: int,
    hi: int,
    k: int,
)
    requires se.len() == ss.len() && oe.len() == se.len() && os.len() == se.len()
    requires 0 <= d && d < se.len() && lo <= hi && 0 <= k && k <= se.len()
    requires os == ss && oe[d] as int == hi - lo
    requires forall j in 0..k { j == d || oe[j] == se[j] }
    ensures sliced_match(se, ss, oe, os, d, lo, hi, k)
    decreases k
{
    if k > 0 {
        sliced_match_build(se, ss, oe, os, d, lo, hi, k - 1);
    }
}

lemma sliced_prod(se: Seq<usize>, ss: Seq<usize>, oe: Seq<usize>, os: Seq<usize>, d: int, lo: int, hi: int, k: int)
    requires se.len() == ss.len() && oe.len() == se.len() && os.len() == se.len()
    requires 0 <= d && d < se.len() && 0 <= lo && lo < hi && hi <= se[d] as int
    requires 0 <= k && k <= se.len() && shape_non_empty(oe, k) && sliced_match(se, ss, oe, os, d, lo, hi, k)
    ensures shape_non_empty(se, k) && shape_prod(oe, k) <= shape_prod(se, k)
    decreases k
{
    if k > 0 {
        sliced_prod(se, ss, oe, os, d, lo, hi, k - 1);
        prod_positive_low(se, k - 1);
        prod_positive_low(oe, k - 1);
        let po = shape_prod(oe, k - 1);
        let ps = shape_prod(se, k - 1);
        if k - 1 == d {
            let e_out = hi - lo;
            let e_s = se[d] as int;
            arith::mul_le(po, ps, e_out);
            arith::mul_le(e_out, e_s, ps);
            assert po * e_out <= ps * e_out && ps * e_out == e_out * ps && e_out * ps <= e_s * ps && e_s * ps == ps * e_s by {};
        } else {
            arith::mul_le(po, ps, se[k - 1] as int);
        }
    }
}

lemma mul_add_r(a: int, b: int, c: int)
    requires a >= 0 && b >= 0 && c >= 0
    ensures (a + b) * c == a * c + b * c
    decreases a
{
    if a > 0 {
        mul_add_r(a - 1, b, c);
    }
}

lemma sliced_max_off(se: Seq<usize>, ss: Seq<usize>, oe: Seq<usize>, os: Seq<usize>, d: int, lo: int, hi: int, k: int)
    requires se.len() == ss.len() && oe.len() == se.len() && os.len() == se.len()
    requires 0 <= d && d < se.len() && 0 <= lo && lo < hi && hi <= se[d] as int
    requires 0 <= k && k <= se.len() && shape_non_empty(oe, k) && shape_non_empty(se, k)
    requires sliced_match(se, ss, oe, os, d, lo, hi, k)
    ensures shape_max_off(oe, os, k) + if k > d {
        lo * ss[d] as int
    } else {
        0
    } <= shape_max_off(se, ss, k)
    decreases k
{
    if k > 0 {
        sliced_max_off(se, ss, oe, os, d, lo, hi, k - 1);
        if k - 1 == d {
            let st = ss[d] as int;
            assert os[d] as int == st && oe[d] as int == hi - lo by {};
            arith::mul_eq(st, oe[d] as int - 1, hi - lo - 1);
            assert (oe[d] as int - 1) * os[d] as int == (hi - lo - 1) * st by {};
            mul_add_r(hi - lo - 1, lo, st);
            arith::mul_eq(st, hi - lo - 1 + lo, hi - 1);
            assert (hi - lo - 1) * st + lo * st == (hi - 1) * st by {};
            arith::mul_le(hi - 1, se[d] as int - 1, st);
        } else {
            assert oe[k - 1] == se[k - 1] && os[k - 1] == ss[k - 1] by {};
        }
    }
}

spec fn fixed_match(se: Seq<usize>, ss: Seq<usize>, oe: Seq<usize>, os: Seq<usize>, d: int, k: int) bool
    requires se.len() == ss.len() && oe.len() == os.len() && oe.len() + 1 == se.len()
    requires 0 <= d && d < se.len() && 0 <= k && k <= se.len()
    decreases k
{
    return if k == 0 {
        true
    } else if k - 1 == d {
        fixed_match(se, ss, oe, os, d, k - 1)
    } else if k - 1 < d {
        oe[k - 1] == se[k - 1] && os[k - 1] == ss[k - 1] && fixed_match(se, ss, oe, os, d, k - 1)
    } else {
        oe[k - 2] == se[k - 1] && os[k - 2] == ss[k - 1] && fixed_match(se, ss, oe, os, d, k - 1)
    };
}

lemma fixed_match_keep(
    se: Seq<usize>,
    ss: Seq<usize>,
    ae: Seq<usize>,
    a_s: Seq<usize>,
    be: Seq<usize>,
    bs: Seq<usize>,
    d: int,
    pos: int,
    k: int,
)
    requires se.len() == ss.len() && ae.len() == a_s.len() && be.len() == bs.len()
    requires ae.len() + 1 == se.len() && be.len() == ae.len()
    requires 0 <= d && d < se.len() && 0 <= k && k <= se.len() && fixed_match(se, ss, ae, a_s, d, k)
    requires pos >= if k <= d {
        k
    } else {
        k - 1
    } && pos <= ae.len()
    requires forall m in 0..pos { be[m] == ae[m] && bs[m] == a_s[m] }
    ensures fixed_match(se, ss, be, bs, d, k)
    decreases k
{
    if k > 0 {
        fixed_match_keep(se, ss, ae, a_s, be, bs, d, pos, k - 1);
        if k - 1 < d {
            assert be[k - 1] == ae[k - 1] && bs[k - 1] == a_s[k - 1] by {};
        } else if k - 1 > d {
            assert be[k - 2] == ae[k - 2] && bs[k - 2] == a_s[k - 2] by {};
        }
    }
}

lemma fixed_prod(se: Seq<usize>, ss: Seq<usize>, oe: Seq<usize>, os: Seq<usize>, d: int, k: int)
    requires se.len() == ss.len() && oe.len() == os.len() && oe.len() + 1 == se.len()
    requires 0 <= d && d < se.len() && se[d] > 0 && 0 <= k && k <= se.len()
    requires fixed_match(se, ss, oe, os, d, k)
    requires shape_non_empty(
        oe,
        if k <= d {
            k
        } else {
            k - 1
        },
    )
    ensures shape_non_empty(se, k) && shape_prod(
        oe,
        if k <= d {
            k
        } else {
            k - 1
        },
    ) <= shape_prod(se, k)
    decreases k
{
    if k > 0 {
        let ok = if k <= d {
            k
        } else {
            k - 1
        };
        let ok_prev = if k - 1 <= d {
            k - 1
        } else {
            k - 2
        };
        non_empty_prefix(oe, ok_prev, ok);
        fixed_prod(se, ss, oe, os, d, k - 1);
        prod_positive_low(se, k - 1);
        let ps = shape_prod(se, k - 1);
        if k - 1 == d {
            let e_d = se[d] as int;
            arith::mul_le(1, e_d, ps);
            assert ps * e_d == e_d * ps && e_d * ps >= ps by {};
        } else {
            let po = shape_prod(oe, ok_prev);
            arith::mul_le(po, ps, se[k - 1] as int);
        }
    }
}

lemma fixed_max_off(se: Seq<usize>, ss: Seq<usize>, oe: Seq<usize>, os: Seq<usize>, d: int, i: int, k: int)
    requires se.len() == ss.len() && oe.len() == os.len() && oe.len() + 1 == se.len()
    requires 0 <= d && d < se.len() && 0 <= i && i < se[d] as int && 0 <= k && k <= se.len()
    requires fixed_match(se, ss, oe, os, d, k)
    requires shape_non_empty(
        oe,
        if k <= d {
            k
        } else {
            k - 1
        },
    ) && shape_non_empty(se, k)
    ensures shape_max_off(
        oe,
        os,
        if k <= d {
            k
        } else {
            k - 1
        },
    ) + if k > d {
        i * ss[d] as int
    } else {
        0
    } <= shape_max_off(se, ss, k)
    decreases k
{
    if k > 0 {
        let ok = if k <= d {
            k
        } else {
            k - 1
        };
        let ok_prev = if k - 1 <= d {
            k - 1
        } else {
            k - 2
        };
        non_empty_prefix(oe, ok_prev, ok);
        fixed_max_off(se, ss, oe, os, d, i, k - 1);
        if k - 1 == d {
            arith::mul_le(i, se[d] as int - 1, ss[d] as int);
        }
    }
}

lemma shape2_unfold(e: Seq<usize>, st: Seq<usize>)
    requires e.len() == 2 && st.len() == 2
    ensures shape_non_empty(e, 2) == (e[0] > 0 && e[1] > 0)
    ensures shape_prod(e, 2) == e[0] as int * e[1] as int
    ensures shape_max_off(e, st, 2) == if e[0] > 0 {
        (e[0] as int - 1) * st[0] as int
    } else {
        0
    } + if e[1] > 0 {
        (e[1] as int - 1) * st[1] as int
    } else {
        0
    }
{
    assert shape_non_empty(e, 0) && shape_non_empty(e, 1) == e[0] > 0 by {};
    assert shape_prod(e, 0) == 1 && shape_prod(e, 1) == e[0] as int by {};
    assert shape_max_off(e, st, 0) == 0 by {};

    assert shape_max_off(e, st, 1) == if e[0] > 0 {
        (e[0] as int - 1) * st[0] as int
    } else {
        0
    } by {};
}

/// A read-only view of a slice with R dimensions. See the module comment for the layout rules.
@derive(Copy)
pub struct MdSpan<'a, T, const R: usize>
    invariant shape_valid(av(self.shape.extents), av(self.shape.strides)) && self.data.len as int == shape_span(
        av(self.shape.extents),
        av(self.shape.strides),
    )
{
    data: Slice<'a, T>, // starts at the element of index (0, .., 0); len is the required span size
    shape: Shape<R>,
}

/// A writable view of a slice with R dimensions; exclusive like `[]mut T`.
pub struct MdSpanMut<'a, T, const R: usize>
    invariant shape_valid(av(self.shape.extents), av(self.shape.strides)) && self.data.len as int == shape_span(
        av(self.shape.extents),
        av(self.shape.strides),
    )
{
    data: SliceMut<'a, T>, // starts at the element of index (0, .., 0); len is the required span size
    shape: Shape<R>,
}

/// The elements of an `MdSpan` in row-major index order (the last index fastest); double-ended, exact size.
pub struct MdIter<'a, T, const R: usize>
    invariant shape_valid(av(self.shape.extents), av(self.shape.strides)) && self.outer <= R
    invariant self.left == 0 || shape_non_empty(av(self.shape.extents), R as int) && self.run_len > 0 && self.front_run <= self.run_len && self.back_run <= self.run_len && shape_in_bounds(
        av(self.shape.extents),
        av(self.front),
        self.outer as int,
    ) && shape_in_bounds(av(self.shape.extents), av(self.back), self.outer as int)
{
    ptr: *const T,
    shape: Shape<R>,
    // A run is a sequence of elements one `step` apart: the last dimensions, fused while each stride is the
    // run's reach. `outer` dimensions remain, and their indices are the digits below.
    step: usize,
    run_len: usize,
    outer: usize,
    front: [usize; R], // indices of the outer dimensions at the front
    front_offset: usize, // offset of the next element from the front
    front_run: usize, // elements left in the front run
    back: [usize; R], // indices of the outer dimensions at the back
    back_offset: usize, // offset of the next element from the back
    back_run: usize, // elements left in the back run
    left: usize, // elements not yet yielded from either end
}

// The strides of a dense layout: `last_fastest` gives `layout_right`, else `layout_left`.
const fn dense_shape<const R: usize>(extents: [usize; R], last_fastest: bool) Result<Shape<R>, MdSpanError>
    ensures |r| switch r {
        Ok(sh) => sh.extents == extents,
        Err(_) => true,
    }
{
    let mut strides: [usize; R] = [0; R];
    let mut step: usize = 1;
    for k in 0..R {
        let d = if last_fastest {
            R - 1 - k
        } else {
            k
        };
        unsafe {
            strides[d] = step;
        }
        if k + 1 < R {
            let (next, overflow) = step.overflowing_mul(unsafe extents[d]);
            if overflow {
                return Err(Overflow);
            }
            step = next;
        }
    }
    return Ok(Shape::<R> { extents: extents, strides: strides });
}

// The required span size of `shape` over a slice of `len` elements, or why the shape does not fit it.
const fn checked_span<const R: usize>(shape: &Shape<R>, len: usize) Result<usize, MdSpanError>
    ensures |r| switch r {
        Ok(sp) => shape_valid(av(shape.extents), av(shape.strides)) && sp as int == shape_span(
            av(shape.extents),
            av(shape.strides),
        ) && sp <= len,
        Err(_) => true,
    }
{
    if shape.is_empty() {
        // No index tuple exists: nothing is read, so neither the strides nor the slice matter.
        return Ok(0);
    }
    let mut count: usize = 1;
    let mut last: usize = 0;
    for k in 0..R
        invariant count as int == shape_prod(av(shape.extents), k as int)
        invariant last as int == shape_max_off(av(shape.extents), av(shape.strides), k as int)
    {
        non_empty_at(av(shape.extents), R as int, k as int);
        let extent = unsafe shape.extents[k];
        let (c, count_overflow) = count.overflowing_mul(extent);
        let (term, term_overflow) = (extent - 1).overflowing_mul(unsafe shape.strides[k]);
        let (l, last_overflow) = last.overflowing_add(term);
        if count_overflow || term_overflow || last_overflow {
            return Err(Overflow);
        }
        count = c;
        last = l;
    }
    if last == usize::MAX {
        return Err(Overflow);
    }
    if last >= len {
        return Err(MdSpanError::TooShort { required: last + 1, len: len });
    }
    return Ok(last + 1);
}

// The dimensions of extent above 1 that move the offset (stride above 0), sorted by stride: (strides,
// extents, count). The other dimensions add nothing to the set of offsets.
const fn moving_dims<const R: usize>(shape: &Shape<R>) ([usize; R], [usize; R], usize)
    ensures |r| r.2 <= R
{
    let mut strides: [usize; R] = [0; R];
    let mut extents: [usize; R] = [0; R];
    let mut n: usize = 0;
    for k in 0..R
        invariant n <= k
    {
        let (e, s) = unsafe (shape.extents[k], shape.strides[k]);
        if e > 1 && s > 0 {
            let mut j = n;
            while j > 0 && unsafe strides[j - 1] > s
                invariant j <= n
                decreases j
            {
                unsafe {
                    strides[j] = strides[j - 1];
                    extents[j] = extents[j - 1];
                }
                j -= 1;
            }
            unsafe {
                strides[j] = s;
                extents[j] = e;
            }
            n += 1;
        }
    }
    return (strides, extents, n);
}

extend<const R: usize> Shape<R> {
    const fn extent(self: &Shape<R>, d: usize) usize
        panics if d >= R
        ensures |r| r == self.extents[d]
    {
        if d >= R {
            panic("mdspan: dimension out of range");
        }
        return unsafe self.extents[d];
    }

    const fn stride(self: &Shape<R>, d: usize) usize
        panics if d >= R
        ensures |r| r == self.strides[d]
    {
        if d >= R {
            panic("mdspan: dimension out of range");
        }
        return unsafe self.strides[d];
    }

    // True when some extent is 0. Such a shape has no index tuple, and its strides may be any values.
    const fn is_empty(self: &Shape<R>) bool
        ensures |r| r == !shape_non_empty(av(self.extents), av(self.extents).len())
    {
        for k in 0..R
            invariant shape_non_empty(av(self.extents), k as int)
        {
            if unsafe self.extents[k] == 0 {
                non_empty_zero(av(self.extents), k as int, R as int);
                return true;
            }
        }
        return false;
    }

    const fn size(self: &Shape<R>) usize
        requires shape_valid(av(self.extents), av(self.strides))
        ensures |r| r as int == if shape_non_empty(av(self.extents), R as int) {
            shape_prod(av(self.extents), R as int)
        } else {
            0
        }
        ensures |r| r > 0 == shape_non_empty(av(self.extents), R as int)
    {
        if self.is_empty() {
            return 0;
        }
        let mut count: usize = 1;
        for k in 0..R
            invariant count as int == shape_prod(av(self.extents), k as int)
        {
            prod_positive(av(self.extents), k as int + 1);
            count *= unsafe self.extents[k];
        }
        prod_positive(av(self.extents), R as int);
        return count;
    }

    // Offset of `idx`; panics unless every index is below its extent.
    const fn offset(self: &Shape<R>, idx: [usize; R]) usize
        requires shape_valid(av(self.extents), av(self.strides))
        panics if !shape_in_bounds(av(self.extents), av(idx), R as int)
        ensures |r| r as int == shape_offset_sum(av(self.strides), av(idx), R as int) && r as int < shape_span(
            av(self.extents),
            av(self.strides),
        )
    {
        if self.is_empty() {
            // If some extent is 0, no index tuple is in bounds (avoids intermediate overflow on empty strided views).
            assert !shape_in_bounds(av(self.extents), av(idx), R as int) by {
                if shape_in_bounds(av(self.extents), av(idx), R as int) {
                    in_bounds_non_empty(av(self.extents), av(idx), R as int);
                }
            };
            panic("mdspan: index out of bounds");
        }
        let mut offset: usize = 0;
        for k in 0..R
            invariant shape_in_bounds(av(self.extents), av(idx), k as int)
            invariant offset as int == shape_offset_sum(av(self.strides), av(idx), k as int)
        {
            let i = unsafe idx[k];
            if i >= unsafe self.extents[k] {
                in_bounds_fail(av(self.extents), av(idx), k as int, R as int);
                panic("mdspan: index out of bounds");
            }
            max_off_term(av(self.extents), av(self.strides), k as int);
            arith::mul_le(i as int, self.extents[k] as int - 1, self.strides[k] as int);
            offset_le_max(av(self.extents), av(self.strides), av(idx), k as int + 1);
            max_off_nonneg(av(self.extents), av(self.strides), k as int + 1);
            offset += i * unsafe self.strides[k];
        }
        offset_le_max(av(self.extents), av(self.strides), av(idx), R as int);
        return offset;
    }

    // Offset of `idx`, or None unless every index is below its extent.
    const fn offset_checked(self: &Shape<R>, idx: [usize; R]) Option<usize>
        requires shape_valid(av(self.extents), av(self.strides))
        ensures |r| switch r {
            Some(off) => shape_in_bounds(av(self.extents), av(idx), R as int) && off as int == shape_offset_sum(
                av(self.strides),
                av(idx),
                R as int,
            ) && off as int < shape_span(av(self.extents), av(self.strides)),
            None => !shape_in_bounds(av(self.extents), av(idx), R as int),
        }
    {
        if self.is_empty() {
            assert !shape_in_bounds(av(self.extents), av(idx), R as int) by {
                if shape_in_bounds(av(self.extents), av(idx), R as int) {
                    in_bounds_non_empty(av(self.extents), av(idx), R as int);
                }
            };
            return None;
        }
        let mut offset: usize = 0;
        for k in 0..R
            invariant shape_in_bounds(av(self.extents), av(idx), k as int)
            invariant offset as int == shape_offset_sum(av(self.strides), av(idx), k as int)
        {
            let i = unsafe idx[k];
            if i >= unsafe self.extents[k] {
                in_bounds_fail(av(self.extents), av(idx), k as int, R as int);
                return None;
            }
            max_off_term(av(self.extents), av(self.strides), k as int);
            arith::mul_le(i as int, self.extents[k] as int - 1, self.strides[k] as int);
            offset_le_max(av(self.extents), av(self.strides), av(idx), k as int + 1);
            max_off_nonneg(av(self.extents), av(self.strides), k as int + 1);
            offset += i * unsafe self.strides[k];
        }
        offset_le_max(av(self.extents), av(self.strides), av(idx), R as int);
        return Some(offset);
    }

    // Offset of `idx` without bounds checks: the caller proves every index is below its extent.
    unsafe const fn offset_unchecked(self: &Shape<R>, idx: [usize; R]) usize
        requires shape_valid(av(self.extents), av(self.strides))
        panics if true
    {
        let mut offset: usize = 0;
        for k in 0..R {
            offset += idx[k] * self.strides[k];
        }
        return offset;
    }

    // C++ `[mdspan.layout.stride.cons]` uniqueness condition, over the dimensions that move the offset.
    const fn is_unique(self: &Shape<R>) bool
        panics if false
    {
        if self.is_empty() {
            return true;
        }
        for k in 0..R {
            if unsafe self.extents[k] > 1 && unsafe self.strides[k] == 0 {
                return false;
            }
        }
        let (strides, extents, n) = moving_dims(self);
        for k in 1..n {
            let (reach, overflow) = unsafe strides[k - 1].overflowing_mul(extents[k - 1]);
            if overflow || unsafe strides[k] < reach {
                return false;
            }
        }
        return true;
    }

    // A mixed-radix numbering of [0, span) by the dimensions that move the offset.
    const fn is_exhaustive(self: &Shape<R>) bool
        panics if false
    {
        if self.is_empty() {
            return true;
        }
        let (strides, extents, n) = moving_dims(self);
        let mut reach: usize = 1;
        for k in 0..n {
            if unsafe strides[k] != reach {
                return false;
            }
            let (next, overflow) = unsafe strides[k].overflowing_mul(extents[k]);
            if overflow {
                return false;
            }
            reach = next;
        }
        return true;
    }

    // `self` with dimension `d` narrowed to [lo, hi), and the offset of its first element (0 when empty).
    const fn sliced(self: &Shape<R>, d: usize, lo: usize, hi: usize) (Shape<R>, usize)
        requires shape_valid(av(self.extents), av(self.strides))
        panics if d >= R || lo > hi || hi > self.extents[d]
        ensures |r| shape_valid(av(r.0.extents), av(r.0.strides)) && r.1 as int + shape_span(
            av(r.0.extents),
            av(r.0.strides),
        ) <= shape_span(av(self.extents), av(self.strides))
    {
        if d >= R {
            panic("mdspan::slice_dim: dimension out of range");
        }
        if lo > hi || hi > unsafe self.extents[d] {
            panic("mdspan::slice_dim: range out of bounds");
        }
        let mut out = *self;
        unsafe {
            out.extents[d] = hi - lo;
        }
        if out.is_empty() {
            max_off_nonneg(av(self.extents), av(self.strides), R as int);
            return (out, 0);
        }
        non_empty_at(av(out.extents), R as int, d as int);
        sliced_match_build(
            av(self.extents),
            av(self.strides),
            av(out.extents),
            av(out.strides),
            d as int,
            lo as int,
            hi as int,
            R as int,
        );
        sliced_prod(
            av(self.extents),
            av(self.strides),
            av(out.extents),
            av(out.strides),
            d as int,
            lo as int,
            hi as int,
            R as int,
        );
        sliced_max_off(
            av(self.extents),
            av(self.strides),
            av(out.extents),
            av(out.strides),
            d as int,
            lo as int,
            hi as int,
            R as int,
        );
        max_off_term(av(self.extents), av(self.strides), d as int);
        arith::mul_le(lo as int, self.extents[d] as int - 1, self.strides[d] as int);
        return (out, lo * unsafe self.strides[d]);
    }

    // `self` without dimension `d`, at index `i` of it, and the offset of that hyperplane (0 when empty).
    const fn fixed(self: &Shape<R>, d: usize, i: usize) (Shape<{R - 1}>, usize)
        requires R >= 1 && shape_valid(av(self.extents), av(self.strides))
        panics if d >= R || i >= self.extents[d]
        ensures |r| shape_valid(av(r.0.extents), av(r.0.strides)) && r.1 as int + shape_span(
            av(r.0.extents),
            av(r.0.strides),
        ) <= shape_span(av(self.extents), av(self.strides))
    {
        if d >= R {
            panic("mdspan::fix: dimension out of range");
        }
        if i >= unsafe self.extents[d] {
            panic("mdspan::fix: index out of bounds");
        }
        let mut out = Shape::<{R - 1}> { extents: [0; R - 1], strides: [0; R - 1] };
        let mut j: usize = 0;
        for k in 0..R
            invariant j == if k <= d {
                k
            } else {
                k - 1
            }
            invariant fixed_match(
                av(self.extents),
                av(self.strides),
                av(out.extents),
                av(out.strides),
                d as int,
                k as int,
            )
        {
            if k != d {
                ghost let pe = av(out.extents);
                ghost let ps = av(out.strides);
                unsafe {
                    out.extents[j] = self.extents[k];
                    out.strides[j] = self.strides[k];
                }
                fixed_match_keep(
                    av(self.extents),
                    av(self.strides),
                    pe,
                    ps,
                    av(out.extents),
                    av(out.strides),
                    d as int,
                    j as int,
                    k as int,
                );
                j += 1;
            }
        }
        if out.is_empty() {
            max_off_nonneg(av(self.extents), av(self.strides), R as int);
            assert shape_span(av(out.extents), av(out.strides)) == 0 by {};
            return (out, 0);
        }
        assert av(out.extents).len() == R as int - 1 by {};
        fixed_prod(av(self.extents), av(self.strides), av(out.extents), av(out.strides), d as int, R as int);
        fixed_max_off(
            av(self.extents),
            av(self.strides),
            av(out.extents),
            av(out.strides),
            d as int,
            i as int,
            R as int,
        );
        max_off_term(av(self.extents), av(self.strides), d as int);
        arith::mul_le(i as int, self.extents[d] as int - 1, self.strides[d] as int);
        return (out, i * unsafe self.strides[d]);
    }

    // The required span size: 0 without elements, else the largest offset plus one. Fits `usize` by the
    // invariant.
    const fn span(self: &Shape<R>) usize
        requires shape_valid(av(self.extents), av(self.strides))
        ensures |r| r as int == shape_span(av(self.extents), av(self.strides))
    {
        if self.is_empty() {
            return 0;
        }
        let mut last: usize = 0;
        for k in 0..R
            invariant last as int == shape_max_off(av(self.extents), av(self.strides), k as int)
        {
            non_empty_at(av(self.extents), R as int, k as int);
            max_off_term(av(self.extents), av(self.strides), k as int);
            max_off_nonneg(av(self.extents), av(self.strides), k as int + 1);
            last += (unsafe self.extents[k] - 1) * unsafe self.strides[k];
        }
        return last + 1;
    }
}

extend Shape<2> {
    const fn transposed(self: &Shape<2>) Shape<2>
        ensures |r| r.extents[0] == self.extents[1] && r.extents[1] == self.extents[0]
        ensures |r| r.strides[0] == self.strides[1] && r.strides[1] == self.strides[0]
    {
        return Shape::<2> { extents: [self.extents[1], self.extents[0]], strides: [self.strides[1], self.strides[0]] };
    }
}

extend<'a, T, const R: usize> MdSpan<'a, T, R> {
    /// The `layout_right` view of `data`: the last index is contiguous. Err when the extents do not fit `data`.
    pub const fn row_major(data: []'a T, extents: [usize; R]) Result<MdSpan<'a, T, R>, MdSpanError>
        panics if false
    {
        let shape = dense_shape(extents, true)?;
        return MdSpan::<'a, T, R>::checked(data, shape);
    }

    /// The `layout_left` view of `data`: the first index is contiguous. Err when the extents do not fit `data`.
    pub const fn col_major(data: []'a T, extents: [usize; R]) Result<MdSpan<'a, T, R>, MdSpanError>
        panics if false
    {
        let shape = dense_shape(extents, false)?;
        return MdSpan::<'a, T, R>::checked(data, shape);
    }

    /// The `layout_stride` view of `data` with `strides` in elements; a stride may be 0 (broadcasting). Err
    /// when an index tuple maps outside `data` or a size overflows.
    pub const fn strided(data: []'a T, extents: [usize; R], strides: [usize; R]) Result<MdSpan<'a, T, R>, MdSpanError>
        panics if false
    {
        return MdSpan::<'a, T, R>::checked(data, Shape::<R> { extents: extents, strides: strides });
    }

    const fn checked(data: []'a T, shape: Shape<R>) Result<MdSpan<'a, T, R>, MdSpanError>
        panics if false
    {
        let span = checked_span(&shape, data.len)?;
        let view = unsafe Slice::<'a, T> { ptr: data.ptr, len: span };
        return Ok(MdSpan::<'a, T, R> { data: view, shape: shape });
    }

    lemma inv_facts2(self: &MdSpan<'a, T, R>)
        requires R == 2
        ensures self.shape.extents[0] == 0 || self.shape.extents[1] == 0 || self.shape.extents[0] as int * self.shape.extents[1] as int <= usize::MAX as int && (self.shape.extents[0] as int - 1) * self.shape.strides[0] as int + (self.shape.extents[1] as int - 1) * self.shape.strides[1] as int < usize::MAX as int
        ensures self.data.len as int == if self.shape.extents[0] > 0 && self.shape.extents[1] > 0 {
            (self.shape.extents[0] as int - 1) * self.shape.strides[0] as int + (self.shape.extents[1] as int - 1) * self.shape.strides[1] as int + 1
        } else {
            0
        }
    {
        shape2_unfold(av(self.shape.extents), av(self.shape.strides));
    }

    // The view of `shape` whose first element is at `offset`; the caller proves it is a sub-view of `self`.
    const fn sub<const N: usize>(self: &MdSpan<'a, T, R>, shape: Shape<N>, offset: usize) MdSpan<'a, T, N>
        requires shape_valid(av(shape.extents), av(shape.strides)) && offset as int + shape_span(
            av(shape.extents),
            av(shape.strides),
        ) <= self.data.len as int
        ensures |r| r.shape == shape && r.data.len as int == shape_span(av(shape.extents), av(shape.strides))
    {
        let view = unsafe Slice::<'a, T> { ptr: self.data.ptr + offset, len: shape.span() };
        return MdSpan::<'a, T, N> { data: view, shape: shape };
    }

    /// The number of dimensions, R.
    pub const fn rank(self: &MdSpan<'a, T, R>) usize
        ensures |r| r == R
    {
        return R;
    }

    /// The extent of dimension `d`. Panics: `d >= R`.
    pub const fn extent(self: &MdSpan<'a, T, R>, d: usize) usize
        panics if d >= R
        ensures |r| r == self.shape.extents[d]
    {
        return self.shape.extent(d);
    }

    /// Every extent.
    pub const fn extents(self: &MdSpan<'a, T, R>) [usize; R]
        ensures |r| r == self.shape.extents
    {
        return self.shape.extents;
    }

    /// The stride of dimension `d` in elements. Panics: `d >= R`.
    pub const fn stride(self: &MdSpan<'a, T, R>, d: usize) usize
        panics if d >= R
        ensures |r| r == self.shape.strides[d]
    {
        return self.shape.stride(d);
    }

    /// Every stride, in elements.
    pub const fn strides(self: &MdSpan<'a, T, R>) [usize; R]
        ensures |r| r == self.shape.strides
    {
        return self.shape.strides;
    }

    /// The number of index tuples: the product of the extents (1 for R = 0).
    pub const fn size(self: &MdSpan<'a, T, R>) usize
        ensures |r| r as int == if shape_non_empty(av(self.shape.extents), R as int) {
            shape_prod(av(self.shape.extents), R as int)
        } else {
            0
        }
    {
        return self.shape.size();
    }

    /// True when some extent is 0.
    pub const fn is_empty(self: &MdSpan<'a, T, R>) bool
        ensures |r| r == (self.data.len == 0)
    {
        return self.data.len == 0;
    }

    /// True only when no two index tuples map to one element (C++ `is_unique`). Exact for the layouts that
    /// meet the C++ `layout_stride` condition (the strides, sorted, each reach the previous stride times its
    /// extent), false for a zero stride over an extent above 1, and false for some unique layouts with
    /// interleaved strides, which C++ allows: an exact answer is not feasible in general.
    pub const fn is_unique(self: &MdSpan<'a, T, R>) bool
        panics if false
    {
        return self.shape.is_unique();
    }

    /// True only when every element of the required span is reached (C++ `is_exhaustive`). Exact for unique
    /// layouts; false for some overlapping layouts that cover the span.
    pub const fn is_exhaustive(self: &MdSpan<'a, T, R>) bool
        panics if false
    {
        return self.shape.is_exhaustive();
    }

    /// True: every view of this module has a stride per dimension (C++ `is_strided`).
    pub const fn is_strided(self: &MdSpan<'a, T, R>) bool
        ensures |r| r
    {
        return true;
    }

    /// True when the elements fill a slice of `size()` elements, each once: unique and exhaustive.
    pub const fn is_contiguous(self: &MdSpan<'a, T, R>) bool
        panics if false
    {
        return self.shape.is_unique() && self.shape.is_exhaustive();
    }

    /// The `size()` elements in memory order when `is_contiguous`, else None. Memory order is row-major
    /// index order only for a row-major layout.
    pub const fn as_slice(self: &MdSpan<'a, T, R>) Option<[]'a T>
        panics if false
    {
        if !self.is_contiguous() {
            return None;
        }
        return Some(self.data);
    }

    /// The element at `idx`. Panics: an index is not below its extent.
    pub const fn get(self: &MdSpan<'a, T, R>, idx: [usize; R]) &'a T
        panics if !shape_in_bounds(av(self.shape.extents), av(idx), R as int)
    {
        let offset = self.shape.offset(idx);
        return unsafe &*(self.data.ptr + offset);
    }

    /// The element at `idx`, or None when an index is not below its extent.
    pub const fn get_checked(self: &MdSpan<'a, T, R>, idx: [usize; R]) Option<&'a T>
        ensures |r| r.is_some() == shape_in_bounds(av(self.shape.extents), av(idx), R as int)
    {
        if let Some(offset) = self.shape.offset_checked(idx) {
            return Some(unsafe &*(self.data.ptr + offset));
        }
        return None;
    }

    /// The element at `idx` without bounds checks. Safety: every index is below its extent.
    pub unsafe const fn get_unchecked(self: &MdSpan<'a, T, R>, idx: [usize; R]) &'a T
        panics if true
    {
        return &*(self.data.ptr + self.shape.offset_unchecked(idx));
    }

    /// The view with dimension `d` narrowed to the indices [lo, hi), renumbered from 0; same rank, no copy (C++
    /// `submdspan` with a range). Panics: `d >= R`, `lo > hi` or `hi > extent(d)`.
    pub const fn slice_dim(self: &MdSpan<'a, T, R>, d: usize, lo: usize, hi: usize) MdSpan<'a, T, R>
        panics if d >= R || lo > hi || hi > self.shape.extents[d]
    {
        let (shape, offset) = self.shape.sliced(d, lo, hi);
        return self.sub(shape, offset);
    }

    /// The rank R - 1 view of the elements whose index in dimension `d` is `i`, no copy (C++ `submdspan` with
    /// an integer). `R = 0` is a compile error. Panics: `d >= R` or `i >= extent(d)`.
    pub const fn fix(self: &MdSpan<'a, T, R>, d: usize, i: usize) MdSpan<'a, T, {R - 1}>
        requires R >= 1
        panics if d >= R || i >= self.shape.extents[d]
    {
        let (shape, offset) = self.shape.fixed(d, i);
        return self.sub(shape, offset);
    }

    const fn init_iter_bounds(self: &MdSpan<'a, T, R>, outer: usize, front: &mut [usize; R], back: &mut [usize; R])
        requires outer <= R && self.shape.size() > 0
        ensures shape_in_bounds(av(self.shape.extents), av(*front), outer as int)
        ensures shape_in_bounds(av(self.shape.extents), av(*back), outer as int)
    {
        for k in 0..outer
            invariant shape_in_bounds(av(self.shape.extents), av(*front), k as int)
            invariant shape_in_bounds(av(self.shape.extents), av(*back), k as int)
        {
            non_empty_at(av(self.shape.extents), R as int, k as int);
            ghost let pf = av(*front);
            ghost let pb = av(*back);
            unsafe {
                front[k] = 0;
                back[k] = self.shape.extents[k] - 1;
            }
            in_bounds_keep(av(self.shape.extents), pf, av(*front), k as int);
            in_bounds_keep(av(self.shape.extents), pb, av(*back), k as int);
        }
    }

    /// The elements in row-major index order, as `&'a T`.
    pub const fn iter(self: &MdSpan<'a, T, R>) MdIter<'a, T, R>
        ensures |r| r.left == self.size()
    {
        let left = self.shape.size();
        let mut back: [usize; R] = [0; R];
        let mut front: [usize; R] = [0; R];
        let mut step: usize = 0;
        let mut run_len: usize = 1;
        let mut outer = R;
        if left > 0 {
            max_off_nonneg(av(self.shape.extents), av(self.shape.strides), R as int);
            if R > 0 {
                step = unsafe self.shape.strides[R - 1];
                while outer > 0
                    invariant outer <= R && run_len > 0 && run_len <= left
                    decreases outer
                {
                    non_empty_at(av(self.shape.extents), R as int, outer as int - 1);
                    let (e, s) = unsafe (self.shape.extents[outer - 1], self.shape.strides[outer - 1]);
                    let (reach, overflow) = step.overflowing_mul(run_len);
                    if e > 1 && (overflow || s != reach) {
                        break;
                    }
                    let (nr, ro) = run_len.overflowing_mul(e);
                    if ro || nr > left {
                        break;
                    }
                    arith::mul_pos(run_len as int, e as int);
                    run_len = nr;
                    outer -= 1;
                }
                self.init_iter_bounds(outer, &mut front, &mut back);
            }
        }
        return MdIter::<'a, T, R> {
            ptr: self.data.ptr,
            shape: self.shape,
            step: step,
            run_len: run_len,
            outer: outer,
            front: front,
            front_offset: 0,
            front_run: run_len,
            back: back,
            back_offset: if left > 0 {
                self.data.len - 1
            } else {
                0
            },
            back_run: run_len,
            left: left,
        };
    }
}

extend<'a, T> MdSpan<'a, T, 2> {
    /// The 2-D view with the two dimensions swapped: `t.get([j, i])` is `get([i, j])`. No copy.
    pub const fn transpose(self: &MdSpan<'a, T, 2>) MdSpan<'a, T, 2>
        ensures |r| r.shape.extents[0] == self.shape.extents[1] && r.shape.extents[1] == self.shape.extents[0]
    {
        self.inv_facts2();
        let s = self.shape.transposed();
        shape2_unfold(av(s.extents), av(s.strides));
        return MdSpan::<'a, T, 2> { data: self.data, shape: s };
    }
}

extend<'a, T, const R: usize> MdSpanMut<'a, T, R> {
    /// The `layout_right` view of `data`: the last index is contiguous. Err when the extents do not fit `data`.
    pub const fn row_major(data: []'a mut T, extents: [usize; R]) Result<MdSpanMut<'a, T, R>, MdSpanError>
        panics if false
    {
        let shape = dense_shape(extents, true)?;
        return MdSpanMut::<'a, T, R>::checked(data, shape);
    }

    /// The `layout_left` view of `data`: the first index is contiguous. Err when the extents do not fit `data`.
    pub const fn col_major(data: []'a mut T, extents: [usize; R]) Result<MdSpanMut<'a, T, R>, MdSpanError>
        panics if false
    {
        let shape = dense_shape(extents, false)?;
        return MdSpanMut::<'a, T, R>::checked(data, shape);
    }

    /// The `layout_stride` view of `data` with `strides` in elements; a stride may be 0, and then index tuples
    /// that differ only in that dimension write one element. Err when an index tuple maps outside `data` or a
    /// size overflows.
    pub const fn strided(data: []'a mut T, extents: [usize; R], strides: [usize; R]) Result<
        MdSpanMut<'a, T, R>,
        MdSpanError
    >
        panics if false
    {
        return MdSpanMut::<'a, T, R>::checked(data, Shape::<R> { extents: extents, strides: strides });
    }

    const fn checked(data: []'a mut T, shape: Shape<R>) Result<MdSpanMut<'a, T, R>, MdSpanError>
        panics if false
    {
        let span = checked_span(&shape, data.len)?;
        let view = unsafe SliceMut::<'a, T> { ptr: data.ptr, len: span };
        return Ok(MdSpanMut::<'a, T, R> { data: view, shape: shape });
    }

    // The view of `shape` whose first element is at `offset`; the caller proves it is a sub-view of `self`.
    const fn sub<'s, const N: usize>(self: &'s mut MdSpanMut<'a, T, R>, shape: Shape<N>, offset: usize) MdSpanMut<
        's,
        T,
        N
    >
        requires shape_valid(av(shape.extents), av(shape.strides)) && offset as int + shape_span(
            av(shape.extents),
            av(shape.strides),
        ) <= self.data.len as int
        ensures |r| r.shape == shape && r.data.len as int == shape_span(av(shape.extents), av(shape.strides))
    {
        let view = unsafe SliceMut::<'s, T> { ptr: self.data.ptr + offset, len: shape.span() };
        return MdSpanMut::<'s, T, N> { data: view, shape: shape };
    }

    /// The number of dimensions, R.
    pub const fn rank(self: &MdSpanMut<'a, T, R>) usize
        ensures |r| r == R
    {
        return R;
    }

    /// The extent of dimension `d`. Panics: `d >= R`.
    pub const fn extent(self: &MdSpanMut<'a, T, R>, d: usize) usize
        panics if d >= R
        ensures |r| r == self.shape.extents[d]
    {
        return self.shape.extent(d);
    }

    /// Every extent.
    pub const fn extents(self: &MdSpanMut<'a, T, R>) [usize; R]
        ensures |r| r == self.shape.extents
    {
        return self.shape.extents;
    }

    /// The stride of dimension `d` in elements. Panics: `d >= R`.
    pub const fn stride(self: &MdSpanMut<'a, T, R>, d: usize) usize
        panics if d >= R
        ensures |r| r == self.shape.strides[d]
    {
        return self.shape.stride(d);
    }

    /// Every stride, in elements.
    pub const fn strides(self: &MdSpanMut<'a, T, R>) [usize; R]
        ensures |r| r == self.shape.strides
    {
        return self.shape.strides;
    }

    /// The number of index tuples: the product of the extents (1 for R = 0).
    pub const fn size(self: &MdSpanMut<'a, T, R>) usize
        ensures |r| r as int == if shape_non_empty(av(self.shape.extents), R as int) {
            shape_prod(av(self.shape.extents), R as int)
        } else {
            0
        }
    {
        return self.shape.size();
    }

    /// True when some extent is 0.
    pub const fn is_empty(self: &MdSpanMut<'a, T, R>) bool
        ensures |r| r == (self.data.len == 0)
    {
        return self.data.len == 0;
    }

    /// The read-only view of the same elements; `self` cannot write while it lives. The layout queries,
    /// `get_checked`, `get_unchecked`, `as_slice` and iteration are there.
    pub const fn as_view<'s>(self: &'s MdSpanMut<'a, T, R>) MdSpan<'s, T, R>
        ensures |r| r.shape == self.shape && r.data.len == self.data.len
    {
        let view = unsafe Slice::<'s, T> { ptr: self.data.ptr, len: self.data.len };
        return MdSpan::<'s, T, R> { data: view, shape: self.shape };
    }

    /// The elements in memory order when the view is contiguous (see `MdSpan::is_contiguous`), else None.
    pub const fn as_mut_slice<'s>(self: &'s mut MdSpanMut<'a, T, R>) Option<[]'s mut T>
        panics if false
    {
        if !(self.shape.is_unique() && self.shape.is_exhaustive()) {
            return None;
        }
        return Some(unsafe SliceMut::<'s, T> { ptr: self.data.ptr, len: self.data.len });
    }

    /// The element at `idx`. Panics: an index is not below its extent.
    pub const fn get(self: &MdSpanMut<'a, T, R>, idx: [usize; R]) &T
        panics if !shape_in_bounds(av(self.shape.extents), av(idx), R as int)
    {
        let offset = self.shape.offset(idx);
        return &unsafe self.data.ptr[offset];
    }

    /// The element at `idx`, writable. Panics: an index is not below its extent.
    pub const fn get_mut(self: &mut MdSpanMut<'a, T, R>, idx: [usize; R]) &mut T
        panics if !shape_in_bounds(av(self.shape.extents), av(idx), R as int)
    {
        let offset = self.shape.offset(idx);
        return &mut unsafe self.data.ptr[offset];
    }

    /// The element at `idx`, writable, or None when an index is not below its extent.
    pub const fn get_checked_mut(self: &mut MdSpanMut<'a, T, R>, idx: [usize; R]) Option<&mut T>
        ensures |r| r.is_some() == shape_in_bounds(av(self.shape.extents), av(idx), R as int)
    {
        if let Some(offset) = self.shape.offset_checked(idx) {
            return Some(&mut unsafe self.data.ptr[offset]);
        }
        return None;
    }

    /// The element at `idx`, writable, without bounds checks. Safety: every index is below its extent.
    pub unsafe const fn get_unchecked_mut(self: &mut MdSpanMut<'a, T, R>, idx: [usize; R]) &mut T
        panics if true
    {
        return &mut self.data.ptr[self.shape.offset_unchecked(idx)];
    }

    /// Store `value` at `idx`, freeing the element it replaces. Panics: an index is not below its extent.
    pub const fn set(self: &mut MdSpanMut<'a, T, R>, idx: [usize; R], value: T)
        panics if !shape_in_bounds(av(self.shape.extents), av(idx), R as int)
    {
        let offset = self.shape.offset(idx);
        self.data[offset] = value;
    }

    /// The writable view with dimension `d` narrowed to [lo, hi), renumbered from 0; it reborrows `self`.
    /// Panics: `d >= R`, `lo > hi` or `hi > extent(d)`.
    pub const fn slice_dim(self: &mut MdSpanMut<'a, T, R>, d: usize, lo: usize, hi: usize) MdSpanMut<T, R>
        panics if d >= R || lo > hi || hi > self.shape.extents[d]
    {
        let (shape, offset) = self.shape.sliced(d, lo, hi);
        return self.sub(shape, offset);
    }

    lemma inv_facts2(self: &MdSpanMut<'a, T, R>)
        requires R == 2
        ensures self.shape.extents[0] == 0 || self.shape.extents[1] == 0 || self.shape.extents[0] as int * self.shape.extents[1] as int <= usize::MAX as int && (self.shape.extents[0] as int - 1) * self.shape.strides[0] as int + (self.shape.extents[1] as int - 1) * self.shape.strides[1] as int < usize::MAX as int
        ensures self.data.len as int == if self.shape.extents[0] > 0 && self.shape.extents[1] > 0 {
            (self.shape.extents[0] as int - 1) * self.shape.strides[0] as int + (self.shape.extents[1] as int - 1) * self.shape.strides[1] as int + 1
        } else {
            0
        }
    {
        shape2_unfold(av(self.shape.extents), av(self.shape.strides));
    }

    /// The writable rank R - 1 view of the elements whose index in dimension `d` is `i`; it reborrows `self`.
    /// `R = 0` is a compile error. Panics: `d >= R` or `i >= extent(d)`.
    pub const fn fix(self: &mut MdSpanMut<'a, T, R>, d: usize, i: usize) MdSpanMut<T, {R - 1}>
        requires R >= 1
        panics if d >= R || i >= self.shape.extents[d]
    {
        let (shape, offset) = self.shape.fixed(d, i);
        return self.sub(shape, offset);
    }
}

extend<'a, T> MdSpanMut<'a, T, 2> {
    /// The writable 2-D view with the two dimensions swapped; it reborrows `self`. No copy.
    pub const fn transpose(self: &mut MdSpanMut<'a, T, 2>) MdSpanMut<T, 2>
        ensures |r| r.shape.extents[0] == self.shape.extents[1] && r.shape.extents[1] == self.shape.extents[0]
    {
        self.inv_facts2();
        let shape = self.shape.transposed();
        shape2_unfold(av(shape.extents), av(shape.strides));
        return self.sub(shape, 0);
    }
}

extend<'a, T, const R: usize> MdIter<'a, T, R> as Iterator<&'a T> {
    pub fn next(self: &mut MdIter<'a, T, R>) Option<&'a T>
        ensures |r| r.is_some() == old(self.left) > 0
        ensures self.left as int == if old(self.left) > 0 {
            old(self.left) as int - 1
        } else {
            0
        }
    {
        if self.left == 0 {
            return None;
        }
        self.left -= 1;
        if unlikely(self.front_run == 0) {
            // Step the outer digits to the next run; `left > 0` proves it exists.
            let mut offset = self.front_offset.wrapping_sub(self.run_len.wrapping_mul(self.step));
            let mut d = self.outer;
            while d > 0
                invariant d <= self.outer && shape_in_bounds(av(self.shape.extents), av(self.front), self.outer as int)
                decreases d
            {
                d -= 1;
                in_bounds_at(av(self.shape.extents), av(self.front), self.outer as int, d as int);
                let (i, e, s) = unsafe (self.front[d], self.shape.extents[d], self.shape.strides[d]);
                ghost let prev = av(self.front);
                if i + 1 < e {
                    unsafe {
                        self.front[d] = i + 1;
                    }
                    in_bounds_set(av(self.shape.extents), prev, av(self.front), d as int, self.outer as int);
                    offset = offset.wrapping_add(s);
                    break;
                }
                offset = offset.wrapping_sub(i.wrapping_mul(s));
                unsafe {
                    self.front[d] = 0;
                }
                in_bounds_set(av(self.shape.extents), prev, av(self.front), d as int, self.outer as int);
            }
            self.front_offset = offset;
            self.front_run = self.run_len;
        }
        self.front_run -= 1;
        let element = unsafe &*(self.ptr + self.front_offset);
        self.front_offset = self.front_offset.wrapping_add(self.step);
        return Some(element);
    }

    pub fn size_hint(self: &MdIter<'a, T, R>) (usize, Option<usize>)
        ensures |r| r.0 == self.left && r.1 == Some(self.left)
    {
        return (self.left, Option::<usize>::Some(self.left));
    }
}

extend<'a, T, const R: usize> MdIter<'a, T, R> as DoubleEndedIterator<&'a T> {
    pub fn next_back(self: &mut MdIter<'a, T, R>) Option<&'a T>
        ensures |r| r.is_some() == old(self.left) > 0
        ensures self.left as int == if old(self.left) > 0 {
            old(self.left) as int - 1
        } else {
            0
        }
    {
        if self.left == 0 {
            return None;
        }
        self.left -= 1;
        if unlikely(self.back_run == 0) {
            // Step the outer digits to the previous run; `left > 0` proves it exists.
            let mut offset = self.back_offset.wrapping_add(self.run_len.wrapping_mul(self.step));
            let mut d = self.outer;
            while d > 0
                invariant d <= self.outer && shape_in_bounds(av(self.shape.extents), av(self.back), self.outer as int)
                decreases d
            {
                d -= 1;
                in_bounds_at(av(self.shape.extents), av(self.back), self.outer as int, d as int);
                let (i, e, s) = unsafe (self.back[d], self.shape.extents[d], self.shape.strides[d]);
                ghost let prev = av(self.back);
                if i > 0 {
                    unsafe {
                        self.back[d] = i - 1;
                    }
                    in_bounds_set(av(self.shape.extents), prev, av(self.back), d as int, self.outer as int);
                    offset = offset.wrapping_sub(s);
                    break;
                }
                offset = offset.wrapping_add((e - 1).wrapping_mul(s));
                unsafe {
                    self.back[d] = e - 1;
                }
                in_bounds_set(av(self.shape.extents), prev, av(self.back), d as int, self.outer as int);
            }
            self.back_offset = offset;
            self.back_run = self.run_len;
        }
        self.back_run -= 1;
        let element = unsafe &*(self.ptr + self.back_offset);
        self.back_offset = self.back_offset.wrapping_sub(self.step);
        return Some(element);
    }
}

unsafe extend<'a, T: Sync, const R: usize> MdSpan<'a, T, R> as Send {}

unsafe extend<'a, T: Sync, const R: usize> MdSpan<'a, T, R> as Sync {}

unsafe extend<'a, T: Send, const R: usize> MdSpanMut<'a, T, R> as Send {}

unsafe extend<'a, T: Sync, const R: usize> MdSpanMut<'a, T, R> as Sync {}

unsafe extend<'a, T: Sync, const R: usize> MdIter<'a, T, R> as Send {}

unsafe extend<'a, T: Sync, const R: usize> MdIter<'a, T, R> as Sync {}

// Appends dimension `d` and the ones after it of the elements from `offset` as nested lists.
fn fmt_dim<T: Format>(out: &mut String, ptr: *const T, shape: []usize, strides: []usize, d: usize, offset: usize)
    requires d <= shape.len && shape.len == strides.len
    panics if true
    decreases shape.len - d
{
    if d == shape.len {
        let s = unsafe ptr[offset].fmt();
        out.push_string(&s);
        return;
    }
    out.push_str("[");
    for i in 0..shape[d] {
        if i > 0 {
            out.push_str(", ");
        }
        fmt_dim(out, ptr, shape, strides, d + 1, offset + i * strides[d]);
    }
    out.push_str("]");
}

extend<'a, T: Format, const R: usize> MdSpan<'a, T, R> as Format {
    /// Nested lists in row-major index order, one level per dimension: `[[1, 2, 3], [4, 5, 6]]` for extents
    /// [2, 3]; the element alone for R = 0.
    pub fn fmt(self: &MdSpan<'a, T, R>) String {
        let mut out = String::new();
        // An empty view may hold any strides; with zero strides the walk computes no offset.
        let strides: [usize; R] = if self.data.len == 0 {
            [0; R]
        } else {
            self.shape.strides
        };
        fmt_dim(&mut out, self.data.ptr, self.shape.extents, strides, 0, 0);
        return out;
    }
}

extend<'a, T: Format, const R: usize> MdSpanMut<'a, T, R> as Format {
    /// The `MdSpan` form of the same elements.
    pub fn fmt(self: &MdSpanMut<'a, T, R>) String {
        return self.as_view().fmt();
    }
}
