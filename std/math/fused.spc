// Fused multiply-add vector norms, fused matrix multiplication, and heap-allocated `LargeVec`/`LargeMat`.
// Sum-of-squares norms (`length2_fused`, `length_fused`, `distance2_fused`, `distance_fused`, `normalize_fused`)
// accumulate squares via `fma` in index order; results may differ in ULPs from unfused counterparts.
// `LargeVec` and `LargeMat` provide run-time sized column-major storage using SIMD/matrix kernels on `f32`/`f64`.

import std::float as sf;
import std::int as si;
import std::math::scalar as *;
import std::math::vec as *;
import std::math::mat as *;
import std::simd;
import std::simd::matrix;

/// Computes the squared Euclidean length of `v` by accumulating squares with `fma` in index order.
pub fn length2_fused<T: Float, const N: usize>(v: Vec<T, N>) T {
    static_assert(N >= 1, "length2_fused of an empty vector");
    let mut s = v.e[0] * v.e[0];
    for i in 1..N {
        s = v.e[i].fma(v.e[i], s);
    }
    return s;
}

/// Computes `sqrt(length2_fused(v))`.
pub fn length_fused<T: Float, const N: usize>(v: Vec<T, N>) T {
    return length2_fused(v).sqrt();
}

/// Computes `length2_fused(p1 - p0)`.
pub fn distance2_fused<T: Float, const N: usize>(p0: Vec<T, N>, p1: Vec<T, N>) T {
    return length2_fused(p1 - p0);
}

/// Computes `length_fused(p1 - p0)`.
pub fn distance_fused<T: Float, const N: usize>(p0: Vec<T, N>, p1: Vec<T, N>) T {
    return length_fused(p1 - p0);
}

/// Scales `v` to unit length via `v * (1 / length_fused(v))` (zero vector yields NaN components).
pub fn normalize_fused<T: Float, const N: usize>(v: Vec<T, N>) Vec<T, N> {
    return v * (T::one() / length_fused(v));
}

/// Element kernel dispatch for [`LargeVec`] and [`LargeMat`] across all `Scalar` types.
///
/// `f32` and `f64` dispatch to SIMD/matrix kernels; other scalar types run matching scalar loops.
pub interface LargeElem: Scalar {
    /// Computes the dot product of equal-length slices `a` and `b`.
    fn dot_of(a: []Self, b: []Self) Self;
    /// Computes column-major `c = a * b` for dimensions `m x k` and `k x n`.
    fn product_of(c: []mut Self, a: []Self, b: []Self, m: usize, k: usize, n: usize);
    /// Computes `y[i] = a * x[i] + y[i]` in place for equal-length slices.
    fn axpy_of(y: []mut Self, a: Self, x: []Self);
    /// Computes `dst[i] = a[i] + b[i]` for equal-length slices.
    fn add_of(dst: []mut Self, a: []Self, b: []Self) {
        for i in 0..dst.len() {
            dst[i] = a[i] + b[i];
        }
    }
    /// Computes `dst[i] = a[i] - b[i]` for equal-length slices.
    fn sub_of(dst: []mut Self, a: []Self, b: []Self) {
        for i in 0..dst.len() {
            dst[i] = a[i] - b[i];
        }
    }
    /// Computes `dst[i] = a[i] * s` for equal-length slices.
    fn mul_scalar_of(dst: []mut Self, a: []Self, s: Self) {
        for i in 0..dst.len() {
            dst[i] = a[i] * s;
        }
    }
    /// Transposes column-major `rows x cols` slice `src` into column-major `cols x rows` slice `dst`.
    fn transpose_of(dst: []mut Self, src: []Self, rows: usize, cols: usize) {
        let blk: usize = 32;
        let mut j0: usize = 0;
        while j0 < cols {
            let je = if cols - j0 < blk {
                cols
            } else {
                j0 + blk
            };
            let mut i0: usize = 0;
            while i0 < rows {
                let ie = if rows - i0 < blk {
                    rows
                } else {
                    i0 + blk
                };
                for j in j0..je {
                    let srow = j * rows;
                    for i in i0..ie {
                        dst[i * cols + j] = src[srow + i];
                    }
                }
                i0 = ie;
            }
            j0 = je;
        }
    }
}

interface MatKernel: Float + SimdFloat {
    fn mat_mul(c: []mut Self, a: []Self, b: []Self, m: usize, k: usize, n: usize);
}

extend f32 as MatKernel {
    pub fn mat_mul(c: []mut f32, a: []f32, b: []f32, m: usize, k: usize, n: usize) {
        matrix::mul_f32(c, a, b, m, k, n);
    }
}

extend f64 as MatKernel {
    pub fn mat_mul(c: []mut f64, a: []f64, b: []f64, m: usize, k: usize, n: usize) {
        matrix::mul_f64(c, a, b, m, k, n);
    }
}

fn dot_lanes<T: MatKernel>(a: []T, b: []T) T {
    let n = a.len();
    let nv = n - n % 16;
    let zero = Simd::<T, 8>::splat(T::zero());
    let mut lo = zero;
    let mut hi = zero;
    let mut i: usize = 0;
    while i < nv {
        lo = simd::load::<T, 8>(a, i).fma(simd::load::<T, 8>(b, i), lo);
        hi = simd::load::<T, 8>(a, i + 8).fma(simd::load::<T, 8>(b, i + 8), hi);
        i += 16;
    }
    if nv < n {
        lo = simd::load_or::<T, 8>(a, nv, zero).fma(simd::load_or::<T, 8>(b, nv, zero), lo);
        hi = simd::load_or::<T, 8>(a, nv + 8, zero).fma(simd::load_or::<T, 8>(b, nv + 8, zero), hi);
    }
    return simd::reduce_add_tree(lo + hi);
}

@noinline
unsafe fn gemv_strip_lanes<T: MatKernel, const W: usize>(
    c: *mut T,
    a: *const T,
    b: *const T,
    m: usize,
    k: usize,
    i0: usize,
    ie: usize,
) {
    let iv = ie - (ie - i0) % W;
    let z = Simd::<T, W>::splat(T::zero());
    let mut i = i0;
    while i < iv {
        simd::store_unaligned::<T, W>(c + i, z);
        i += W;
    }
    while i < ie {
        *(c + i) = T::zero();
        i += 1;
    }
    let mut p: usize = 0;
    let mut a0 = a + i0;
    while p + 4 <= k {
        let a1 = a0 + m;
        let a2 = a1 + m;
        let a3 = a2 + m;
        let b0 = *(b + p);
        let b1 = *(b + p + 1);
        let b2 = *(b + p + 2);
        let b3 = *(b + p + 3);
        let v0 = Simd::<T, W>::splat(b0);
        let v1 = Simd::<T, W>::splat(b1);
        let v2 = Simd::<T, W>::splat(b2);
        let v3 = Simd::<T, W>::splat(b3);
        let mut off: usize = 0;
        let mut ii = i0;
        while ii < iv {
            let mut acc = simd::load_unaligned::<T, W>(c + ii);
            acc = simd::load_unaligned::<T, W>(a0 + off).fma(v0, acc);
            acc = simd::load_unaligned::<T, W>(a1 + off).fma(v1, acc);
            acc = simd::load_unaligned::<T, W>(a2 + off).fma(v2, acc);
            acc = simd::load_unaligned::<T, W>(a3 + off).fma(v3, acc);
            simd::store_unaligned::<T, W>(c + ii, acc);
            off += W;
            ii += W;
        }
        while ii < ie {
            let mut acc = *(c + ii);
            acc = (*(a0 + off)).fma(b0, acc);
            acc = (*(a1 + off)).fma(b1, acc);
            acc = (*(a2 + off)).fma(b2, acc);
            acc = (*(a3 + off)).fma(b3, acc);
            *(c + ii) = acc;
            off += 1;
            ii += 1;
        }
        a0 = a3 + m;
        p += 4;
    }
    while p < k {
        let b0 = *(b + p);
        let v0 = Simd::<T, W>::splat(b0);
        let mut off: usize = 0;
        let mut ii = i0;
        while ii < iv {
            let acc = simd::load_unaligned::<T, W>(a0 + off).fma(v0, simd::load_unaligned::<T, W>(c + ii));
            simd::store_unaligned::<T, W>(c + ii, acc);
            off += W;
            ii += W;
        }
        while ii < ie {
            *(c + ii) = (*(a0 + off)).fma(b0, *(c + ii));
            off += 1;
            ii += 1;
        }
        a0 = a0 + m;
        p += 1;
    }
}

fn product_lanes<T: MatKernel, const W: usize>(c: []mut T, a: []T, b: []T, m: usize, k: usize, n: usize) {
    let lanes = if n == 1 {
        m < 64 || m * k > 1048576
    } else {
        m * k * n <= 1024
    };
    if !lanes {
        T::mat_mul(c, b, a, n, k, m);
        return;
    }
    if m == 0 || n == 0 {
        return;
    }
    if k == 0 {
        for idx in 0..m * n {
            c[idx] = T::zero();
        }
        return;
    }
    let strip: usize = 8192 / sizeof(T);
    for j in 0..n {
        let mut i0: usize = 0;
        while i0 < m {
            let ie = if m - i0 < strip {
                m
            } else {
                i0 + strip
            };
            unsafe gemv_strip_lanes::<T, W>(c.as_mut_ptr() + j * m, a.as_ptr(), b.as_ptr() + j * k, m, k, i0, ie);
            i0 = ie;
        }
    }
}

fn axpy_lanes<T: MatKernel, const W: usize>(y: []mut T, a: T, x: []T) {
    let n = y.len();
    let nv = n - n % W;
    let av = Simd::<T, W>::splat(a);
    let yp = y.as_mut_ptr();
    let xp = x.as_ptr();
    let mut i: usize = 0;
    while i < nv {
        unsafe simd::store_unaligned::<T, W>(
            yp + i,
            av.fma(simd::load_unaligned::<T, W>(xp + i), simd::load_unaligned::<T, W>(yp + i)),
        );
        i += W;
    }
    while i < n {
        y[i] = a.fma(x[i], y[i]);
        i += 1;
    }
}

const fn add_lanes<T: MatKernel, const W: usize>(dst: []mut T, a: []T, b: []T) {
    let n = dst.len();
    let nv = n - n % W;
    let dp = dst.as_mut_ptr();
    let ap = a.as_ptr();
    let bp = b.as_ptr();
    let mut i: usize = 0;
    while i < nv {
        unsafe simd::store_unaligned::<T, W>(
            dp + i,
            simd::load_unaligned::<T, W>(ap + i) + simd::load_unaligned::<T, W>(bp + i),
        );
        i += W;
    }
    while i < n {
        dst[i] = a[i] + b[i];
        i += 1;
    }
}

const fn sub_lanes<T: MatKernel, const W: usize>(dst: []mut T, a: []T, b: []T) {
    let n = dst.len();
    let nv = n - n % W;
    let dp = dst.as_mut_ptr();
    let ap = a.as_ptr();
    let bp = b.as_ptr();
    let mut i: usize = 0;
    while i < nv {
        unsafe simd::store_unaligned::<T, W>(
            dp + i,
            simd::load_unaligned::<T, W>(ap + i) - simd::load_unaligned::<T, W>(bp + i),
        );
        i += W;
    }
    while i < n {
        dst[i] = a[i] - b[i];
        i += 1;
    }
}

const fn mul_scalar_lanes<T: MatKernel, const W: usize>(dst: []mut T, a: []T, s: T) {
    let n = dst.len();
    let nv = n - n % W;
    let sv = Simd::<T, W>::splat(s);
    let dp = dst.as_mut_ptr();
    let ap = a.as_ptr();
    let mut i: usize = 0;
    while i < nv {
        unsafe simd::store_unaligned::<T, W>(dp + i, simd::load_unaligned::<T, W>(ap + i) * sv);
        i += W;
    }
    while i < n {
        dst[i] = a[i] * s;
        i += 1;
    }
}

@noinline
unsafe const fn transpose_f64_simd(dst: *mut f64, src: *const f64, rows: usize, cols: usize) {
    let blk: usize = 32;
    let mut j0: usize = 0;
    while j0 < cols {
        let je = if cols - j0 < blk {
            cols
        } else {
            j0 + blk
        };
        let jv = je - (je - j0) % 2;
        let mut i0: usize = 0;
        while i0 < rows {
            let ie = if rows - i0 < blk {
                rows
            } else {
                i0 + blk
            };
            let iv = ie - (ie - i0) % 2;
            let mut j = j0;
            while j < jv {
                let s0 = src + j * rows;
                let s1 = s0 + rows;
                let mut i = i0;
                while i < iv {
                    let r0 = simd::load_unaligned::<f64, 2>(s0 + i);
                    let r1 = simd::load_unaligned::<f64, 2>(s1 + i);
                    let (c0, c1) = simd::zip(r0, r1);
                    let d0 = dst + i * cols + j;
                    simd::store_unaligned::<f64, 2>(d0, c0);
                    simd::store_unaligned::<f64, 2>(d0 + cols, c1);
                    i += 2;
                }
                while i < ie {
                    let dp = dst + i * cols + j;
                    *dp = *(s0 + i);
                    *(dp + 1) = *(s1 + i);
                    i += 1;
                }
                j += 2;
            }
            while j < je {
                let sp = src + j * rows;
                let mut i = i0;
                while i < ie {
                    *(dst + i * cols + j) = *(sp + i);
                    i += 1;
                }
                j += 1;
            }
            i0 = ie;
        }
        j0 = je;
    }
}

extend f32 as LargeElem {
    pub fn dot_of(a: []f32, b: []f32) f32 {
        return dot_lanes(a, b);
    }
    pub fn product_of(c: []mut f32, a: []f32, b: []f32, m: usize, k: usize, n: usize) {
        product_lanes::<f32, 16>(c, a, b, m, k, n);
    }
    pub fn axpy_of(y: []mut f32, a: f32, x: []f32) {
        axpy_lanes::<f32, 16>(y, a, x);
    }
    pub fn add_of(dst: []mut f32, a: []f32, b: []f32) {
        add_lanes::<f32, 16>(dst, a, b);
    }
    pub fn sub_of(dst: []mut f32, a: []f32, b: []f32) {
        sub_lanes::<f32, 16>(dst, a, b);
    }
    pub fn mul_scalar_of(dst: []mut f32, a: []f32, s: f32) {
        mul_scalar_lanes::<f32, 16>(dst, a, s);
    }
    pub fn transpose_of(dst: []mut f32, src: []f32, rows: usize, cols: usize) {
        matrix::transpose_f32(dst, src, cols, rows);
    }
}

extend f64 as LargeElem {
    pub fn dot_of(a: []f64, b: []f64) f64 {
        return dot_lanes(a, b);
    }
    pub fn product_of(c: []mut f64, a: []f64, b: []f64, m: usize, k: usize, n: usize) {
        product_lanes::<f64, 8>(c, a, b, m, k, n);
    }
    pub fn axpy_of(y: []mut f64, a: f64, x: []f64) {
        axpy_lanes::<f64, 8>(y, a, x);
    }
    pub fn add_of(dst: []mut f64, a: []f64, b: []f64) {
        add_lanes::<f64, 8>(dst, a, b);
    }
    pub fn sub_of(dst: []mut f64, a: []f64, b: []f64) {
        sub_lanes::<f64, 8>(dst, a, b);
    }
    pub fn mul_scalar_of(dst: []mut f64, a: []f64, s: f64) {
        mul_scalar_lanes::<f64, 8>(dst, a, s);
    }
    pub fn transpose_of(dst: []mut f64, src: []f64, rows: usize, cols: usize) {
        unsafe transpose_f64_simd(dst.as_mut_ptr(), src.as_ptr(), rows, cols);
    }
}

fn dot_fused<T: Float>(a: []T, b: []T) T {
    let mut acc: [T; 16] = [T::zero(); 16];
    for i in 0..a.len() {
        acc[i % 16] = a[i].fma(b[i], acc[i % 16]);
    }
    let mut w: usize = 8;
    while w >= 1 {
        for j in 0..w {
            acc[j] = acc[j] + acc[j + w];
        }
        w /= 2;
    }
    return acc[0];
}

fn product_fused<T: Float>(c: []mut T, a: []T, b: []T, m: usize, k: usize, n: usize) {
    for j in 0..n {
        for i in 0..m {
            let mut s = T::zero();
            for p in 0..k {
                s = a[p * m + i].fma(b[j * k + p], s);
            }
            c[j * m + i] = s;
        }
    }
}

fn axpy_fused<T: Float>(y: []mut T, a: T, x: []T) {
    for i in 0..y.len() {
        y[i] = a.fma(x[i], y[i]);
    }
}

extend<const E: usize, const F: usize, const FAM: sf::FloatFamily> sf::Float<E, F, FAM> as LargeElem {
    pub fn dot_of(a: []sf::Float<E, F, FAM>, b: []sf::Float<E, F, FAM>) sf::Float<E, F, FAM> {
        return dot_fused(a, b);
    }
    pub fn product_of(
        c: []mut sf::Float<E, F, FAM>,
        a: []sf::Float<E, F, FAM>,
        b: []sf::Float<E, F, FAM>,
        m: usize,
        k: usize,
        n: usize,
    ) {
        product_fused(c, a, b, m, k, n);
    }
    pub fn axpy_of(y: []mut sf::Float<E, F, FAM>, a: sf::Float<E, F, FAM>, x: []sf::Float<E, F, FAM>) {
        axpy_fused(y, a, x);
    }
}

fn dot_int<T: Scalar>(a: []T, b: []T) T {
    let mut s = T::zero();
    for i in 0..a.len() {
        s = s + a[i] * b[i];
    }
    return s;
}

fn product_int<T: Scalar>(c: []mut T, a: []T, b: []T, m: usize, k: usize, n: usize) {
    for j in 0..n {
        for i in 0..m {
            let mut s = T::zero();
            for p in 0..k {
                s = s + a[p * m + i] * b[j * k + p];
            }
            c[j * m + i] = s;
        }
    }
}

const fn axpy_int<T: Scalar>(y: []mut T, a: T, x: []T) {
    for i in 0..y.len() {
        y[i] = a * x[i] + y[i];
    }
}

extend i8 as LargeElem {
    pub fn dot_of(a: []i8, b: []i8) i8 {
        return dot_int(a, b);
    }
    pub fn product_of(c: []mut i8, a: []i8, b: []i8, m: usize, k: usize, n: usize) {
        product_int(c, a, b, m, k, n);
    }
    pub fn axpy_of(y: []mut i8, a: i8, x: []i8) {
        axpy_int(y, a, x);
    }
}

extend i16 as LargeElem {
    pub fn dot_of(a: []i16, b: []i16) i16 {
        return dot_int(a, b);
    }
    pub fn product_of(c: []mut i16, a: []i16, b: []i16, m: usize, k: usize, n: usize) {
        product_int(c, a, b, m, k, n);
    }
    pub fn axpy_of(y: []mut i16, a: i16, x: []i16) {
        axpy_int(y, a, x);
    }
}

extend i32 as LargeElem {
    pub fn dot_of(a: []i32, b: []i32) i32 {
        return dot_int(a, b);
    }
    pub fn product_of(c: []mut i32, a: []i32, b: []i32, m: usize, k: usize, n: usize) {
        product_int(c, a, b, m, k, n);
    }
    pub fn axpy_of(y: []mut i32, a: i32, x: []i32) {
        axpy_int(y, a, x);
    }
}

extend i64 as LargeElem {
    pub fn dot_of(a: []i64, b: []i64) i64 {
        return dot_int(a, b);
    }
    pub fn product_of(c: []mut i64, a: []i64, b: []i64, m: usize, k: usize, n: usize) {
        product_int(c, a, b, m, k, n);
    }
    pub fn axpy_of(y: []mut i64, a: i64, x: []i64) {
        axpy_int(y, a, x);
    }
}

extend u8 as LargeElem {
    pub fn dot_of(a: []u8, b: []u8) u8 {
        return dot_int(a, b);
    }
    pub fn product_of(c: []mut u8, a: []u8, b: []u8, m: usize, k: usize, n: usize) {
        product_int(c, a, b, m, k, n);
    }
    pub fn axpy_of(y: []mut u8, a: u8, x: []u8) {
        axpy_int(y, a, x);
    }
}

extend u16 as LargeElem {
    pub fn dot_of(a: []u16, b: []u16) u16 {
        return dot_int(a, b);
    }
    pub fn product_of(c: []mut u16, a: []u16, b: []u16, m: usize, k: usize, n: usize) {
        product_int(c, a, b, m, k, n);
    }
    pub fn axpy_of(y: []mut u16, a: u16, x: []u16) {
        axpy_int(y, a, x);
    }
}

extend u32 as LargeElem {
    pub fn dot_of(a: []u32, b: []u32) u32 {
        return dot_int(a, b);
    }
    pub fn product_of(c: []mut u32, a: []u32, b: []u32, m: usize, k: usize, n: usize) {
        product_int(c, a, b, m, k, n);
    }
    pub fn axpy_of(y: []mut u32, a: u32, x: []u32) {
        axpy_int(y, a, x);
    }
}

extend u64 as LargeElem {
    pub fn dot_of(a: []u64, b: []u64) u64 {
        return dot_int(a, b);
    }
    pub fn product_of(c: []mut u64, a: []u64, b: []u64, m: usize, k: usize, n: usize) {
        product_int(c, a, b, m, k, n);
    }
    pub fn axpy_of(y: []mut u64, a: u64, x: []u64) {
        axpy_int(y, a, x);
    }
}

extend<const B: usize> si::Int<B> as LargeElem {
    pub fn dot_of(a: []si::Int<B>, b: []si::Int<B>) si::Int<B> {
        return dot_int(a, b);
    }
    pub fn product_of(c: []mut si::Int<B>, a: []si::Int<B>, b: []si::Int<B>, m: usize, k: usize, n: usize) {
        product_int(c, a, b, m, k, n);
    }
    pub fn axpy_of(y: []mut si::Int<B>, a: si::Int<B>, x: []si::Int<B>) {
        axpy_int(y, a, x);
    }
}

extend<const B: usize> si::UInt<B> as LargeElem {
    pub fn dot_of(a: []si::UInt<B>, b: []si::UInt<B>) si::UInt<B> {
        return dot_int(a, b);
    }
    pub fn product_of(c: []mut si::UInt<B>, a: []si::UInt<B>, b: []si::UInt<B>, m: usize, k: usize, n: usize) {
        product_int(c, a, b, m, k, n);
    }
    pub fn axpy_of(y: []mut si::UInt<B>, a: si::UInt<B>, x: []si::UInt<B>) {
        axpy_int(y, a, x);
    }
}

/// Heap-allocated vector of run-time length.
///
/// Ownership: owns its backing buffer and frees it automatically on drop.
pub struct LargeVec<T: LargeElem> {
    e: Vector<T>,
}

extend<T: LargeElem> LargeVec<T> {
    /// Allocates a vector of `n` zeros.
    pub fn zeros(n: usize) LargeVec<T> {
        return LargeVec::<T>::splat(n, T::zero());
    }

    /// Allocates a vector containing `n` copies of `v`.
    pub fn splat(n: usize, v: T) LargeVec<T> {
        let mut e = Vector::<T>::new();
        e.assign_fill(n, v);
        return LargeVec::<T> { e: e };
    }

    /// Allocates a vector by copying slice `s`.
    pub fn from_slice(s: []T) LargeVec<T> {
        let mut e = Vector::<T>::new();
        e.extend_from_slice(s);
        return LargeVec::<T> { e: e };
    }

    /// Allocates a vector from fixed-size `Vec<T, N>`.
    pub fn from_vec<const N: usize>(v: Vec<T, N>) LargeVec<T> {
        return LargeVec::<T>::from_slice(v.e);
    }

    /// Borrows the elements as an immutable slice.
    pub const fn as_slice(self: &LargeVec<T>) []T {
        return self.e[0..self.e.len()];
    }

    /// Borrows the elements as a mutable slice.
    pub const fn as_mut_slice(self: &mut LargeVec<T>) []mut T {
        let n = self.e.len();
        return self.e.index_range_mut(0..n);
    }

    /// Computes the dot product of `self` and `b` (16-lane strided fused accumulation for floats).
    ///
    /// Panics: if `self.len() != b.len()`.
    pub fn dot(self: &LargeVec<T>, b: &LargeVec<T>) T {
        if self.len() != b.len() {
            panic("LargeVec::dot: the lengths differ");
        }
        return T::dot_of(self.as_slice(), b.as_slice());
    }

    /// Computes `self.dot(self)`.
    pub fn length2(self: &LargeVec<T>) T {
        return T::dot_of(self.as_slice(), self.as_slice());
    }

    /// Updates `self[i] = a * x[i] + self[i]` in place with single rounding for floats.
    ///
    /// Panics: if `self.len() != x.len()`.
    pub fn axpy(self: &mut LargeVec<T>, a: T, x: &LargeVec<T>) {
        if self.len() != x.len() {
            panic("LargeVec::axpy: the lengths differ");
        }
        T::axpy_of(self.as_mut_slice(), a, x.as_slice());
    }

    fn zip(self: &LargeVec<T>, b: &LargeVec<T>, sub: bool, what: str) LargeVec<T> {
        if self.len() != b.len() {
            panic(what);
        }
        let mut out = LargeVec::<T>::zeros(self.len());
        if sub {
            T::sub_of(out.as_mut_slice(), self.as_slice(), b.as_slice());
        } else {
            T::add_of(out.as_mut_slice(), self.as_slice(), b.as_slice());
        }
        return out;
    }
}

extend<T: LargeElem + Float> LargeVec<T> {
    /// Returns `sqrt(self.length2())`.
    pub fn length(self: &LargeVec<T>) T {
        return self.length2().sqrt();
    }

    /// Returns the Euclidean distance between `self` and `b`.
    ///
    /// Panics: if `self.len() != b.len()`.
    pub fn distance(self: &LargeVec<T>, b: &LargeVec<T>) T {
        return (b - self).length();
    }

    /// Returns a unit-length copy of `self` (zero vector yields NaN elements).
    pub fn normalized(self: &LargeVec<T>) LargeVec<T> {
        return self * (T::one() / self.length());
    }
}

extend<T: LargeElem> LargeVec<T> as Free {
    pub fn free(self: &mut LargeVec<T>) {
        self.e.free();
    }
}

extend<T: LargeElem> LargeVec<T> as Clone {
    pub fn clone(self: &LargeVec<T>) LargeVec<T> {
        return LargeVec::<T>::from_slice(self.as_slice());
    }
}

extend<T: LargeElem> LargeVec<T> as Len {
    pub const fn len(self: &LargeVec<T>) usize {
        return self.e.len();
    }
}

extend<T: LargeElem> LargeVec<T> as Index<T, []T> {
    pub fn index(self: &LargeVec<T>, i: usize) &T {
        return &self.e[i];
    }
    pub fn index_range(self: &LargeVec<T>, r: Range<usize>) []T {
        return self.e.index_range(r);
    }
}

extend<T: LargeElem> LargeVec<T> as IndexMut<T, []mut T> {
    pub fn index_mut(self: &mut LargeVec<T>, i: usize) &mut T {
        return self.e.index_mut(i);
    }
    pub fn index_range_mut(self: &mut LargeVec<T>, r: Range<usize>) []mut T {
        return self.e.index_range_mut(r);
    }
}

extend<T: LargeElem> LargeVec<T> as Add {
    type Output = LargeVec<T>;
    pub fn add(self: &LargeVec<T>, b: &LargeVec<T>) LargeVec<T> {
        return self.zip(b, false, "LargeVec + LargeVec: the lengths differ");
    }
}

extend<T: LargeElem> LargeVec<T> as Sub {
    type Output = LargeVec<T>;
    pub fn sub(self: &LargeVec<T>, b: &LargeVec<T>) LargeVec<T> {
        return self.zip(b, true, "LargeVec - LargeVec: the lengths differ");
    }
}

extend<T: LargeElem> LargeVec<T> as Mul<T> {
    type Output = LargeVec<T>;
    pub fn mul(self: &LargeVec<T>, s: &T) LargeVec<T> {
        let mut out = LargeVec::<T>::zeros(self.len());
        T::mul_scalar_of(out.as_mut_slice(), self.as_slice(), *s);
        return out;
    }
}

/// Heap-allocated column-major matrix of run-time dimensions (`(i, j)` stored at `j * rows + i`).
///
/// Ownership: owns its backing buffer and frees it automatically on drop.
pub struct LargeMat<T: LargeElem> {
    r: usize,
    c: usize,
    e: Vector<T>,
}

extend<T: LargeElem> LargeMat<T> {
    /// Allocates a `rows` by `cols` zero matrix.
    pub fn zeros(rows: usize, cols: usize) LargeMat<T> {
        let n = rows * cols;
        let mut e = Vector::<T>::new();
        e.assign_fill(n, T::zero());
        return LargeMat::<T> { r: rows, c: cols, e: e };
    }

    /// Allocates an `n` by `n` identity matrix.
    pub fn identity(n: usize) LargeMat<T> {
        let mut m = LargeMat::<T>::zeros(n, n);
        for i in 0..n {
            m.e[i * n + i] = T::one();
        }
        return m;
    }

    /// Allocates a `rows` by `cols` matrix from column-major slice `s`.
    ///
    /// Panics: if `s.len() != rows * cols`.
    pub fn from_slice(rows: usize, cols: usize, s: []T) LargeMat<T> {
        if s.len() != rows * cols {
            panic("LargeMat::from_slice: the slice length is not rows * cols");
        }
        let mut e = Vector::<T>::new();
        e.extend_from_slice(s);
        return LargeMat::<T> { r: rows, c: cols, e: e };
    }

    /// Allocates a `LargeMat` by copying fixed-size `Mat<T, C, R>`.
    pub fn from_mat<const C: usize, const R: usize>(m: Mat<T, C, R>) LargeMat<T> {
        let mut e = Vector::<T>::with_capacity(C * R);
        for j in 0..C {
            for i in 0..R {
                e.push(m[j][i]);
            }
        }
        return LargeMat::<T> { r: R, c: C, e: e };
    }

    /// Returns the number of rows.
    pub const fn rows(self: &LargeMat<T>) usize {
        return self.r;
    }

    /// Returns the number of columns.
    pub const fn cols(self: &LargeMat<T>) usize {
        return self.c;
    }

    /// Returns element `(i, j)`.
    ///
    /// Panics: if `i >= self.rows()` or `j >= self.cols()`.
    pub const fn get(self: &LargeMat<T>, i: usize, j: usize) T {
        if i >= self.r || j >= self.c {
            panic("LargeMat::get: index out of bounds");
        }
        return self.e[j * self.r + i];
    }

    /// Sets element `(i, j)` to `v`.
    ///
    /// Panics: if `i >= self.rows()` or `j >= self.cols()`.
    pub const fn set(self: &mut LargeMat<T>, i: usize, j: usize, v: T) {
        if i >= self.r || j >= self.c {
            panic("LargeMat::set: index out of bounds");
        }
        let k = j * self.r + i;
        self.e[k] = v;
    }

    /// Borrows column `j` as a slice of length `self.rows()`.
    ///
    /// Panics: if `j >= self.cols()`.
    pub const fn column(self: &LargeMat<T>, j: usize) []T {
        if j >= self.c {
            panic("LargeMat::column: index out of bounds");
        }
        return self.e[j * self.r..(j + 1) * self.r];
    }

    /// Borrows all elements in column-major order.
    pub const fn as_slice(self: &LargeMat<T>) []T {
        return self.e[0..self.e.len()];
    }

    /// Returns a newly allocated transpose of `self`.
    pub fn transpose(self: &LargeMat<T>) LargeMat<T> {
        let mut t = LargeMat::<T>::zeros(self.c, self.r);
        let n = t.e.len();
        T::transpose_of(t.e.index_range_mut(0..n), self.as_slice(), self.r, self.c);
        return t;
    }
}

extend<T: LargeElem> LargeMat<T> as Free {
    pub fn free(self: &mut LargeMat<T>) {
        self.e.free();
    }
}

extend<T: LargeElem> LargeMat<T> as Clone {
    pub fn clone(self: &LargeMat<T>) LargeMat<T> {
        return LargeMat::<T>::from_slice(self.r, self.c, self.as_slice());
    }
}

extend<T: LargeElem> LargeMat<T> as Mul<LargeMat<T>> {
    type Output = LargeMat<T>;
    pub fn mul(self: &LargeMat<T>, b: &LargeMat<T>) LargeMat<T> {
        if self.c != b.r {
            panic("LargeMat * LargeMat: the left column count is not the right row count");
        }
        let mut out = LargeMat::<T>::zeros(self.r, b.c);
        let n = out.e.len();
        T::product_of(out.e.index_range_mut(0..n), self.as_slice(), b.as_slice(), self.r, self.c, b.c);
        return out;
    }
}

extend<T: LargeElem> LargeMat<T> as Mul<LargeVec<T>> {
    type Output = LargeVec<T>;
    pub fn mul(self: &LargeMat<T>, x: &LargeVec<T>) LargeVec<T> {
        if self.c != x.len() {
            panic("LargeMat * LargeVec: the column count is not the vector length");
        }
        let mut y = LargeVec::<T>::zeros(self.r);
        T::product_of(y.as_mut_slice(), self.as_slice(), x.as_slice(), self.r, self.c, 1);
        return y;
    }
}

/// Multiplies `a` and `b` using fused multiply-add accumulation, matching [`LargeMat`] product semantics.
///
/// Results may differ in ULPs from unfused `a * b`. Matrices with more than 1,024 multiply-adds dispatch to the matrix kernel.
pub fn mul_fused<T: LargeElem + Float, const C: usize, const R: usize, const K: usize>(a: Mat<T, C, R>, b: Mat<T, K, C>) Mat<
    T,
    K,
    R
> {
    let mut out = Mat::<T, K, R>::zero();
    if C * R * K <= 1024 {
        for j in 0..K {
            let mut col = Vec::<T, R>::zero();
            for p in 0..C {
                let s = b.c[j].e[p];
                for i in 0..R {
                    col.e[i] = a.c[p].e[i].fma(s, col.e[i]);
                }
            }
            out.c[j] = col;
        }
        return out;
    }
    let av = unsafe Slice::<T> { ptr: &a.c[0].e[0], len: C * R };
    let bv = unsafe Slice::<T> { ptr: &b.c[0].e[0], len: K * C };
    let ov = unsafe SliceMut::<T> { ptr: &mut out.c[0].e[0], len: K * R };
    T::product_of(ov, av, bv, R, C, K);
    return out;
}
