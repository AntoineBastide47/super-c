// Matrix products over row-major slices: on the SME tiles where the CPU has them (ffi/sc_sme.spc, one outer
// product per tile per step of the inner dimension), the byte products on the AMX tiles (ffi/sc_amx.spc), over `Simd` lanes elsewhere (on x86_64, the build's
// run-time copies of the lanes kernels: `--simd-dispatch`). Every kernel gives the
// same bits: element (i, j) is the fused multiply-add chain over p in order from +0.0, NaN payloads
// aside; `f16` and `bf16` inputs widen exactly to `f32` first.
import std::cpu;
import std::cpu::detect as detect;
import std::cpu::topology as topo;
import std::spec::seq as *;
import std::simd;
import sc_sme;
import sc_amx;

/// `c = a * b` for row-major `f32` matrices: `a` is `m x k`, `b` is `k x n` and `c` is `m x n`. Element
/// (i, j) of `c` is `fma(a[i][k-1], b[k-1][j], .. fma(a[i][0], b[0][j], +0.0))`, one rounding per step,
/// the same bits on every machine and kernel. Panics: a slice whose length is not its matrix's element
/// count.
pub fn mul_f32(c: []mut f32, a: []f32, b: []f32, m: usize, k: usize, n: usize) {
    if !fits(c.len(), m, n) || !fits(a.len(), m, k) || !fits(b.len(), k, n) {
        panic("matrix::mul_f32: a slice's length is not its matrix's element count");
    }
    mul_f32_on(c, a, b, m, k, n);
}

/// `c += a * b` for row-major `f32` matrices (a rank-k update), shaped as `mul_f32`: element (i, j) of
/// `c` becomes `fma(a[i][k-1], b[k-1][j], .. fma(a[i][0], b[0][j], c[i][j]))`, one rounding per step, the
/// same bits on every machine and kernel. Panics as `mul_f32`.
pub fn mul_add_f32(c: []mut f32, a: []f32, b: []f32, m: usize, k: usize, n: usize) {
    if !fits(c.len(), m, n) || !fits(a.len(), m, k) || !fits(b.len(), k, n) {
        panic("matrix::mul_add_f32: a slice's length is not its matrix's element count");
    }
    mul_add_f32_on(c, a, b, m, k, n);
}

/// `c = a * b` for row-major `i8` matrices into `i32`: element (i, j) of `c` is the sum over p of
/// `(a[i][p] as i32) * (b[p][j] as i32)` modulo 2^32, the same on every machine and kernel (SME outer
/// products where the CPU has them). Panics as `mul_f32`.
pub fn mul_i8(c: []mut i32, a: []i8, b: []i8, m: usize, k: usize, n: usize) {
    if !fits(c.len(), m, n) || !fits(a.len(), m, k) || !fits(b.len(), k, n) {
        panic("matrix::mul_i8: a slice's length is not its matrix's element count");
    }
    mul_i8_on(c, a, b, m, k, n);
}

/// `c = a * b` for row-major `i16` matrices into `i32`: element (i, j) of `c` is the sum over p of
/// `(a[i][p] as i32) * (b[p][j] as i32)` modulo 2^32, the same on every machine and kernel (SME outer
/// products where the CPU has them). Panics as `mul_f32`.
pub fn mul_i16(c: []mut i32, a: []i16, b: []i16, m: usize, k: usize, n: usize) {
    if !fits(c.len(), m, n) || !fits(a.len(), m, k) || !fits(b.len(), k, n) {
        panic("matrix::mul_i16: a slice's length is not its matrix's element count");
    }
    mul_i16_on(c, a, b, m, k, n);
}

/// `c = a * b` for row-major `u8` (`a`) and `i8` (`b`) matrices into `i32`: element (i, j) of `c` is the
/// sum over p of `(a[i][p] as i32) * (b[p][j] as i32)` modulo 2^32, the same on every machine and kernel
/// (the SME kernel of `mul_i8` where the CPU has it). Panics as `mul_f32`.
pub fn mul_u8i8(c: []mut i32, a: []u8, b: []i8, m: usize, k: usize, n: usize) {
    if !fits(c.len(), m, n) || !fits(a.len(), m, k) || !fits(b.len(), k, n) {
        panic("matrix::mul_u8i8: a slice's length is not its matrix's element count");
    }
    mul_u8i8_on(c, a, b, m, k, n);
}

/// `dst = src^T` for row-major `f32` matrices: `src` is `m x n`, `dst` is `n x m`, each element moved as
/// its bits (on the SME tiles where the CPU has them). Panics as `mul_f32`.
pub fn transpose_f32(dst: []mut f32, src: []f32, m: usize, n: usize) {
    if !fits(dst.len(), n, m) || !fits(src.len(), m, n) {
        panic("matrix::transpose_f32: a slice's length is not its matrix's element count");
    }
    transpose_f32_on(dst, src, m, n);
}

/// `c = a * b` for row-major `f16` matrices into `f32`: each element of `a` and `b` widened to `f32`
/// (exact), then `mul_f32`: the same bits on every machine and kernel. Panics as `mul_f32`.
pub fn mul_f16(c: []mut f32, a: []f16, b: []f16, m: usize, k: usize, n: usize) {
    if !fits(c.len(), m, n) || !fits(a.len(), m, k) || !fits(b.len(), k, n) {
        panic("matrix::mul_f16: a slice's length is not its matrix's element count");
    }
    mul_f16_on(c, a, b, m, k, n);
}

/// `mul_f16` for `bf16` matrices.
pub fn mul_bf16(c: []mut f32, a: []bf16, b: []bf16, m: usize, k: usize, n: usize) {
    if !fits(c.len(), m, n) || !fits(a.len(), m, k) || !fits(b.len(), k, n) {
        panic("matrix::mul_bf16: a slice's length is not its matrix's element count");
    }
    mul_bf16_on(c, a, b, m, k, n);
}

/// `mul_f32` for `f64` matrices.
pub fn mul_f64(c: []mut f64, a: []f64, b: []f64, m: usize, k: usize, n: usize) {
    if !fits(c.len(), m, n) || !fits(a.len(), m, k) || !fits(b.len(), k, n) {
        panic("matrix::mul_f64: a slice's length is not its matrix's element count");
    }
    mul_f64_on(c, a, b, m, k, n);
}

// Whether `len` is the element count of an `r x s` matrix (no overflow).
const fn fits(len: usize, r: usize, s: usize) bool
    ensures |ok| ok == (r as int * s as int == len as int)
    panics if false
{
    return switch r.checked_mul(s) {
        Some(e) => e == len,
        None => false,
    };
}

lemma mat_row_bound(i: int, r: int, cols: int)
    requires 0 <= i && i < r && 0 <= cols
    ensures 0 <= i * cols && i * cols + cols <= r * cols
{
    assert (r - 1 - i) * cols >= 0 by {};
}

static mut MUL_F32: detect::Dispatch = detect::Dispatch::new();
static mut MUL_I16: detect::Dispatch = detect::Dispatch::new();
static mut MUL_ADD_F32: detect::Dispatch = detect::Dispatch::new();
static mut MUL_F64: detect::Dispatch = detect::Dispatch::new();
static mut MUL_I8: detect::Dispatch = detect::Dispatch::new();
static mut MUL_U8I8: detect::Dispatch = detect::Dispatch::new();
static mut TRANSPOSE_F32: detect::Dispatch = detect::Dispatch::new();
static mut MUL_F16: detect::Dispatch = detect::Dispatch::new();
static mut MUL_BF16: detect::Dispatch = detect::Dispatch::new();

@arch(aarch64)
fn mul_f32_on(c: []mut f32, a: []f32, b: []f32, m: usize, k: usize, n: usize) {
    let f = unsafe detect::dispatch::<fn([]mut f32, []f32, []f32, usize, usize, usize), 1>(
        &mut unsafe MUL_F32,
        [(cpu::Feature::Sme2, mul_f32_sme)],
        mul_f32_lanes,
    );
    f(c, a, b, m, k, n);
}

@arch(!aarch64)
fn mul_f32_on(c: []mut f32, a: []f32, b: []f32, m: usize, k: usize, n: usize) {
    mul_f32_lanes(c, a, b, m, k, n);
}

@arch(aarch64)
fn mul_add_f32_on(c: []mut f32, a: []f32, b: []f32, m: usize, k: usize, n: usize) {
    let f = unsafe detect::dispatch::<fn([]mut f32, []f32, []f32, usize, usize, usize), 1>(
        &mut unsafe MUL_ADD_F32,
        [(cpu::Feature::Sme2, mul_add_f32_sme)],
        mul_add_f32_lanes,
    );
    f(c, a, b, m, k, n);
}

@arch(!aarch64)
fn mul_add_f32_on(c: []mut f32, a: []f32, b: []f32, m: usize, k: usize, n: usize) {
    mul_add_f32_lanes(c, a, b, m, k, n);
}

@arch(aarch64)
fn mul_i16_on(c: []mut i32, a: []i16, b: []i16, m: usize, k: usize, n: usize) {
    let f = unsafe detect::dispatch::<fn([]mut i32, []i16, []i16, usize, usize, usize), 1>(
        &mut unsafe MUL_I16,
        [(cpu::Feature::Sme2, mul_i16_sme)],
        mul_i16_lanes,
    );
    f(c, a, b, m, k, n);
}

@arch(!aarch64)
fn mul_i16_on(c: []mut i32, a: []i16, b: []i16, m: usize, k: usize, n: usize) {
    mul_i16_lanes(c, a, b, m, k, n);
}

@arch(aarch64)
fn mul_f64_on(c: []mut f64, a: []f64, b: []f64, m: usize, k: usize, n: usize) {
    let f = unsafe detect::dispatch::<fn([]mut f64, []f64, []f64, usize, usize, usize), 1>(
        &mut unsafe MUL_F64,
        [(cpu::Feature::SmeF64f64, mul_f64_sme)],
        mul_f64_lanes,
    );
    f(c, a, b, m, k, n);
}

@arch(!aarch64)
fn mul_f64_on(c: []mut f64, a: []f64, b: []f64, m: usize, k: usize, n: usize) {
    mul_f64_lanes(c, a, b, m, k, n);
}

@arch(aarch64)
fn mul_i8_on(c: []mut i32, a: []i8, b: []i8, m: usize, k: usize, n: usize) {
    let f = unsafe detect::dispatch::<fn([]mut i32, []i8, []i8, usize, usize, usize), 1>(
        &mut unsafe MUL_I8,
        [(cpu::Feature::Sme2, mul_i8_sme)],
        mul_i8_lanes,
    );
    f(c, a, b, m, k, n);
}

@arch(x86_64)
fn mul_i8_on(c: []mut i32, a: []i8, b: []i8, m: usize, k: usize, n: usize) {
    let f = unsafe detect::dispatch::<fn([]mut i32, []i8, []i8, usize, usize, usize), 1>(
        &mut unsafe MUL_I8,
        [(cpu::Feature::AmxInt8, mul_i8_amx)],
        mul_i8_lanes,
    );
    f(c, a, b, m, k, n);
}

@arch(wasm32)
fn mul_i8_on(c: []mut i32, a: []i8, b: []i8, m: usize, k: usize, n: usize) {
    mul_i8_lanes(c, a, b, m, k, n);
}

@arch(aarch64)
fn transpose_f32_on(dst: []mut f32, src: []f32, m: usize, n: usize) {
    let f = unsafe detect::dispatch::<fn([]mut f32, []f32, usize, usize), 1>(
        &mut unsafe TRANSPOSE_F32,
        [(cpu::Feature::Sme2, transpose_f32_sme)],
        transpose_f32_blocks,
    );
    f(dst, src, m, n);
}

@arch(!aarch64)
fn transpose_f32_on(dst: []mut f32, src: []f32, m: usize, n: usize) {
    transpose_f32_blocks(dst, src, m, n);
}

@arch(aarch64)
fn mul_u8i8_on(c: []mut i32, a: []u8, b: []i8, m: usize, k: usize, n: usize) {
    let f = unsafe detect::dispatch::<fn([]mut i32, []u8, []i8, usize, usize, usize), 1>(
        &mut unsafe MUL_U8I8,
        [(cpu::Feature::Sme2, mul_u8i8_sme)],
        mul_u8i8_lanes,
    );
    f(c, a, b, m, k, n);
}

@arch(x86_64)
fn mul_u8i8_on(c: []mut i32, a: []u8, b: []i8, m: usize, k: usize, n: usize) {
    let f = unsafe detect::dispatch::<fn([]mut i32, []u8, []i8, usize, usize, usize), 1>(
        &mut unsafe MUL_U8I8,
        [(cpu::Feature::AmxInt8, mul_u8i8_amx)],
        mul_u8i8_lanes,
    );
    f(c, a, b, m, k, n);
}

@arch(wasm32)
fn mul_u8i8_on(c: []mut i32, a: []u8, b: []i8, m: usize, k: usize, n: usize) {
    mul_u8i8_lanes(c, a, b, m, k, n);
}

@arch(aarch64)
fn mul_f16_on(c: []mut f32, a: []f16, b: []f16, m: usize, k: usize, n: usize) {
    let f = unsafe detect::dispatch::<fn([]mut f32, []f16, []f16, usize, usize, usize), 1>(
        &mut unsafe MUL_F16,
        [(cpu::Feature::Sme2, mul_f16_sme)],
        mul_widened::<5, 10>,
    );
    f(c, a, b, m, k, n);
}

@arch(!aarch64)
fn mul_f16_on(c: []mut f32, a: []f16, b: []f16, m: usize, k: usize, n: usize) {
    mul_widened::<5, 10>(c, a, b, m, k, n);
}

@arch(aarch64)
fn mul_bf16_on(c: []mut f32, a: []bf16, b: []bf16, m: usize, k: usize, n: usize) {
    let f = unsafe detect::dispatch::<fn([]mut f32, []bf16, []bf16, usize, usize, usize), 1>(
        &mut unsafe MUL_BF16,
        [(cpu::Feature::Sme2, mul_bf16_sme)],
        mul_widened::<8, 7>,
    );
    f(c, a, b, m, k, n);
}

@arch(!aarch64)
fn mul_bf16_on(c: []mut f32, a: []bf16, b: []bf16, m: usize, k: usize, n: usize) {
    mul_widened::<8, 7>(c, a, b, m, k, n);
}

// The SME kernel, or the lanes when the target has no kernels or their scratch cannot be allocated.
@arch(aarch64)
@target_feature([cpu::Feature::Sme2])
fn mul_f32_sme(c: []mut f32, a: []f32, b: []f32, m: usize, k: usize, n: usize) {
    if sc_sme::sc_sme_built() == 0 || unsafe sc_sme::sc_sme_mul_f32(c.as_mut_ptr(), a.as_ptr(), b.as_ptr(), m, k, n) != 0 {
        mul_f32_lanes(c, a, b, m, k, n);
    }
}

@arch(aarch64)
@target_feature([cpu::Feature::Sme2])
fn mul_add_f32_sme(c: []mut f32, a: []f32, b: []f32, m: usize, k: usize, n: usize) {
    if sc_sme::sc_sme_built() == 0 || unsafe sc_sme::sc_sme_mul_add_f32(c.as_mut_ptr(), a.as_ptr(), b.as_ptr(), m, k, n) != 0 {
        mul_add_f32_lanes(c, a, b, m, k, n);
    }
}

@arch(aarch64)
@target_feature([cpu::Feature::Sme2])
fn mul_i16_sme(c: []mut i32, a: []i16, b: []i16, m: usize, k: usize, n: usize) {
    if sc_sme::sc_sme_built() == 0 || unsafe sc_sme::sc_sme_mul_i16(c.as_mut_ptr(), a.as_ptr(), b.as_ptr(), m, k, n) != 0 {
        mul_i16_lanes(c, a, b, m, k, n);
    }
}

@arch(aarch64)
@target_feature([cpu::Feature::SmeF64f64])
fn mul_f64_sme(c: []mut f64, a: []f64, b: []f64, m: usize, k: usize, n: usize) {
    if sc_sme::sc_sme_built() == 0 || unsafe sc_sme::sc_sme_mul_f64(c.as_mut_ptr(), a.as_ptr(), b.as_ptr(), m, k, n) != 0 {
        mul_f64_lanes(c, a, b, m, k, n);
    }
}

@arch(aarch64)
@target_feature([cpu::Feature::Sme2])
fn mul_i8_sme(c: []mut i32, a: []i8, b: []i8, m: usize, k: usize, n: usize) {
    if sc_sme::sc_sme_built() == 0 || unsafe sc_sme::sc_sme_mul_i8(c.as_mut_ptr(), a.as_ptr(), b.as_ptr(), m, k, n) != 0 {
        mul_i8_lanes(c, a, b, m, k, n);
    }
}

@arch(aarch64)
@target_feature([cpu::Feature::Sme2])
fn transpose_f32_sme(dst: []mut f32, src: []f32, m: usize, n: usize) {
    if sc_sme::sc_sme_built() == 0 || unsafe sc_sme::sc_sme_transpose32(
        dst.as_mut_ptr() as *mut u32,
        src.as_ptr() as *const u32,
        m,
        n,
    ) != 0 {
        transpose_f32_blocks(dst, src, m, n);
    }
}

@arch(aarch64)
@target_feature([cpu::Feature::Sme2])
fn mul_u8i8_sme(c: []mut i32, a: []u8, b: []i8, m: usize, k: usize, n: usize) {
    if sc_sme::sc_sme_built() == 0 || unsafe sc_sme::sc_sme_mul_u8i8(c.as_mut_ptr(), a.as_ptr(), b.as_ptr(), m, k, n) != 0 {
        mul_u8i8_lanes(c, a, b, m, k, n);
    }
}

// The AMX kernels (ffi/sc_amx.spc) once the process has the tile state, else the lanes kernels.
@arch(x86_64)
@target_feature([cpu::Feature::AmxInt8])
fn mul_i8_amx(c: []mut i32, a: []i8, b: []i8, m: usize, k: usize, n: usize) {
    if sc_amx::sc_amx_built() == 0 || !detect::request(cpu::Feature::AmxInt8) || unsafe sc_amx::sc_amx_mul_i8(
        c.as_mut_ptr(),
        a.as_ptr() as *const u8,
        b.as_ptr() as *const u8,
        m,
        k,
        n,
        false,
    ) != 0 {
        mul_i8_lanes(c, a, b, m, k, n);
    }
}

@arch(x86_64)
@target_feature([cpu::Feature::AmxInt8])
fn mul_u8i8_amx(c: []mut i32, a: []u8, b: []i8, m: usize, k: usize, n: usize) {
    if sc_amx::sc_amx_built() == 0 || !detect::request(cpu::Feature::AmxInt8) || unsafe sc_amx::sc_amx_mul_i8(
        c.as_mut_ptr(),
        a.as_ptr(),
        b.as_ptr() as *const u8,
        m,
        k,
        n,
        true,
    ) != 0 {
        mul_u8i8_lanes(c, a, b, m, k, n);
    }
}

// The kernel module widens the encodings itself: a 16-bit `Float` holds its encoding in the low 16 bits
// of one u64 (`IntBits`), which it reads.
@arch(aarch64)
@target_feature([cpu::Feature::Sme2])
fn mul_f16_sme(c: []mut f32, a: []f16, b: []f16, m: usize, k: usize, n: usize) {
    if sc_sme::sc_sme_built() == 0 || unsafe sc_sme::sc_sme_mul_f16(
        c.as_mut_ptr(),
        a.as_ptr() as *const u64,
        b.as_ptr() as *const u64,
        m,
        k,
        n,
    ) != 0 {
        mul_widened::<5, 10>(c, a, b, m, k, n);
    }
}

@arch(aarch64)
@target_feature([cpu::Feature::Sme2])
fn mul_bf16_sme(c: []mut f32, a: []bf16, b: []bf16, m: usize, k: usize, n: usize) {
    if sc_sme::sc_sme_built() == 0 || unsafe sc_sme::sc_sme_mul_bf16(
        c.as_mut_ptr(),
        a.as_ptr() as *const u64,
        b.as_ptr() as *const u64,
        m,
        k,
        n,
    ) != 0 {
        mul_widened::<8, 7>(c, a, b, m, k, n);
    }
}

// The portable 16-bit product: both matrices widened to f32 (exact), then the f32 product (its kernel
// by the machine).
fn mul_widened<const E: usize, const F: usize>(
    c: []mut f32,
    a: []Float<E, F>,
    b: []Float<E, F>,
    m: usize,
    k: usize,
    n: usize,
) {
    let mut w = Vector::<f32>::with_capacity(a.len() + b.len());
    for x in a {
        w.push(x.to_f32());
    }
    for x in b {
        w.push(x.to_f32());
    }
    mul_f32_on(c, w[0..m * k], w[m * k..m * k + k * n], m, k, n);
}

// Column strip width `nb` (multiple of `vec_lanes`) sized so one `c` output strip plus one `b`
// panel row fits inside L1d (`l1d / 4`), clamped to `[64, 4096]`. Preserves exact `p = 0..k` order.
fn l1d_strip_elems(elem_bytes: usize, vec_lanes: usize) usize
    requires elem_bytes > 0 && vec_lanes > 0
    ensures |r| r >= vec_lanes
    panics if true
{
    let l1d = topo::topology().l1d.size_bytes;
    let budget = if l1d >= 16384 {
        l1d / 4
    } else {
        8192usize
    };
    let mut nb = budget / elem_bytes;
    if nb < 64 {
        nb = 64;
    }
    if nb > 4096 {
        nb = 4096;
    }
    let blocks = nb / vec_lanes;
    if blocks == 0 {
        return vec_lanes;
    }
    return blocks * vec_lanes;
}

// Block edge for `transpose_f32`: one cache line of `f32` elements (16 on 64B lines, 32 on 128B lines).
fn transpose_block_size() usize
    ensures |r| r >= 16
    panics if true
{
    let cl = topo::cache_line_size() / 4;
    if cl >= 32 {
        return 32;
    }
    return 16;
}

// The portable kernel: each row of `c` from +0.0, then for each p the row of `b` times `a[i][p]` added
// with one rounding, 16 lanes at a time, tiled by L1d column strips.
fn mul_f32_lanes(c: []mut f32, a: []f32, b: []f32, m: usize, k: usize, n: usize) {
    if fits(c.len(), m, n) && fits(a.len(), m, k) && fits(b.len(), k, n) {
        fma_rows_f32(c, a, b, m, k, n, true, l1d_strip_elems(4, 16));
    }
}

fn mul_add_f32_lanes(c: []mut f32, a: []f32, b: []f32, m: usize, k: usize, n: usize) {
    if fits(c.len(), m, n) && fits(a.len(), m, k) && fits(b.len(), k, n) {
        fma_rows_f32(c, a, b, m, k, n, false, l1d_strip_elems(4, 16));
    }
}

// Per row of `c` (first set to +0.0 when `zero`), the chains of fused multiply-adds over p in order,
// blocked across columns in strips of `nb` elements so the active output strip stays resident in L1d.
const fn fma_rows_f32(c: []mut f32, a: []f32, b: []f32, m: usize, k: usize, n: usize, zero: bool, nb: usize)
    requires m as int * n as int == c.len() as int
    requires m as int * k as int == a.len() as int
    requires k as int * n as int == b.len() as int
    requires nb >= 16
    panics if false
{
    for i in 0..m {
        mat_row_bound(i as int, m as int, n as int);
        mat_row_bound(i as int, m as int, k as int);
        let row = i * n;
        let arow = i * k;
        let mut j0: usize = 0;
        while j0 < n
            invariant j0 <= n
            decreases n - j0
        {
            let je = if n - j0 < nb {
                n
            } else {
                j0 + nb
            };
            let jv = je - (je - j0) % 16;
            if zero {
                for j in j0..je {
                    c[row + j] = 0.0;
                }
            }
            for p in 0..k {
                mat_row_bound(p as int, k as int, n as int);
                let x = a[arow + p];
                let xv = Simd::<f32, 16>::splat(x);
                let brow = p * n;
                let mut j = j0;
                while j < jv
                    invariant j0 <= j && j <= jv && jv <= je && je <= n && (jv - j) % 16 == 0
                    decreases jv - j
                {
                    simd::store(
                        c,
                        row + j,
                        xv.fma(simd::load::<f32, 16>(b, brow + j), simd::load::<f32, 16>(c, row + j)),
                    );
                    j += 16;
                }
                while j < je
                    invariant j <= je && je <= n
                    decreases je - j
                {
                    c[row + j] = x.mul_add(b[brow + j], c[row + j]);
                    j += 1;
                }
            }
            j0 = je;
        }
    }
}

const fn mul_f64_lanes_checked(c: []mut f64, a: []f64, b: []f64, m: usize, k: usize, n: usize, nb: usize)
    requires m as int * n as int == c.len() as int
    requires m as int * k as int == a.len() as int
    requires k as int * n as int == b.len() as int
    requires nb >= 8
    panics if false
{
    for i in 0..m {
        mat_row_bound(i as int, m as int, n as int);
        mat_row_bound(i as int, m as int, k as int);
        let row = i * n;
        let arow = i * k;
        let mut j0: usize = 0;
        while j0 < n
            invariant j0 <= n
            decreases n - j0
        {
            let je = if n - j0 < nb {
                n
            } else {
                j0 + nb
            };
            let jv = je - (je - j0) % 8;
            for j in j0..je {
                c[row + j] = 0.0;
            }
            for p in 0..k {
                mat_row_bound(p as int, k as int, n as int);
                let x = a[arow + p];
                let xv = Simd::<f64, 8>::splat(x);
                let brow = p * n;
                let mut j = j0;
                while j < jv
                    invariant j0 <= j && j <= jv && jv <= je && je <= n && (jv - j) % 8 == 0
                    decreases jv - j
                {
                    simd::store(c, row + j, xv.fma(simd::load::<f64, 8>(b, brow + j), simd::load::<f64, 8>(c, row + j)));
                    j += 8;
                }
                while j < je
                    invariant j <= je && je <= n
                    decreases je - j
                {
                    c[row + j] = x.mul_add(b[brow + j], c[row + j]);
                    j += 1;
                }
            }
            j0 = je;
        }
    }
}

fn mul_f64_lanes(c: []mut f64, a: []f64, b: []f64, m: usize, k: usize, n: usize) {
    if fits(c.len(), m, n) && fits(a.len(), m, k) && fits(b.len(), k, n) {
        mul_f64_lanes_checked(c, a, b, m, k, n, l1d_strip_elems(8, 8));
    }
}

// Each row of `c` from 0, then for each p the row of `b` widened to i32 times `a[i][p]`, added modulo 2^32.
const fn mul_i16_lanes_checked(c: []mut i32, a: []i16, b: []i16, m: usize, k: usize, n: usize, nb: usize)
    requires m as int * n as int == c.len() as int
    requires m as int * k as int == a.len() as int
    requires k as int * n as int == b.len() as int
    requires nb >= 16
    panics if false
{
    for i in 0..m {
        mat_row_bound(i as int, m as int, n as int);
        mat_row_bound(i as int, m as int, k as int);
        let row = i * n;
        let arow = i * k;
        let mut j0: usize = 0;
        while j0 < n
            invariant j0 <= n
            decreases n - j0
        {
            let je = if n - j0 < nb {
                n
            } else {
                j0 + nb
            };
            let jv = je - (je - j0) % 16;
            for j in j0..je {
                c[row + j] = 0;
            }
            for p in 0..k {
                mat_row_bound(p as int, k as int, n as int);
                let x = a[arow + p] as i32;
                let xv = Simd::<i32, 16>::splat(x);
                let brow = p * n;
                let mut j = j0;
                while j < jv
                    invariant j0 <= j && j <= jv && jv <= je && je <= n && (jv - j) % 16 == 0
                    decreases jv - j
                {
                    let bv = simd::load::<i16, 16>(b, brow + j).widen::<i32>();
                    simd::store(c, row + j, xv.wrapping_mul(bv).wrapping_add(simd::load::<i32, 16>(c, row + j)));
                    j += 16;
                }
                while j < je
                    invariant j <= je && je <= n
                    decreases je - j
                {
                    c[row + j] = c[row + j].wrapping_add(x.wrapping_mul(b[brow + j]));
                    j += 1;
                }
            }
            j0 = je;
        }
    }
}

fn mul_i16_lanes(c: []mut i32, a: []i16, b: []i16, m: usize, k: usize, n: usize) {
    if fits(c.len(), m, n) && fits(a.len(), m, k) && fits(b.len(), k, n) {
        mul_i16_lanes_checked(c, a, b, m, k, n, l1d_strip_elems(4, 16));
    }
}

const fn mul_i8_lanes_checked(c: []mut i32, a: []i8, b: []i8, m: usize, k: usize, n: usize, nb: usize)
    requires m as int * n as int == c.len() as int
    requires m as int * k as int == a.len() as int
    requires k as int * n as int == b.len() as int
    requires nb >= 16
    panics if false
{
    for i in 0..m {
        mat_row_bound(i as int, m as int, n as int);
        mat_row_bound(i as int, m as int, k as int);
        let row = i * n;
        let arow = i * k;
        let mut j0: usize = 0;
        while j0 < n
            invariant j0 <= n
            decreases n - j0
        {
            let je = if n - j0 < nb {
                n
            } else {
                j0 + nb
            };
            let jv = je - (je - j0) % 16;
            for j in j0..je {
                c[row + j] = 0;
            }
            for p in 0..k {
                mat_row_bound(p as int, k as int, n as int);
                let x = a[arow + p] as i32;
                let xv = Simd::<i32, 16>::splat(x);
                let brow = p * n;
                let mut j = j0;
                while j < jv
                    invariant j0 <= j && j <= jv && jv <= je && je <= n && (jv - j) % 16 == 0
                    decreases jv - j
                {
                    let bv = simd::load::<i8, 16>(b, brow + j).widen::<i32>();
                    simd::store(c, row + j, xv.wrapping_mul(bv).wrapping_add(simd::load::<i32, 16>(c, row + j)));
                    j += 16;
                }
                while j < je
                    invariant j <= je && je <= n
                    decreases je - j
                {
                    c[row + j] = c[row + j].wrapping_add(x.wrapping_mul(b[brow + j]));
                    j += 1;
                }
            }
            j0 = je;
        }
    }
}

fn mul_i8_lanes(c: []mut i32, a: []i8, b: []i8, m: usize, k: usize, n: usize) {
    if fits(c.len(), m, n) && fits(a.len(), m, k) && fits(b.len(), k, n) {
        mul_i8_lanes_checked(c, a, b, m, k, n, l1d_strip_elems(4, 16));
    }
}

// `mul_i8_lanes` with the rows of `a` unsigned.
const fn mul_u8i8_lanes_checked(c: []mut i32, a: []u8, b: []i8, m: usize, k: usize, n: usize, nb: usize)
    requires m as int * n as int == c.len() as int
    requires m as int * k as int == a.len() as int
    requires k as int * n as int == b.len() as int
    requires nb >= 16
    panics if false
{
    for i in 0..m {
        mat_row_bound(i as int, m as int, n as int);
        mat_row_bound(i as int, m as int, k as int);
        let row = i * n;
        let arow = i * k;
        let mut j0: usize = 0;
        while j0 < n
            invariant j0 <= n
            decreases n - j0
        {
            let je = if n - j0 < nb {
                n
            } else {
                j0 + nb
            };
            let jv = je - (je - j0) % 16;
            for j in j0..je {
                c[row + j] = 0;
            }
            for p in 0..k {
                mat_row_bound(p as int, k as int, n as int);
                let x = a[arow + p] as i32;
                let xv = Simd::<i32, 16>::splat(x);
                let brow = p * n;
                let mut j = j0;
                while j < jv
                    invariant j0 <= j && j <= jv && jv <= je && je <= n && (jv - j) % 16 == 0
                    decreases jv - j
                {
                    let bv = simd::load::<i8, 16>(b, brow + j).widen::<i32>();
                    simd::store(c, row + j, xv.wrapping_mul(bv).wrapping_add(simd::load::<i32, 16>(c, row + j)));
                    j += 16;
                }
                while j < je
                    invariant j <= je && je <= n
                    decreases je - j
                {
                    c[row + j] = c[row + j].wrapping_add(x.wrapping_mul(b[brow + j]));
                    j += 1;
                }
            }
            j0 = je;
        }
    }
}

fn mul_u8i8_lanes(c: []mut i32, a: []u8, b: []i8, m: usize, k: usize, n: usize) {
    if fits(c.len(), m, n) && fits(a.len(), m, k) && fits(b.len(), k, n) {
        mul_u8i8_lanes_checked(c, a, b, m, k, n, l1d_strip_elems(4, 16));
    }
}

spec fn is_transposed_rect(d: Seq<f32>, s: Seq<f32>, m: int, n: int, r0: int, r1: int, c0: int, c1: int) bool {
    return forall i in r0..r1 { forall j in c0..c1 { d[j * m + i].to_bits() == s[i * n + j].to_bits() } };
}

lemma mat_mul_nonneg(a: int, b: int)
    requires a >= 0 && b >= 0
    ensures a * b >= 0
    decreases a
{
    if a > 0 {
        mat_mul_nonneg(a - 1, b);
    }
}

lemma mat_idx_ne(i1: int, j1: int, i2: int, j2: int, m: int)
    requires 0 <= i1 && i1 < m && 0 <= i2 && i2 < m
    requires i1 != i2 || j1 != j2
    ensures j1 * m + i1 != j2 * m + i2
{
    if j1 * m + i1 == j2 * m + i2 {
        if j1 < j2 {
            mat_mul_nonneg(j2 - j1 - 1, m);
            assert (j2 - j1) * m == (j2 - j1 - 1) * m + m by {};
        } else if j2 < j1 {
            mat_mul_nonneg(j1 - j2 - 1, m);
            assert (j1 - j2) * m == (j1 - j2 - 1) * m + m by {};
        }
    }
}

lemma transpose_row_keep(
    d0: Seq<f32>,
    d1: Seq<f32>,
    s: Seq<f32>,
    m: int,
    n: int,
    i: int,
    c0: int,
    c1: int,
    wi: int,
    wj: int,
    val: f32,
)
    requires 0 <= i && i < m && 0 <= c0 && c0 <= c1 && c1 <= n
    requires 0 <= wi && wi < m && 0 <= wj && wj < n
    requires !(i == wi && c0 <= wj && wj < c1)
    requires d0.len() == n * m && d1 == d0.update(wj * m + wi, val) && s.len() == m * n
    requires forall j in c0..c1 { d0[j * m + i].to_bits() == s[i * n + j].to_bits() }
    ensures forall j in c0..c1 { d1[j * m + i].to_bits() == s[i * n + j].to_bits() }
{
    mat_row_bound(wj, n, m);
    for j in c0..c1
        invariant forall jj in c0..j { d1[jj * m + i].to_bits() == s[i * n + jj].to_bits() }
    {
        mat_row_bound(j, n, m);
        mat_idx_ne(i, j, wi, wj, m);
        assert d1[j * m + i].to_bits() == d0[j * m + i].to_bits() by {};
    }
}

lemma transpose_rect_keep(
    d0: Seq<f32>,
    d1: Seq<f32>,
    s: Seq<f32>,
    m: int,
    n: int,
    r0: int,
    r1: int,
    c0: int,
    c1: int,
    wi: int,
    wj: int,
    val: f32,
)
    requires 0 <= r0 && r0 <= r1 && r1 <= m && 0 <= c0 && c0 <= c1 && c1 <= n
    requires 0 <= wi && wi < m && 0 <= wj && wj < n
    requires !(r0 <= wi && wi < r1 && c0 <= wj && wj < c1)
    requires d0.len() == n * m && d1 == d0.update(wj * m + wi, val) && s.len() == m * n
    requires is_transposed_rect(d0, s, m, n, r0, r1, c0, c1)
    ensures is_transposed_rect(d1, s, m, n, r0, r1, c0, c1)
{
    for i in r0..r1
        invariant is_transposed_rect(d1, s, m, n, r0, i, c0, c1)
    {
        transpose_row_keep(d0, d1, s, m, n, i, c0, c1, wi, wj, val);
    }
}

lemma transpose_rect_unit(d: Seq<f32>, s: Seq<f32>, m: int, n: int, i: int, j: int)
    requires 0 <= i && i < m && 0 <= j && j < n
    requires d[j * m + i].to_bits() == s[i * n + j].to_bits()
    ensures is_transposed_rect(d, s, m, n, i, i + 1, j, j + 1)
{}

lemma transpose_rect_merge_cols(d: Seq<f32>, s: Seq<f32>, m: int, n: int, r0: int, r1: int, c0: int, cm: int, c1: int)
    requires 0 <= r0 && r0 <= r1 && r1 <= m && 0 <= c0 && c0 <= cm && cm <= c1 && c1 <= n
    requires is_transposed_rect(d, s, m, n, r0, r1, c0, cm)
    requires is_transposed_rect(d, s, m, n, r0, r1, cm, c1)
    ensures is_transposed_rect(d, s, m, n, r0, r1, c0, c1)
{}

lemma transpose_rect_merge_rows(d: Seq<f32>, s: Seq<f32>, m: int, n: int, r0: int, rm: int, r1: int, c0: int, c1: int)
    requires 0 <= r0 && r0 <= rm && rm <= r1 && r1 <= m && 0 <= c0 && c0 <= c1 && c1 <= n
    requires is_transposed_rect(d, s, m, n, r0, rm, c0, c1)
    requires is_transposed_rect(d, s, m, n, rm, r1, c0, c1)
    ensures is_transposed_rect(d, s, m, n, r0, r1, c0, c1)
{}

// The portable transpose: blocks of `blk x blk` (cache-line-sized from `std::cpu::topology`) so source and
// destination rows stay in cache.
const fn transpose_f32_blocks_checked(dst: []mut f32, src: []f32, m: usize, n: usize, blk: usize)
    requires n as int * m as int == dst.len() as int
    requires m as int * n as int == src.len() as int
    requires blk >= 16
    ensures dst.view().len() == old(dst.view()).len()
    ensures is_transposed_rect(dst.view(), src.view(), m as int, n as int, 0, m as int, 0, n as int)
    panics if false
{
    if m == 0 || n == 0 {
        return;
    }
    let mut i0: usize = 0;
    while i0 < m
        invariant i0 <= m
        invariant dst.view().len() == old(dst.view()).len()
        invariant is_transposed_rect(dst.view(), src.view(), m as int, n as int, 0, i0 as int, 0, n as int)
        decreases m - i0
    {
        let ie = if m - i0 < blk {
            m
        } else {
            i0 + blk
        };
        let mut j0: usize = 0;
        while j0 < n
            invariant j0 <= n
            invariant dst.view().len() == old(dst.view()).len()
            invariant is_transposed_rect(dst.view(), src.view(), m as int, n as int, 0, i0 as int, 0, n as int)
            invariant is_transposed_rect(dst.view(), src.view(), m as int, n as int, i0 as int, ie as int, 0, j0 as int)
            decreases n - j0
        {
            let je = if n - j0 < blk {
                n
            } else {
                j0 + blk
            };
            for i in i0..ie
                invariant dst.view().len() == old(dst.view()).len()
                invariant is_transposed_rect(dst.view(), src.view(), m as int, n as int, 0, i0 as int, 0, n as int)
                invariant is_transposed_rect(
                    dst.view(),
                    src.view(),
                    m as int,
                    n as int,
                    i0 as int,
                    ie as int,
                    0,
                    j0 as int,
                )
                invariant is_transposed_rect(
                    dst.view(),
                    src.view(),
                    m as int,
                    n as int,
                    i0 as int,
                    i as int,
                    j0 as int,
                    je as int,
                )
            {
                mat_row_bound(i as int, m as int, n as int);
                let srow = i * n;
                for j in j0..je
                    invariant dst.view().len() == old(dst.view()).len()
                    invariant is_transposed_rect(dst.view(), src.view(), m as int, n as int, 0, i0 as int, 0, n as int)
                    invariant is_transposed_rect(
                        dst.view(),
                        src.view(),
                        m as int,
                        n as int,
                        i0 as int,
                        ie as int,
                        0,
                        j0 as int,
                    )
                    invariant is_transposed_rect(
                        dst.view(),
                        src.view(),
                        m as int,
                        n as int,
                        i0 as int,
                        i as int,
                        j0 as int,
                        je as int,
                    )
                    invariant is_transposed_rect(
                        dst.view(),
                        src.view(),
                        m as int,
                        n as int,
                        i as int,
                        i as int + 1,
                        j0 as int,
                        j as int,
                    )
                {
                    mat_row_bound(j as int, n as int, m as int);
                    ghost let d0 = dst.view();
                    let di = j * m + i;
                    let val = src[srow + j];
                    dst[di] = val;
                    transpose_rect_keep(
                        d0,
                        dst.view(),
                        src.view(),
                        m as int,
                        n as int,
                        0,
                        i0 as int,
                        0,
                        n as int,
                        i as int,
                        j as int,
                        val,
                    );
                    transpose_rect_keep(
                        d0,
                        dst.view(),
                        src.view(),
                        m as int,
                        n as int,
                        i0 as int,
                        ie as int,
                        0,
                        j0 as int,
                        i as int,
                        j as int,
                        val,
                    );
                    transpose_rect_keep(
                        d0,
                        dst.view(),
                        src.view(),
                        m as int,
                        n as int,
                        i0 as int,
                        i as int,
                        j0 as int,
                        je as int,
                        i as int,
                        j as int,
                        val,
                    );
                    transpose_rect_keep(
                        d0,
                        dst.view(),
                        src.view(),
                        m as int,
                        n as int,
                        i as int,
                        i as int + 1,
                        j0 as int,
                        j as int,
                        i as int,
                        j as int,
                        val,
                    );
                    transpose_rect_unit(dst.view(), src.view(), m as int, n as int, i as int, j as int);
                    transpose_rect_merge_cols(
                        dst.view(),
                        src.view(),
                        m as int,
                        n as int,
                        i as int,
                        i as int + 1,
                        j0 as int,
                        j as int,
                        j as int + 1,
                    );
                }
                transpose_rect_merge_rows(
                    dst.view(),
                    src.view(),
                    m as int,
                    n as int,
                    i0 as int,
                    i as int,
                    i as int + 1,
                    j0 as int,
                    je as int,
                );
            }
            transpose_rect_merge_cols(
                dst.view(),
                src.view(),
                m as int,
                n as int,
                i0 as int,
                ie as int,
                0,
                j0 as int,
                je as int,
            );
            j0 = je;
        }
        transpose_rect_merge_rows(dst.view(), src.view(), m as int, n as int, 0, i0 as int, ie as int, 0, n as int);
        i0 = ie;
    }
}

// Streaming 16x16 tiled transpose for matrices whose output exceeds LLC per core on targets without
// Apple Silicon's write-allocate streaming heuristics: gathers each 16x16 source tile into L1 and
// streams 16-byte-aligned output rows via `simd::store_nt` + `simd::sfence`.
@platform(linux | android | windows)
fn transpose_f32_nt(dst: []mut f32, src: []f32, m: usize, n: usize) {
    let mut tile: [f32; 256] = [0.0f32; 256];
    let mut i0: usize = 0;
    while i0 < m {
        let ie = if i0 + 16 < m {
            i0 + 16
        } else {
            m
        };
        let rows = ie - i0;
        let mut j0: usize = 0;
        while j0 < n {
            let je = if j0 + 16 < n {
                j0 + 16
            } else {
                n
            };
            let cols = je - j0;
            for r in 0..rows {
                let srow = (i0 + r) * n + j0;
                for c in 0..cols {
                    tile[c * 16 + r] = src[srow + c];
                }
            }
            for c in 0..cols {
                let drow = (j0 + c) * m + i0;
                let mut r: usize = 0;
                let dp = unsafe (dst.as_mut_ptr() + drow);
                let aligned = (dp as usize & 15) == 0;
                while r + 4 <= rows {
                    let v = unsafe simd::load_unaligned::<f32, 4>(&tile[c * 16 + r]);
                    if aligned {
                        unsafe simd::store_nt::<f32, 4>(dp + r, v);
                    } else {
                        unsafe simd::store_unaligned::<f32, 4>(dp + r, v);
                    }
                    r += 4;
                }
                while r < rows {
                    dst[drow + r] = tile[c * 16 + r];
                    r += 1;
                }
            }
            j0 = je;
        }
        i0 = ie;
    }
    simd::sfence();
}

@platform(linux | android | windows)
fn transpose_f32_blocks(dst: []mut f32, src: []f32, m: usize, n: usize) {
    if fits(dst.len(), n, m) && fits(src.len(), m, n) {
        let llc = topo::llc_bytes_per_core();
        if m >= 16 && n >= 16 && llc > 0 && dst.len() > llc / 4 {
            transpose_f32_nt(dst, src, m, n);
            return;
        }
        transpose_f32_blocks_checked(dst, src, m, n, transpose_block_size());
    }
}

@platform(macos | ios | wasm)
fn transpose_f32_blocks(dst: []mut f32, src: []f32, m: usize, n: usize) {
    if fits(dst.len(), n, m) && fits(src.len(), m, n) {
        transpose_f32_blocks_checked(dst, src, m, n, transpose_block_size());
    }
}
