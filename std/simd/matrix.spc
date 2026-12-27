// Matrix products and transpose over row-major slices (`f32`, `f64`, `f16`, `bf16`, `i8`, `u8`, `i16`).
// Dispatches at run time to AArch64 SME2/Dotprod, x86-64 AMX, or blocked portable `Simd` kernels (`--simd-dispatch`).
// Every backend produces bit-identical output (NaN payloads aside): element `(i, j)` is the ordered FMA
// chain over `p = 0..k` from `+0.0`, with `f16` and `bf16` inputs widened exactly to `f32`.
import atomic;
import std::cpu;
import std::cpu::detect as detect;
import std::cpu::topology as topo;
import std::spec::seq as *;
import std::simd;
import stdlib;
import sc_sme;
import sc_amx;

/// Compute row-major `c = a * b` for `m x k` matrix `a` and `k x n` matrix `b` into `m x n` matrix `c`.
///
/// Panics: `c.len() != m * n`, `a.len() != m * k`, or `b.len() != k * n` (or any product overflows `usize`).
///
/// ```superc
/// # import std::simd::matrix;
/// # fn main() i32 {
/// let a: [f32; 4] = [1.0, 2.0, 3.0, 4.0];
/// let b: [f32; 4] = [2.0, 0.0, 1.0, 2.0];
/// let mut c: [f32; 4] = [0.0; 4];
/// matrix::mul_f32(c, a, b, 2, 2, 2);
/// assert(c[0] == 4.0 && c[3] == 8.0);
/// # return 0;
/// # }
/// ```
pub fn mul_f32(c: []mut f32, a: []f32, b: []f32, m: usize, k: usize, n: usize) {
    if !fits(c.len(), m, n) || !fits(a.len(), m, k) || !fits(b.len(), k, n) {
        panic("matrix::mul_f32: a slice's length is not its matrix's element count");
    }
    mul_f32_on(c, a, b, m, k, n);
}

/// Accumulate row-major `c += a * b` for `m x k` matrix `a` and `k x n` matrix `b` into `m x n` matrix `c`.
///
/// Panics: `c.len() != m * n`, `a.len() != m * k`, or `b.len() != k * n` (or any product overflows `usize`).
pub fn mul_add_f32(c: []mut f32, a: []f32, b: []f32, m: usize, k: usize, n: usize) {
    if !fits(c.len(), m, n) || !fits(a.len(), m, k) || !fits(b.len(), k, n) {
        panic("matrix::mul_add_f32: a slice's length is not its matrix's element count");
    }
    mul_add_f32_on(c, a, b, m, k, n);
}

/// Compute row-major `c = a * b` with signed `i8` inputs accumulated modulo `2^32` into `i32`.
///
/// Panics: `c.len() != m * n`, `a.len() != m * k`, or `b.len() != k * n` (or any product overflows `usize`).
pub fn mul_i8(c: []mut i32, a: []i8, b: []i8, m: usize, k: usize, n: usize) {
    if !fits(c.len(), m, n) || !fits(a.len(), m, k) || !fits(b.len(), k, n) {
        panic("matrix::mul_i8: a slice's length is not its matrix's element count");
    }
    mul_i8_on(c, a, b, m, k, n);
}

/// Compute row-major `c = a * b` with signed `i16` inputs accumulated modulo `2^32` into `i32`.
///
/// Panics: `c.len() != m * n`, `a.len() != m * k`, or `b.len() != k * n` (or any product overflows `usize`).
pub fn mul_i16(c: []mut i32, a: []i16, b: []i16, m: usize, k: usize, n: usize) {
    if !fits(c.len(), m, n) || !fits(a.len(), m, k) || !fits(b.len(), k, n) {
        panic("matrix::mul_i16: a slice's length is not its matrix's element count");
    }
    mul_i16_on(c, a, b, m, k, n);
}

/// Compute row-major `c = a * b` with unsigned `u8` `a` and signed `i8` `b` accumulated modulo `2^32` into `i32`.
///
/// Panics: `c.len() != m * n`, `a.len() != m * k`, or `b.len() != k * n` (or any product overflows `usize`).
pub fn mul_u8i8(c: []mut i32, a: []u8, b: []i8, m: usize, k: usize, n: usize) {
    if !fits(c.len(), m, n) || !fits(a.len(), m, k) || !fits(b.len(), k, n) {
        panic("matrix::mul_u8i8: a slice's length is not its matrix's element count");
    }
    mul_u8i8_on(c, a, b, m, k, n);
}

/// Transpose row-major `m x n` matrix `src` into `n x m` matrix `dst`.
///
/// Panics: `dst.len() != n * m` or `src.len() != m * n` (or `m * n` overflows `usize`).
pub fn transpose_f32(dst: []mut f32, src: []f32, m: usize, n: usize) {
    if !fits(dst.len(), n, m) || !fits(src.len(), m, n) {
        panic("matrix::transpose_f32: a slice's length is not its matrix's element count");
    }
    transpose_f32_on(dst, src, m, n);
}

/// Compute row-major `c = a * b` widening `f16` inputs exactly to `f32` before ordered FMA accumulation.
///
/// Panics: `c.len() != m * n`, `a.len() != m * k`, or `b.len() != k * n` (or any product overflows `usize`).
pub fn mul_f16(c: []mut f32, a: []f16, b: []f16, m: usize, k: usize, n: usize) {
    if !fits(c.len(), m, n) || !fits(a.len(), m, k) || !fits(b.len(), k, n) {
        panic("matrix::mul_f16: a slice's length is not its matrix's element count");
    }
    mul_f16_on(c, a, b, m, k, n);
}

/// Compute row-major `c = a * b` widening `bf16` inputs exactly to `f32` before ordered FMA accumulation.
///
/// Panics: `c.len() != m * n`, `a.len() != m * k`, or `b.len() != k * n` (or any product overflows `usize`).
pub fn mul_bf16(c: []mut f32, a: []bf16, b: []bf16, m: usize, k: usize, n: usize) {
    if !fits(c.len(), m, n) || !fits(a.len(), m, k) || !fits(b.len(), k, n) {
        panic("matrix::mul_bf16: a slice's length is not its matrix's element count");
    }
    mul_bf16_on(c, a, b, m, k, n);
}

/// Compute row-major `c = a * b` for `m x k` matrix `a` and `k x n` matrix `b` into `m x n` `f64` matrix `c`.
///
/// Panics: `c.len() != m * n`, `a.len() != m * k`, or `b.len() != k * n` (or any product overflows `usize`).
pub fn mul_f64(c: []mut f64, a: []f64, b: []f64, m: usize, k: usize, n: usize) {
    if !fits(c.len(), m, n) || !fits(a.len(), m, k) || !fits(b.len(), k, n) {
        panic("matrix::mul_f64: a slice's length is not its matrix's element count");
    }
    mul_f64_on(c, a, b, m, k, n);
}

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
        &mut MUL_F32,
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
        &mut MUL_ADD_F32,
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
        &mut MUL_I16,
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
        &mut MUL_F64,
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
    let f = unsafe detect::dispatch::<fn([]mut i32, []i8, []i8, usize, usize, usize), 2>(
        &mut MUL_I8,
        [(cpu::Feature::Sme2, mul_i8_sme), (cpu::Feature::Dotprod, mul_i8_dotprod)],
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
        &mut TRANSPOSE_F32,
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
    let f = unsafe detect::dispatch::<fn([]mut i32, []u8, []i8, usize, usize, usize), 2>(
        &mut MUL_U8I8,
        [(cpu::Feature::Sme2, mul_u8i8_sme), (cpu::Feature::Dotprod, mul_u8i8_dotprod)],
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
        &mut MUL_F16,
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
        &mut MUL_BF16,
        [(cpu::Feature::Sme2, mul_bf16_sme)],
        mul_widened::<8, 7>,
    );
    f(c, a, b, m, k, n);
}

@arch(!aarch64)
fn mul_bf16_on(c: []mut f32, a: []bf16, b: []bf16, m: usize, k: usize, n: usize) {
    mul_widened::<8, 7>(c, a, b, m, k, n);
}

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

static mut CACHE_STATE: usize = 0;
static mut CACHE_L1D: usize = 32768;
static mut CACHE_LINE: usize = 64;
static mut CACHE_LLC_CORE: usize = 0;

struct CacheSizes {
    l1d: usize,
    line: usize,
    llc_core: usize,
}

fn cache_sizes() CacheSizes {
    if unsafe atomic::load_usize(&CACHE_STATE, 1) == 2 {
        return unsafe CacheSizes { l1d: CACHE_L1D, line: CACHE_LINE, llc_core: CACHE_LLC_CORE };
    }
    let t = topo::topology();
    let s = CacheSizes { l1d: t.l1d.size_bytes, line: t.cache_line_size, llc_core: t.llc_bytes_per_core() };
    if unsafe atomic::cas_usize(&mut CACHE_STATE, 0, 1, false, 1, 0) {
        unsafe {
            CACHE_L1D = s.l1d;
            CACHE_LINE = s.line;
            CACHE_LLC_CORE = s.llc_core;
            atomic::store_usize(&mut CACHE_STATE, 2, 2);
        }
    }
    return s;
}

fn l1d_strip_elems(elem_bytes: usize, vec_lanes: usize) usize
    requires elem_bytes > 0 && vec_lanes > 0
    ensures |r| r >= vec_lanes
    panics if true
{
    let l1d = cache_sizes().l1d;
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

fn transpose_block_size() usize
    ensures |r| r >= 16
    panics if true
{
    let cl = cache_sizes().line / 4;
    if cl >= 32 {
        return 32;
    }
    return 16;
}

const F32_MC: usize = 128;
const F32_KC: usize = 256;
const F32_NC: usize = 512;
const F64_MC: usize = 96;
const F64_KC: usize = 256;
const F64_NC: usize = 256;
const I16_MC: usize = 128;
const I16_KC: usize = 256;
const I16_NC: usize = 512;

@noinline
unsafe const fn micro_f32_4x16(a: *const f32, b: *const f32, c: *mut f32, ldc: usize, kc: usize, zero: bool) {
    let mut c0 = Simd::<f32, 16>::splat(0.0);
    let mut c1 = Simd::<f32, 16>::splat(0.0);
    let mut c2 = Simd::<f32, 16>::splat(0.0);
    let mut c3 = Simd::<f32, 16>::splat(0.0);
    let c1p = c + ldc;
    let c2p = c1p + ldc;
    let c3p = c2p + ldc;
    if !zero {
        c0 = simd::load_unaligned::<f32, 16>(c);
        c1 = simd::load_unaligned::<f32, 16>(c1p);
        c2 = simd::load_unaligned::<f32, 16>(c2p);
        c3 = simd::load_unaligned::<f32, 16>(c3p);
    }
    let mut ap = a;
    let mut bp = b;
    for _ in 0..kc {
        let bv = simd::load_unaligned::<f32, 16>(bp);
        c0 = Simd::<f32, 16>::splat(*ap).fma(bv, c0);
        c1 = Simd::<f32, 16>::splat(*(ap + 1)).fma(bv, c1);
        c2 = Simd::<f32, 16>::splat(*(ap + 2)).fma(bv, c2);
        c3 = Simd::<f32, 16>::splat(*(ap + 3)).fma(bv, c3);
        ap = ap + 4;
        bp = bp + 16;
    }
    simd::store_unaligned::<f32, 16>(c, c0);
    simd::store_unaligned::<f32, 16>(c1p, c1);
    simd::store_unaligned::<f32, 16>(c2p, c2);
    simd::store_unaligned::<f32, 16>(c3p, c3);
}

unsafe const fn micro_f32_4x16_edge(
    a: *const f32,
    b: *const f32,
    c: *mut f32,
    ldc: usize,
    kc: usize,
    mr: usize,
    nr: usize,
    zero: bool,
) {
    let mut tmp: [f32; 64] = [0.0; 64];
    if !zero {
        for r in 0..mr {
            let src = c + r * ldc;
            for j in 0..nr {
                tmp[r * 16 + j] = *(src + j);
            }
        }
    }
    micro_f32_4x16(a, b, &mut tmp[0], 16, kc, zero);
    for r in 0..mr {
        let dst = c + r * ldc;
        for j in 0..nr {
            *(dst + j) = tmp[r * 16 + j];
        }
    }
}

unsafe const fn pack_a_f32(dst: *mut f32, src: *const f32, k_stride: usize, mc: usize, kc: usize) {
    let mut out = dst;
    let mut ir: usize = 0;
    while ir + 4 <= mc {
        let r0 = src + ir * k_stride;
        let r1 = r0 + k_stride;
        let r2 = r1 + k_stride;
        let r3 = r2 + k_stride;
        for p in 0..kc {
            *out = *(r0 + p);
            *(out + 1) = *(r1 + p);
            *(out + 2) = *(r2 + p);
            *(out + 3) = *(r3 + p);
            out = out + 4;
        }
        ir += 4;
    }
    if ir < mc {
        let mr = mc - ir;
        for p in 0..kc {
            for r in 0..mr {
                *(out + r) = *(src + (ir + r) * k_stride + p);
            }
            for r in mr..4 {
                *(out + r) = 0.0;
            }
            out = out + 4;
        }
    }
}

unsafe const fn pack_b_f32(dst: *mut f32, src: *const f32, n_stride: usize, kc: usize, nc: usize) {
    let mut out = dst;
    let mut jr: usize = 0;
    while jr + 16 <= nc {
        let mut s = src + jr;
        for _ in 0..kc {
            simd::store_unaligned::<f32, 16>(out, simd::load_unaligned::<f32, 16>(s));
            out = out + 16;
            s = s + n_stride;
        }
        jr += 16;
    }
    if jr < nc {
        let nr = nc - jr;
        let mut s = src + jr;
        for _ in 0..kc {
            for j in 0..nr {
                *(out + j) = *(s + j);
            }
            for j in nr..16 {
                *(out + j) = 0.0;
            }
            out = out + 16;
            s = s + n_stride;
        }
    }
}

@noinline
unsafe const fn fma_row1_f32_strip(
    c: *mut f32,
    a: *const f32,
    b: *const f32,
    k: usize,
    n: usize,
    j0: usize,
    je: usize,
    zero: bool,
) {
    let jv = je - (je - j0) % 16;
    if zero {
        let z = Simd::<f32, 16>::splat(0.0);
        let mut j = j0;
        while j < jv {
            simd::store_unaligned::<f32, 16>(c + j, z);
            j += 16;
        }
        while j < je {
            *(c + j) = 0.0;
            j += 1;
        }
    }
    let mut p: usize = 0;
    let mut b0 = b + j0;
    while p + 4 <= k {
        let b1 = b0 + n;
        let b2 = b1 + n;
        let b3 = b2 + n;
        let a0 = *(a + p);
        let a1 = *(a + p + 1);
        let a2 = *(a + p + 2);
        let a3 = *(a + p + 3);
        let v0 = Simd::<f32, 16>::splat(a0);
        let v1 = Simd::<f32, 16>::splat(a1);
        let v2 = Simd::<f32, 16>::splat(a2);
        let v3 = Simd::<f32, 16>::splat(a3);
        let mut off: usize = 0;
        let mut j = j0;
        while j < jv {
            let mut acc = simd::load_unaligned::<f32, 16>(c + j);
            acc = v0.fma(simd::load_unaligned::<f32, 16>(b0 + off), acc);
            acc = v1.fma(simd::load_unaligned::<f32, 16>(b1 + off), acc);
            acc = v2.fma(simd::load_unaligned::<f32, 16>(b2 + off), acc);
            acc = v3.fma(simd::load_unaligned::<f32, 16>(b3 + off), acc);
            simd::store_unaligned::<f32, 16>(c + j, acc);
            off += 16;
            j += 16;
        }
        while j < je {
            let mut acc = *(c + j);
            acc = a0.mul_add(*(b0 + off), acc);
            acc = a1.mul_add(*(b1 + off), acc);
            acc = a2.mul_add(*(b2 + off), acc);
            acc = a3.mul_add(*(b3 + off), acc);
            *(c + j) = acc;
            off += 1;
            j += 1;
        }
        b0 = b3 + n;
        p += 4;
    }
    while p < k {
        let a0 = *(a + p);
        let v0 = Simd::<f32, 16>::splat(a0);
        let mut off: usize = 0;
        let mut j = j0;
        while j < jv {
            let acc = v0.fma(simd::load_unaligned::<f32, 16>(b0 + off), simd::load_unaligned::<f32, 16>(c + j));
            simd::store_unaligned::<f32, 16>(c + j, acc);
            off += 16;
            j += 16;
        }
        while j < je {
            *(c + j) = a0.mul_add(*(b0 + off), *(c + j));
            off += 1;
            j += 1;
        }
        b0 = b0 + n;
        p += 1;
    }
}

unsafe fn fma_row1_f32(c: *mut f32, a: *const f32, b: *const f32, k: usize, n: usize, zero: bool) {
    if n <= 64 {
        let mut j: usize = 0;
        while j + 16 <= n {
            let mut acc = if zero {
                Simd::<f32, 16>::splat(0.0)
            } else {
                simd::load_unaligned::<f32, 16>(c + j)
            };
            let mut bp = b + j;
            for p in 0..k {
                acc = Simd::<f32, 16>::splat(*(a + p)).fma(simd::load_unaligned::<f32, 16>(bp), acc);
                bp = bp + n;
            }
            simd::store_unaligned::<f32, 16>(c + j, acc);
            j += 16;
        }
        while j < n {
            let mut acc: f32 = if zero {
                0.0
            } else {
                *(c + j)
            };
            let mut bp = b + j;
            for p in 0..k {
                acc = (*(a + p)).mul_add(*bp, acc);
                bp = bp + n;
            }
            *(c + j) = acc;
            j += 1;
        }
        return;
    }
    let nb: usize = 2048;
    let mut j0: usize = 0;
    while j0 < n {
        let je = if n - j0 < nb {
            n
        } else {
            j0 + nb
        };
        fma_row1_f32_strip(c, a, b, k, n, j0, je, zero);
        j0 = je;
    }
}

unsafe fn gemm_f32_buf(
    c: *mut f32,
    a: *const f32,
    b: *const f32,
    m: usize,
    k: usize,
    n: usize,
    zero: bool,
    pa: *mut f32,
    pb: *mut f32,
) {
    let mut jc: usize = 0;
    while jc < n {
        let nc = if n - jc < F32_NC {
            n - jc
        } else {
            F32_NC
        };
        let mut pc: usize = 0;
        while pc < k {
            let kc = if k - pc < F32_KC {
                k - pc
            } else {
                F32_KC
            };
            let z = zero && pc == 0;
            pack_b_f32(pb, b + pc * n + jc, n, kc, nc);
            let mut ic: usize = 0;
            while ic < m {
                let mc = if m - ic < F32_MC {
                    m - ic
                } else {
                    F32_MC
                };
                pack_a_f32(pa, a + ic * k + pc, k, mc, kc);
                let mut jr: usize = 0;
                while jr < nc {
                    let nr = if nc - jr < 16 {
                        nc - jr
                    } else {
                        16
                    };
                    let b_panel = pb + jr * kc;
                    let mut ir: usize = 0;
                    while ir < mc {
                        let mr = if mc - ir < 4 {
                            mc - ir
                        } else {
                            4
                        };
                        let a_panel = pa + ir * kc;
                        let c_tile = c + (ic + ir) * n + jc + jr;
                        if mr == 4 && nr == 16 {
                            micro_f32_4x16(a_panel, b_panel, c_tile, n, kc, z);
                        } else {
                            micro_f32_4x16_edge(a_panel, b_panel, c_tile, n, kc, mr, nr, z);
                        }
                        ir += 4;
                    }
                    jr += 16;
                }
                ic += F32_MC;
            }
            pc += F32_KC;
        }
        jc += F32_NC;
    }
}

fn gemm_f32(c: []mut f32, a: []f32, b: []f32, m: usize, k: usize, n: usize, zero: bool) {
    if !fits(c.len(), m, n) || !fits(a.len(), m, k) || !fits(b.len(), k, n) {
        return;
    }
    if m == 0 || n == 0 {
        return;
    }
    if k == 0 {
        if zero {
            for idx in 0..m * n {
                c[idx] = 0.0;
            }
        }
        return;
    }
    if m == 1 {
        unsafe fma_row1_f32(c.as_mut_ptr(), a.as_ptr(), b.as_ptr(), k, n, zero);
        return;
    }
    let mc_max = if m < F32_MC {
        (m + 3) / 4 * 4
    } else {
        F32_MC
    };
    let kc_max = if k < F32_KC {
        k
    } else {
        F32_KC
    };
    let nc_max = if n < F32_NC {
        (n + 15) / 16 * 16
    } else {
        F32_NC
    };
    let a_elems = mc_max * kc_max;
    let total = a_elems + kc_max * nc_max;
    if total <= 512 {
        let mut stack_buf: [f32; 512] = [0.0; 512];
        unsafe gemm_f32_buf(
            c.as_mut_ptr(),
            a.as_ptr(),
            b.as_ptr(),
            m,
            k,
            n,
            zero,
            &mut stack_buf[0],
            &mut stack_buf[a_elems],
        );
        return;
    }
    if total <= 4096 {
        let mut stack_buf: [f32; 4096] = [0.0; 4096];
        unsafe gemm_f32_buf(
            c.as_mut_ptr(),
            a.as_ptr(),
            b.as_ptr(),
            m,
            k,
            n,
            zero,
            &mut stack_buf[0],
            &mut stack_buf[a_elems],
        );
        return;
    }
    let raw = (unsafe stdlib::malloc(total * 4)) as *mut f32;
    if raw == null {
        fma_rows_f32(c, a, b, m, k, n, zero, l1d_strip_elems(4, 16));
        return;
    }
    unsafe gemm_f32_buf(c.as_mut_ptr(), a.as_ptr(), b.as_ptr(), m, k, n, zero, raw, raw + a_elems);
    unsafe stdlib::free(raw);
}

fn mul_f32_lanes(c: []mut f32, a: []f32, b: []f32, m: usize, k: usize, n: usize) {
    gemm_f32(c, a, b, m, k, n, true);
}

fn mul_add_f32_lanes(c: []mut f32, a: []f32, b: []f32, m: usize, k: usize, n: usize) {
    gemm_f32(c, a, b, m, k, n, false);
}

@noinline
unsafe const fn micro_f64_4x8(a: *const f64, b: *const f64, c: *mut f64, ldc: usize, kc: usize, zero: bool) {
    let mut c0 = Simd::<f64, 8>::splat(0.0);
    let mut c1 = Simd::<f64, 8>::splat(0.0);
    let mut c2 = Simd::<f64, 8>::splat(0.0);
    let mut c3 = Simd::<f64, 8>::splat(0.0);
    let c1p = c + ldc;
    let c2p = c1p + ldc;
    let c3p = c2p + ldc;
    if !zero {
        c0 = simd::load_unaligned::<f64, 8>(c);
        c1 = simd::load_unaligned::<f64, 8>(c1p);
        c2 = simd::load_unaligned::<f64, 8>(c2p);
        c3 = simd::load_unaligned::<f64, 8>(c3p);
    }
    let mut ap = a;
    let mut bp = b;
    for _ in 0..kc {
        let bv = simd::load_unaligned::<f64, 8>(bp);
        c0 = Simd::<f64, 8>::splat(*ap).fma(bv, c0);
        c1 = Simd::<f64, 8>::splat(*(ap + 1)).fma(bv, c1);
        c2 = Simd::<f64, 8>::splat(*(ap + 2)).fma(bv, c2);
        c3 = Simd::<f64, 8>::splat(*(ap + 3)).fma(bv, c3);
        ap = ap + 4;
        bp = bp + 8;
    }
    simd::store_unaligned::<f64, 8>(c, c0);
    simd::store_unaligned::<f64, 8>(c1p, c1);
    simd::store_unaligned::<f64, 8>(c2p, c2);
    simd::store_unaligned::<f64, 8>(c3p, c3);
}

unsafe const fn micro_f64_4x8_edge(
    a: *const f64,
    b: *const f64,
    c: *mut f64,
    ldc: usize,
    kc: usize,
    mr: usize,
    nr: usize,
    zero: bool,
) {
    let mut tmp: [f64; 32] = [0.0; 32];
    if !zero {
        for r in 0..mr {
            let src = c + r * ldc;
            for j in 0..nr {
                tmp[r * 8 + j] = *(src + j);
            }
        }
    }
    micro_f64_4x8(a, b, &mut tmp[0], 8, kc, zero);
    for r in 0..mr {
        let dst = c + r * ldc;
        for j in 0..nr {
            *(dst + j) = tmp[r * 8 + j];
        }
    }
}

unsafe const fn pack_a_f64(dst: *mut f64, src: *const f64, k_stride: usize, mc: usize, kc: usize) {
    let mut out = dst;
    let mut ir: usize = 0;
    while ir + 4 <= mc {
        let r0 = src + ir * k_stride;
        let r1 = r0 + k_stride;
        let r2 = r1 + k_stride;
        let r3 = r2 + k_stride;
        for p in 0..kc {
            *out = *(r0 + p);
            *(out + 1) = *(r1 + p);
            *(out + 2) = *(r2 + p);
            *(out + 3) = *(r3 + p);
            out = out + 4;
        }
        ir += 4;
    }
    if ir < mc {
        let mr = mc - ir;
        for p in 0..kc {
            for r in 0..mr {
                *(out + r) = *(src + (ir + r) * k_stride + p);
            }
            for r in mr..4 {
                *(out + r) = 0.0;
            }
            out = out + 4;
        }
    }
}

unsafe const fn pack_b_f64(dst: *mut f64, src: *const f64, n_stride: usize, kc: usize, nc: usize) {
    let mut out = dst;
    let mut jr: usize = 0;
    while jr + 8 <= nc {
        let mut s = src + jr;
        for _ in 0..kc {
            simd::store_unaligned::<f64, 8>(out, simd::load_unaligned::<f64, 8>(s));
            out = out + 8;
            s = s + n_stride;
        }
        jr += 8;
    }
    if jr < nc {
        let nr = nc - jr;
        let mut s = src + jr;
        for _ in 0..kc {
            for j in 0..nr {
                *(out + j) = *(s + j);
            }
            for j in nr..8 {
                *(out + j) = 0.0;
            }
            out = out + 8;
            s = s + n_stride;
        }
    }
}

@noinline
unsafe const fn mul_row1_f64_strip(c: *mut f64, a: *const f64, b: *const f64, k: usize, n: usize, j0: usize, je: usize) {
    let jv = je - (je - j0) % 8;
    let z = Simd::<f64, 8>::splat(0.0);
    let mut j = j0;
    while j < jv {
        simd::store_unaligned::<f64, 8>(c + j, z);
        j += 8;
    }
    while j < je {
        *(c + j) = 0.0;
        j += 1;
    }
    let mut p: usize = 0;
    let mut b0 = b + j0;
    while p + 4 <= k {
        let b1 = b0 + n;
        let b2 = b1 + n;
        let b3 = b2 + n;
        let a0 = *(a + p);
        let a1 = *(a + p + 1);
        let a2 = *(a + p + 2);
        let a3 = *(a + p + 3);
        let v0 = Simd::<f64, 8>::splat(a0);
        let v1 = Simd::<f64, 8>::splat(a1);
        let v2 = Simd::<f64, 8>::splat(a2);
        let v3 = Simd::<f64, 8>::splat(a3);
        let mut off: usize = 0;
        let mut jj = j0;
        while jj < jv {
            let mut acc = simd::load_unaligned::<f64, 8>(c + jj);
            acc = v0.fma(simd::load_unaligned::<f64, 8>(b0 + off), acc);
            acc = v1.fma(simd::load_unaligned::<f64, 8>(b1 + off), acc);
            acc = v2.fma(simd::load_unaligned::<f64, 8>(b2 + off), acc);
            acc = v3.fma(simd::load_unaligned::<f64, 8>(b3 + off), acc);
            simd::store_unaligned::<f64, 8>(c + jj, acc);
            off += 8;
            jj += 8;
        }
        while jj < je {
            let mut acc = *(c + jj);
            acc = a0.mul_add(*(b0 + off), acc);
            acc = a1.mul_add(*(b1 + off), acc);
            acc = a2.mul_add(*(b2 + off), acc);
            acc = a3.mul_add(*(b3 + off), acc);
            *(c + jj) = acc;
            off += 1;
            jj += 1;
        }
        b0 = b3 + n;
        p += 4;
    }
    while p < k {
        let a0 = *(a + p);
        let v0 = Simd::<f64, 8>::splat(a0);
        let mut off: usize = 0;
        let mut jj = j0;
        while jj < jv {
            let acc = v0.fma(simd::load_unaligned::<f64, 8>(b0 + off), simd::load_unaligned::<f64, 8>(c + jj));
            simd::store_unaligned::<f64, 8>(c + jj, acc);
            off += 8;
            jj += 8;
        }
        while jj < je {
            *(c + jj) = a0.mul_add(*(b0 + off), *(c + jj));
            off += 1;
            jj += 1;
        }
        b0 = b0 + n;
        p += 1;
    }
}

unsafe const fn mul_row1_f64(c: *mut f64, a: *const f64, b: *const f64, k: usize, n: usize) {
    if n <= 32 {
        let mut j: usize = 0;
        while j + 8 <= n {
            let mut acc = Simd::<f64, 8>::splat(0.0);
            let mut bp = b + j;
            for p in 0..k {
                acc = Simd::<f64, 8>::splat(*(a + p)).fma(simd::load_unaligned::<f64, 8>(bp), acc);
                bp = bp + n;
            }
            simd::store_unaligned::<f64, 8>(c + j, acc);
            j += 8;
        }
        while j < n {
            let mut acc: f64 = 0.0;
            let mut bp = b + j;
            for p in 0..k {
                acc = (*(a + p)).mul_add(*bp, acc);
                bp = bp + n;
            }
            *(c + j) = acc;
            j += 1;
        }
        return;
    }
    let nb: usize = 1024;
    let mut j0: usize = 0;
    while j0 < n {
        let je = if n - j0 < nb {
            n
        } else {
            j0 + nb
        };
        mul_row1_f64_strip(c, a, b, k, n, j0, je);
        j0 = je;
    }
}

unsafe fn gemm_f64_buf(
    c: *mut f64,
    a: *const f64,
    b: *const f64,
    m: usize,
    k: usize,
    n: usize,
    pa: *mut f64,
    pb: *mut f64,
) {
    let mut jc: usize = 0;
    while jc < n {
        let nc = if n - jc < F64_NC {
            n - jc
        } else {
            F64_NC
        };
        let mut pc: usize = 0;
        while pc < k {
            let kc = if k - pc < F64_KC {
                k - pc
            } else {
                F64_KC
            };
            let z = pc == 0;
            pack_b_f64(pb, b + pc * n + jc, n, kc, nc);
            let mut ic: usize = 0;
            while ic < m {
                let mc = if m - ic < F64_MC {
                    m - ic
                } else {
                    F64_MC
                };
                pack_a_f64(pa, a + ic * k + pc, k, mc, kc);
                let mut jr: usize = 0;
                while jr < nc {
                    let nr = if nc - jr < 8 {
                        nc - jr
                    } else {
                        8
                    };
                    let b_panel = pb + jr * kc;
                    let mut ir: usize = 0;
                    while ir < mc {
                        let mr = if mc - ir < 4 {
                            mc - ir
                        } else {
                            4
                        };
                        let a_panel = pa + ir * kc;
                        let c_tile = c + (ic + ir) * n + jc + jr;
                        if mr == 4 && nr == 8 {
                            micro_f64_4x8(a_panel, b_panel, c_tile, n, kc, z);
                        } else {
                            micro_f64_4x8_edge(a_panel, b_panel, c_tile, n, kc, mr, nr, z);
                        }
                        ir += 4;
                    }
                    jr += 8;
                }
                ic += F64_MC;
            }
            pc += F64_KC;
        }
        jc += F64_NC;
    }
}

@noinline
unsafe const fn micro_i16_4x16(a: *const i32, b: *const i16, c: *mut i32, ldc: usize, kc2: usize, zero: bool) {
    let mut c00 = Simd::<i32, 4>::splat(0);
    let mut c01 = Simd::<i32, 4>::splat(0);
    let mut c02 = Simd::<i32, 4>::splat(0);
    let mut c03 = Simd::<i32, 4>::splat(0);
    let mut c10 = Simd::<i32, 4>::splat(0);
    let mut c11 = Simd::<i32, 4>::splat(0);
    let mut c12 = Simd::<i32, 4>::splat(0);
    let mut c13 = Simd::<i32, 4>::splat(0);
    let mut c20 = Simd::<i32, 4>::splat(0);
    let mut c21 = Simd::<i32, 4>::splat(0);
    let mut c22 = Simd::<i32, 4>::splat(0);
    let mut c23 = Simd::<i32, 4>::splat(0);
    let mut c30 = Simd::<i32, 4>::splat(0);
    let mut c31 = Simd::<i32, 4>::splat(0);
    let mut c32 = Simd::<i32, 4>::splat(0);
    let mut c33 = Simd::<i32, 4>::splat(0);
    let r1 = c + ldc;
    let r2 = r1 + ldc;
    let r3 = r2 + ldc;
    if !zero {
        c00 = simd::load_unaligned::<i32, 4>(c);
        c01 = simd::load_unaligned::<i32, 4>(c + 4);
        c02 = simd::load_unaligned::<i32, 4>(c + 8);
        c03 = simd::load_unaligned::<i32, 4>(c + 12);
        c10 = simd::load_unaligned::<i32, 4>(r1);
        c11 = simd::load_unaligned::<i32, 4>(r1 + 4);
        c12 = simd::load_unaligned::<i32, 4>(r1 + 8);
        c13 = simd::load_unaligned::<i32, 4>(r1 + 12);
        c20 = simd::load_unaligned::<i32, 4>(r2);
        c21 = simd::load_unaligned::<i32, 4>(r2 + 4);
        c22 = simd::load_unaligned::<i32, 4>(r2 + 8);
        c23 = simd::load_unaligned::<i32, 4>(r2 + 12);
        c30 = simd::load_unaligned::<i32, 4>(r3);
        c31 = simd::load_unaligned::<i32, 4>(r3 + 4);
        c32 = simd::load_unaligned::<i32, 4>(r3 + 8);
        c33 = simd::load_unaligned::<i32, 4>(r3 + 12);
    }
    let mut ap = a;
    let mut bp = b;
    for _ in 0..kc2 {
        let b0 = simd::load_unaligned::<i16, 8>(bp);
        let b1 = simd::load_unaligned::<i16, 8>(bp + 8);
        let b2 = simd::load_unaligned::<i16, 8>(bp + 16);
        let b3 = simd::load_unaligned::<i16, 8>(bp + 24);
        let a0 = Simd::<i32, 4>::splat(*ap).bitcast::<i16, 8>();
        c00 = c00.wrapping_add(simd::pairwise_dot::<i32>(a0, b0));
        c01 = c01.wrapping_add(simd::pairwise_dot::<i32>(a0, b1));
        c02 = c02.wrapping_add(simd::pairwise_dot::<i32>(a0, b2));
        c03 = c03.wrapping_add(simd::pairwise_dot::<i32>(a0, b3));
        let a1 = Simd::<i32, 4>::splat(*(ap + 1)).bitcast::<i16, 8>();
        c10 = c10.wrapping_add(simd::pairwise_dot::<i32>(a1, b0));
        c11 = c11.wrapping_add(simd::pairwise_dot::<i32>(a1, b1));
        c12 = c12.wrapping_add(simd::pairwise_dot::<i32>(a1, b2));
        c13 = c13.wrapping_add(simd::pairwise_dot::<i32>(a1, b3));
        let a2 = Simd::<i32, 4>::splat(*(ap + 2)).bitcast::<i16, 8>();
        c20 = c20.wrapping_add(simd::pairwise_dot::<i32>(a2, b0));
        c21 = c21.wrapping_add(simd::pairwise_dot::<i32>(a2, b1));
        c22 = c22.wrapping_add(simd::pairwise_dot::<i32>(a2, b2));
        c23 = c23.wrapping_add(simd::pairwise_dot::<i32>(a2, b3));
        let a3 = Simd::<i32, 4>::splat(*(ap + 3)).bitcast::<i16, 8>();
        c30 = c30.wrapping_add(simd::pairwise_dot::<i32>(a3, b0));
        c31 = c31.wrapping_add(simd::pairwise_dot::<i32>(a3, b1));
        c32 = c32.wrapping_add(simd::pairwise_dot::<i32>(a3, b2));
        c33 = c33.wrapping_add(simd::pairwise_dot::<i32>(a3, b3));
        ap = ap + 4;
        bp = bp + 32;
    }
    simd::store_unaligned::<i32, 4>(c, c00);
    simd::store_unaligned::<i32, 4>(c + 4, c01);
    simd::store_unaligned::<i32, 4>(c + 8, c02);
    simd::store_unaligned::<i32, 4>(c + 12, c03);
    simd::store_unaligned::<i32, 4>(r1, c10);
    simd::store_unaligned::<i32, 4>(r1 + 4, c11);
    simd::store_unaligned::<i32, 4>(r1 + 8, c12);
    simd::store_unaligned::<i32, 4>(r1 + 12, c13);
    simd::store_unaligned::<i32, 4>(r2, c20);
    simd::store_unaligned::<i32, 4>(r2 + 4, c21);
    simd::store_unaligned::<i32, 4>(r2 + 8, c22);
    simd::store_unaligned::<i32, 4>(r2 + 12, c23);
    simd::store_unaligned::<i32, 4>(r3, c30);
    simd::store_unaligned::<i32, 4>(r3 + 4, c31);
    simd::store_unaligned::<i32, 4>(r3 + 8, c32);
    simd::store_unaligned::<i32, 4>(r3 + 12, c33);
}

unsafe const fn micro_i16_4x16_edge(
    a: *const i32,
    b: *const i16,
    c: *mut i32,
    ldc: usize,
    kc2: usize,
    mr: usize,
    nr: usize,
    zero: bool,
) {
    let mut tmp: [i32; 64] = [0; 64];
    if !zero {
        for r in 0..mr {
            let src = c + r * ldc;
            for j in 0..nr {
                tmp[r * 16 + j] = *(src + j);
            }
        }
    }
    micro_i16_4x16(a, b, &mut tmp[0], 16, kc2, zero);
    for r in 0..mr {
        let dst = c + r * ldc;
        for j in 0..nr {
            *(dst + j) = tmp[r * 16 + j];
        }
    }
}

unsafe const fn pack_a_i16_k2(dst: *mut i16, src: *const i16, k_stride: usize, mc: usize, kc: usize) {
    let kc2 = (kc + 1) / 2;
    let mut out = dst;
    let mut ir: usize = 0;
    while ir < mc {
        let mr = if mc - ir < 4 {
            mc - ir
        } else {
            4
        };
        for p2 in 0..kc2 {
            let p = p2 * 2;
            let has1 = p + 1 < kc;
            for r in 0..mr {
                let row = src + (ir + r) * k_stride + p;
                *(out + r * 2) = *row;
                *(out + r * 2 + 1) = if has1 {
                    *(row + 1)
                } else {
                    0i16
                };
            }
            for r in mr..4 {
                *(out + r * 2) = 0i16;
                *(out + r * 2 + 1) = 0i16;
            }
            out = out + 8;
        }
        ir += 4;
    }
}

unsafe const fn pack_b_i16_k2(dst: *mut i16, src: *const i16, n_stride: usize, kc: usize, nc: usize) {
    let kc2 = (kc + 1) / 2;
    let mut out = dst;
    let mut jr: usize = 0;
    while jr < nc {
        let nr = if nc - jr < 16 {
            nc - jr
        } else {
            16
        };
        for p2 in 0..kc2 {
            let p = p2 * 2;
            let s0 = src + p * n_stride + jr;
            let has1 = p + 1 < kc;
            let s1 = s0 + n_stride;
            for j in 0..nr {
                *(out + j * 2) = *(s0 + j);
                *(out + j * 2 + 1) = if has1 {
                    *(s1 + j)
                } else {
                    0i16
                };
            }
            for j in nr..16 {
                *(out + j * 2) = 0i16;
                *(out + j * 2 + 1) = 0i16;
            }
            out = out + 32;
        }
        jr += 16;
    }
}

unsafe const fn pack_a_i8_as_i16_k2(dst: *mut i16, src: *const i8, k_stride: usize, mc: usize, kc: usize) {
    let kc2 = (kc + 1) / 2;
    let mut out = dst;
    let mut ir: usize = 0;
    while ir < mc {
        let mr = if mc - ir < 4 {
            mc - ir
        } else {
            4
        };
        for p2 in 0..kc2 {
            let p = p2 * 2;
            let has1 = p + 1 < kc;
            for r in 0..mr {
                let row = src + (ir + r) * k_stride + p;
                *(out + r * 2) = *row;
                *(out + r * 2 + 1) = if has1 {
                    *(row + 1)
                } else {
                    0i16
                };
            }
            for r in mr..4 {
                *(out + r * 2) = 0i16;
                *(out + r * 2 + 1) = 0i16;
            }
            out = out + 8;
        }
        ir += 4;
    }
}

unsafe const fn pack_a_u8_as_i16_k2(dst: *mut i16, src: *const u8, k_stride: usize, mc: usize, kc: usize) {
    let kc2 = (kc + 1) / 2;
    let mut out = dst;
    let mut ir: usize = 0;
    while ir < mc {
        let mr = if mc - ir < 4 {
            mc - ir
        } else {
            4
        };
        for p2 in 0..kc2 {
            let p = p2 * 2;
            let has1 = p + 1 < kc;
            for r in 0..mr {
                let row = src + (ir + r) * k_stride + p;
                *(out + r * 2) = *row;
                *(out + r * 2 + 1) = if has1 {
                    *(row + 1)
                } else {
                    0i16
                };
            }
            for r in mr..4 {
                *(out + r * 2) = 0i16;
                *(out + r * 2 + 1) = 0i16;
            }
            out = out + 8;
        }
        ir += 4;
    }
}

unsafe const fn pack_b_i8_as_i16_k2(dst: *mut i16, src: *const i8, n_stride: usize, kc: usize, nc: usize) {
    let kc2 = (kc + 1) / 2;
    let mut out = dst;
    let mut jr: usize = 0;
    while jr < nc {
        let nr = if nc - jr < 16 {
            nc - jr
        } else {
            16
        };
        for p2 in 0..kc2 {
            let p = p2 * 2;
            let s0 = src + p * n_stride + jr;
            let has1 = p + 1 < kc;
            let s1 = s0 + n_stride;
            for j in 0..nr {
                *(out + j * 2) = *(s0 + j);
                *(out + j * 2 + 1) = if has1 {
                    *(s1 + j)
                } else {
                    0i16
                };
            }
            for j in nr..16 {
                *(out + j * 2) = 0i16;
                *(out + j * 2 + 1) = 0i16;
            }
            out = out + 32;
        }
        jr += 16;
    }
}

unsafe fn run_i16_panel(
    c: *mut i32,
    pa: *const i16,
    pb: *const i16,
    n: usize,
    ic: usize,
    jc: usize,
    mc: usize,
    nc: usize,
    kc2: usize,
    z: bool,
) {
    let mut jr: usize = 0;
    while jr < nc {
        let nr = if nc - jr < 16 {
            nc - jr
        } else {
            16
        };
        let b_panel = pb + jr * (kc2 * 2);
        let mut ir: usize = 0;
        while ir < mc {
            let mr = if mc - ir < 4 {
                mc - ir
            } else {
                4
            };
            let a_panel = (pa + ir * (kc2 * 2)) as *const i32;
            let c_tile = c + (ic + ir) * n + jc + jr;
            if mr == 4 && nr == 16 {
                micro_i16_4x16(a_panel, b_panel, c_tile, n, kc2, z);
            } else {
                micro_i16_4x16_edge(a_panel, b_panel, c_tile, n, kc2, mr, nr, z);
            }
            ir += 4;
        }
        jr += 16;
    }
}

// `kind`: 0 = i16*i16, 1 = i8*i8, 2 = u8*i8.
unsafe fn gemm_pdot_buf(
    c: *mut i32,
    a: *const u8,
    b: *const u8,
    m: usize,
    k: usize,
    n: usize,
    kind: u8,
    pa: *mut i16,
    pb: *mut i16,
) {
    let mut jc: usize = 0;
    while jc < n {
        let nc = if n - jc < I16_NC {
            n - jc
        } else {
            I16_NC
        };
        let mut pc: usize = 0;
        while pc < k {
            let kc = if k - pc < I16_KC {
                k - pc
            } else {
                I16_KC
            };
            let kc2 = (kc + 1) / 2;
            let z = pc == 0;
            if kind == 0 {
                pack_b_i16_k2(pb, b as *const i16 + pc * n + jc, n, kc, nc);
            } else {
                pack_b_i8_as_i16_k2(pb, b as *const i8 + pc * n + jc, n, kc, nc);
            }
            let mut ic: usize = 0;
            while ic < m {
                let mc = if m - ic < I16_MC {
                    m - ic
                } else {
                    I16_MC
                };
                if kind == 0 {
                    pack_a_i16_k2(pa, a as *const i16 + ic * k + pc, k, mc, kc);
                } else if kind == 1 {
                    pack_a_i8_as_i16_k2(pa, a as *const i8 + ic * k + pc, k, mc, kc);
                } else {
                    pack_a_u8_as_i16_k2(pa, a + ic * k + pc, k, mc, kc);
                }
                run_i16_panel(c, pa, pb, n, ic, jc, mc, nc, kc2, z);
                ic += I16_MC;
            }
            pc += I16_KC;
        }
        jc += I16_NC;
    }
}

fn gemm_pdot(c: []mut i32, a: *const u8, b: *const u8, m: usize, k: usize, n: usize, kind: u8) bool {
    if m == 0 || n == 0 {
        return true;
    }
    if k == 0 {
        for idx in 0..m * n {
            c[idx] = 0;
        }
        return true;
    }
    let mc_max = if m < I16_MC {
        (m + 3) / 4 * 4
    } else {
        I16_MC
    };
    let kc2_max = if k < I16_KC {
        (k + 1) / 2
    } else {
        I16_KC / 2
    };
    let nc_max = if n < I16_NC {
        (n + 15) / 16 * 16
    } else {
        I16_NC
    };
    let a_elems = mc_max * (kc2_max * 2);
    let total = a_elems + kc2_max * 2 * nc_max;
    if total <= 8192 {
        let mut stack_buf: [i32; 4096] = [0; 4096];
        let base = ((&mut stack_buf[0]) as *mut i32) as *mut i16;
        unsafe gemm_pdot_buf(c.as_mut_ptr(), a, b, m, k, n, kind, base, base + a_elems);
        return true;
    }
    let raw = (unsafe stdlib::malloc(total * 2)) as *mut i16;
    if raw == null {
        return false;
    }
    unsafe gemm_pdot_buf(c.as_mut_ptr(), a, b, m, k, n, kind, raw, raw + a_elems);
    unsafe stdlib::free(raw);
    return true;
}

@arch(aarch64)
const I8_MC: usize = 128;
@arch(aarch64)
const I8_KC: usize = 512;
@arch(aarch64)
const I8_NC: usize = 512;

@arch(aarch64)
@target_feature([cpu::Feature::Dotprod])
@noinline
unsafe fn micro_i8_4x16_dot4(a: *const i32, b: *const i8, c: *mut i32, ldc: usize, kc4: usize, zero: bool) {
    let mut c00 = Simd::<i32, 4>::splat(0);
    let mut c01 = Simd::<i32, 4>::splat(0);
    let mut c02 = Simd::<i32, 4>::splat(0);
    let mut c03 = Simd::<i32, 4>::splat(0);
    let mut c10 = Simd::<i32, 4>::splat(0);
    let mut c11 = Simd::<i32, 4>::splat(0);
    let mut c12 = Simd::<i32, 4>::splat(0);
    let mut c13 = Simd::<i32, 4>::splat(0);
    let mut c20 = Simd::<i32, 4>::splat(0);
    let mut c21 = Simd::<i32, 4>::splat(0);
    let mut c22 = Simd::<i32, 4>::splat(0);
    let mut c23 = Simd::<i32, 4>::splat(0);
    let mut c30 = Simd::<i32, 4>::splat(0);
    let mut c31 = Simd::<i32, 4>::splat(0);
    let mut c32 = Simd::<i32, 4>::splat(0);
    let mut c33 = Simd::<i32, 4>::splat(0);
    let r1 = c + ldc;
    let r2 = r1 + ldc;
    let r3 = r2 + ldc;
    if !zero {
        c00 = simd::load_unaligned::<i32, 4>(c);
        c01 = simd::load_unaligned::<i32, 4>(c + 4);
        c02 = simd::load_unaligned::<i32, 4>(c + 8);
        c03 = simd::load_unaligned::<i32, 4>(c + 12);
        c10 = simd::load_unaligned::<i32, 4>(r1);
        c11 = simd::load_unaligned::<i32, 4>(r1 + 4);
        c12 = simd::load_unaligned::<i32, 4>(r1 + 8);
        c13 = simd::load_unaligned::<i32, 4>(r1 + 12);
        c20 = simd::load_unaligned::<i32, 4>(r2);
        c21 = simd::load_unaligned::<i32, 4>(r2 + 4);
        c22 = simd::load_unaligned::<i32, 4>(r2 + 8);
        c23 = simd::load_unaligned::<i32, 4>(r2 + 12);
        c30 = simd::load_unaligned::<i32, 4>(r3);
        c31 = simd::load_unaligned::<i32, 4>(r3 + 4);
        c32 = simd::load_unaligned::<i32, 4>(r3 + 8);
        c33 = simd::load_unaligned::<i32, 4>(r3 + 12);
    }
    let mut ap = a;
    let mut bp = b;
    for _ in 0..kc4 {
        let b0 = simd::load_unaligned::<i8, 16>(bp);
        let b1 = simd::load_unaligned::<i8, 16>(bp + 16);
        let b2 = simd::load_unaligned::<i8, 16>(bp + 32);
        let b3 = simd::load_unaligned::<i8, 16>(bp + 48);
        let a0 = Simd::<i32, 4>::splat(*ap).bitcast::<i8, 16>();
        c00 = simd::dot4_add(c00, a0, b0);
        c01 = simd::dot4_add(c01, a0, b1);
        c02 = simd::dot4_add(c02, a0, b2);
        c03 = simd::dot4_add(c03, a0, b3);
        let a1 = Simd::<i32, 4>::splat(*(ap + 1)).bitcast::<i8, 16>();
        c10 = simd::dot4_add(c10, a1, b0);
        c11 = simd::dot4_add(c11, a1, b1);
        c12 = simd::dot4_add(c12, a1, b2);
        c13 = simd::dot4_add(c13, a1, b3);
        let a2 = Simd::<i32, 4>::splat(*(ap + 2)).bitcast::<i8, 16>();
        c20 = simd::dot4_add(c20, a2, b0);
        c21 = simd::dot4_add(c21, a2, b1);
        c22 = simd::dot4_add(c22, a2, b2);
        c23 = simd::dot4_add(c23, a2, b3);
        let a3 = Simd::<i32, 4>::splat(*(ap + 3)).bitcast::<i8, 16>();
        c30 = simd::dot4_add(c30, a3, b0);
        c31 = simd::dot4_add(c31, a3, b1);
        c32 = simd::dot4_add(c32, a3, b2);
        c33 = simd::dot4_add(c33, a3, b3);
        ap = ap + 4;
        bp = bp + 64;
    }
    simd::store_unaligned::<i32, 4>(c, c00);
    simd::store_unaligned::<i32, 4>(c + 4, c01);
    simd::store_unaligned::<i32, 4>(c + 8, c02);
    simd::store_unaligned::<i32, 4>(c + 12, c03);
    simd::store_unaligned::<i32, 4>(r1, c10);
    simd::store_unaligned::<i32, 4>(r1 + 4, c11);
    simd::store_unaligned::<i32, 4>(r1 + 8, c12);
    simd::store_unaligned::<i32, 4>(r1 + 12, c13);
    simd::store_unaligned::<i32, 4>(r2, c20);
    simd::store_unaligned::<i32, 4>(r2 + 4, c21);
    simd::store_unaligned::<i32, 4>(r2 + 8, c22);
    simd::store_unaligned::<i32, 4>(r2 + 12, c23);
    simd::store_unaligned::<i32, 4>(r3, c30);
    simd::store_unaligned::<i32, 4>(r3 + 4, c31);
    simd::store_unaligned::<i32, 4>(r3 + 8, c32);
    simd::store_unaligned::<i32, 4>(r3 + 12, c33);
}

@arch(aarch64)
@target_feature([cpu::Feature::Dotprod])
unsafe fn micro_i8_4x16_dot4_edge(
    a: *const i32,
    b: *const i8,
    c: *mut i32,
    ldc: usize,
    kc4: usize,
    mr: usize,
    nr: usize,
    zero: bool,
) {
    let mut tmp: [i32; 64] = [0; 64];
    if !zero {
        for r in 0..mr {
            let src = c + r * ldc;
            for j in 0..nr {
                tmp[r * 16 + j] = *(src + j);
            }
        }
    }
    micro_i8_4x16_dot4(a, b, &mut tmp[0], 16, kc4, zero);
    for r in 0..mr {
        let dst = c + r * ldc;
        for j in 0..nr {
            *(dst + j) = tmp[r * 16 + j];
        }
    }
}

@arch(aarch64)
unsafe fn pack_a_i8_k4(dst: *mut i8, src: *const u8, k_stride: usize, mc: usize, kc: usize, flip: u8) {
    let kc4 = (kc + 3) / 4;
    let mut out = dst;
    let mut ir: usize = 0;
    while ir < mc {
        let mr = if mc - ir < 4 {
            mc - ir
        } else {
            4
        };
        for p4 in 0..kc4 {
            let p = p4 * 4;
            let rem = kc - p;
            for r in 0..mr {
                let row = src + (ir + r) * k_stride + p;
                if rem >= 4 {
                    *(out + r * 4) = (*row ^ flip) as i8;
                    *(out + r * 4 + 1) = (*(row + 1) ^ flip) as i8;
                    *(out + r * 4 + 2) = (*(row + 2) ^ flip) as i8;
                    *(out + r * 4 + 3) = (*(row + 3) ^ flip) as i8;
                } else {
                    for q in 0..rem {
                        *(out + r * 4 + q) = (*(row + q) ^ flip) as i8;
                    }
                    for q in rem..4 {
                        *(out + r * 4 + q) = 0i8;
                    }
                }
            }
            for r in mr..4 {
                *(out + r * 4) = 0i8;
                *(out + r * 4 + 1) = 0i8;
                *(out + r * 4 + 2) = 0i8;
                *(out + r * 4 + 3) = 0i8;
            }
            out = out + 16;
        }
        ir += 4;
    }
}

@arch(aarch64)
unsafe fn pack_b_i8_k4(dst: *mut i8, src: *const i8, n_stride: usize, kc: usize, nc: usize) {
    let kc4 = (kc + 3) / 4;
    let mut out = dst;
    let mut jr: usize = 0;
    while jr < nc {
        let nr = if nc - jr < 16 {
            nc - jr
        } else {
            16
        };
        for p4 in 0..kc4 {
            let p = p4 * 4;
            let rem = kc - p;
            let s0 = src + p * n_stride + jr;
            if rem >= 4 {
                let s1 = s0 + n_stride;
                let s2 = s1 + n_stride;
                let s3 = s2 + n_stride;
                for j in 0..nr {
                    *(out + j * 4) = *(s0 + j);
                    *(out + j * 4 + 1) = *(s1 + j);
                    *(out + j * 4 + 2) = *(s2 + j);
                    *(out + j * 4 + 3) = *(s3 + j);
                }
            } else {
                for j in 0..nr {
                    for q in 0..rem {
                        *(out + j * 4 + q) = *(s0 + q * n_stride + j);
                    }
                    for q in rem..4 {
                        *(out + j * 4 + q) = 0i8;
                    }
                }
            }
            for j in nr..16 {
                *(out + j * 4) = 0i8;
                *(out + j * 4 + 1) = 0i8;
                *(out + j * 4 + 2) = 0i8;
                *(out + j * 4 + 3) = 0i8;
            }
            out = out + 64;
        }
        jr += 16;
    }
}

@arch(aarch64)
@target_feature([cpu::Feature::Dotprod])
unsafe fn gemm_i8_dot4_buf(
    c: *mut i32,
    a: *const u8,
    b: *const i8,
    m: usize,
    k: usize,
    n: usize,
    flip: u8,
    pa: *mut i8,
    pb: *mut i8,
) {
    let mut jc: usize = 0;
    while jc < n {
        let nc = if n - jc < I8_NC {
            n - jc
        } else {
            I8_NC
        };
        if flip != 0 {
            let mut bias: [i32; 512] = [0; 512];
            for p in 0..k {
                let brow = b + p * n + jc;
                for j in 0..nc {
                    bias[j] = bias[j].wrapping_add(*(brow + j));
                }
            }
            for j in 0..nc {
                bias[j] = bias[j].wrapping_mul(128);
            }
            for i in 0..m {
                let crow = c + i * n + jc;
                for j in 0..nc {
                    *(crow + j) = bias[j];
                }
            }
        }
        let mut pc: usize = 0;
        while pc < k {
            let kc = if k - pc < I8_KC {
                k - pc
            } else {
                I8_KC
            };
            let kc4 = (kc + 3) / 4;
            let z = flip == 0 && pc == 0;
            pack_b_i8_k4(pb, b + pc * n + jc, n, kc, nc);
            let mut ic: usize = 0;
            while ic < m {
                let mc = if m - ic < I8_MC {
                    m - ic
                } else {
                    I8_MC
                };
                pack_a_i8_k4(pa, a + ic * k + pc, k, mc, kc, flip);
                let mut jr: usize = 0;
                while jr < nc {
                    let nr = if nc - jr < 16 {
                        nc - jr
                    } else {
                        16
                    };
                    let b_panel = pb + jr * (kc4 * 4);
                    let mut ir: usize = 0;
                    while ir < mc {
                        let mr = if mc - ir < 4 {
                            mc - ir
                        } else {
                            4
                        };
                        let a_panel = (pa + ir * (kc4 * 4)) as *const i32;
                        let c_tile = c + (ic + ir) * n + jc + jr;
                        if mr == 4 && nr == 16 {
                            micro_i8_4x16_dot4(a_panel, b_panel, c_tile, n, kc4, z);
                        } else {
                            micro_i8_4x16_dot4_edge(a_panel, b_panel, c_tile, n, kc4, mr, nr, z);
                        }
                        ir += 4;
                    }
                    jr += 16;
                }
                ic += I8_MC;
            }
            pc += I8_KC;
        }
        jc += I8_NC;
    }
}

@arch(aarch64)
@target_feature([cpu::Feature::Dotprod])
fn gemm_i8_dot4(c: []mut i32, a: *const u8, b: *const i8, m: usize, k: usize, n: usize, flip: u8) bool {
    if m == 0 || n == 0 {
        return true;
    }
    if k == 0 {
        for idx in 0..m * n {
            c[idx] = 0;
        }
        return true;
    }
    let mc_max = if m < I8_MC {
        (m + 3) / 4 * 4
    } else {
        I8_MC
    };
    let kc4_max = if k < I8_KC {
        (k + 3) / 4
    } else {
        I8_KC / 4
    };
    let nc_max = if n < I8_NC {
        (n + 15) / 16 * 16
    } else {
        I8_NC
    };
    let a_bytes = mc_max * (kc4_max * 4);
    let total = a_bytes + kc4_max * 4 * nc_max;
    if total <= 16384 {
        let mut stack_buf: [i32; 4096] = [0; 4096];
        let base = ((&mut stack_buf[0]) as *mut i32) as *mut i8;
        unsafe gemm_i8_dot4_buf(c.as_mut_ptr(), a, b, m, k, n, flip, base, base + a_bytes);
        return true;
    }
    let raw = (unsafe stdlib::malloc(total)) as *mut i8;
    if raw == null {
        return false;
    }
    unsafe gemm_i8_dot4_buf(c.as_mut_ptr(), a, b, m, k, n, flip, raw, raw + a_bytes);
    unsafe stdlib::free(raw);
    return true;
}

@arch(aarch64)
@target_feature([cpu::Feature::Dotprod])
fn mul_i8_dotprod(c: []mut i32, a: []i8, b: []i8, m: usize, k: usize, n: usize) {
    if !fits(c.len(), m, n) || !fits(a.len(), m, k) || !fits(b.len(), k, n) {
        return;
    }
    if !gemm_i8_dot4(c, a.as_ptr() as *const u8, b.as_ptr(), m, k, n, 0) {
        mul_i8_lanes(c, a, b, m, k, n);
    }
}

@arch(aarch64)
@target_feature([cpu::Feature::Dotprod])
fn mul_u8i8_dotprod(c: []mut i32, a: []u8, b: []i8, m: usize, k: usize, n: usize) {
    if !fits(c.len(), m, n) || !fits(a.len(), m, k) || !fits(b.len(), k, n) {
        return;
    }
    if !gemm_i8_dot4(c, a.as_ptr(), b.as_ptr(), m, k, n, 0x80) {
        mul_u8i8_lanes(c, a, b, m, k, n);
    }
}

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
    if !fits(c.len(), m, n) || !fits(a.len(), m, k) || !fits(b.len(), k, n) {
        return;
    }
    if m == 0 || n == 0 {
        return;
    }
    if k == 0 {
        for idx in 0..m * n {
            c[idx] = 0.0;
        }
        return;
    }
    if m == 1 {
        unsafe mul_row1_f64(c.as_mut_ptr(), a.as_ptr(), b.as_ptr(), k, n);
        return;
    }
    let mc_max = if m < F64_MC {
        (m + 3) / 4 * 4
    } else {
        F64_MC
    };
    let kc_max = if k < F64_KC {
        k
    } else {
        F64_KC
    };
    let nc_max = if n < F64_NC {
        (n + 7) / 8 * 8
    } else {
        F64_NC
    };
    let a_elems = mc_max * kc_max;
    let total = a_elems + kc_max * nc_max;
    if total <= 512 {
        let mut stack_buf: [f64; 512] = [0.0; 512];
        unsafe gemm_f64_buf(c.as_mut_ptr(), a.as_ptr(), b.as_ptr(), m, k, n, &mut stack_buf[0], &mut stack_buf[a_elems]);
        return;
    }
    if total <= 2048 {
        let mut stack_buf: [f64; 2048] = [0.0; 2048];
        unsafe gemm_f64_buf(c.as_mut_ptr(), a.as_ptr(), b.as_ptr(), m, k, n, &mut stack_buf[0], &mut stack_buf[a_elems]);
        return;
    }
    let raw = (unsafe stdlib::malloc(total * 8)) as *mut f64;
    if raw == null {
        mul_f64_lanes_checked(c, a, b, m, k, n, l1d_strip_elems(8, 8));
        return;
    }
    unsafe gemm_f64_buf(c.as_mut_ptr(), a.as_ptr(), b.as_ptr(), m, k, n, raw, raw + a_elems);
    unsafe stdlib::free(raw);
}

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
    if !fits(c.len(), m, n) || !fits(a.len(), m, k) || !fits(b.len(), k, n) {
        return;
    }
    if !gemm_pdot(c, a.as_ptr() as *const u8, b.as_ptr() as *const u8, m, k, n, 0) {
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
    if !fits(c.len(), m, n) || !fits(a.len(), m, k) || !fits(b.len(), k, n) {
        return;
    }
    if !gemm_pdot(c, a.as_ptr() as *const u8, b.as_ptr() as *const u8, m, k, n, 1) {
        mul_i8_lanes_checked(c, a, b, m, k, n, l1d_strip_elems(4, 16));
    }
}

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
    if !fits(c.len(), m, n) || !fits(a.len(), m, k) || !fits(b.len(), k, n) {
        return;
    }
    if !gemm_pdot(c, a.as_ptr(), b.as_ptr() as *const u8, m, k, n, 2) {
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

// Verified cache-blocked transpose of row-major `m x n` matrix `src` into `n x m` matrix `dst`.
// Tiles the write loop into `blk x blk` blocks (`blk >= 16`) and threads rectangle-transposition
// ghost lemmas (`transpose_rect_*`) to prove full matrix equality with zero panics.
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
                    let v = simd::load::<f32, 4>(tile, c * 16 + r);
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

@noinline
unsafe const fn transpose_f32_simd(dst: *mut f32, src: *const f32, m: usize, n: usize, blk: usize) {
    let b = if blk < 4 {
        4
    } else {
        blk - blk % 4
    };
    let mut i0: usize = 0;
    while i0 < m {
        let ie = if m - i0 < b {
            m
        } else {
            i0 + b
        };
        let iv = ie - (ie - i0) % 4;
        let mut j0: usize = 0;
        while j0 < n {
            let je = if n - j0 < b {
                n
            } else {
                j0 + b
            };
            let jv = je - (je - j0) % 4;
            let mut i = i0;
            while i < iv {
                let s0 = src + i * n;
                let s1 = s0 + n;
                let s2 = s1 + n;
                let s3 = s2 + n;
                let mut j = j0;
                while j < jv {
                    let r0 = simd::load_unaligned::<f32, 4>(s0 + j);
                    let r1 = simd::load_unaligned::<f32, 4>(s1 + j);
                    let r2 = simd::load_unaligned::<f32, 4>(s2 + j);
                    let r3 = simd::load_unaligned::<f32, 4>(s3 + j);
                    let (t0, t1) = simd::zip(r0, r1);
                    let (t2, t3) = simd::zip(r2, r3);
                    let (c0, c1) = simd::zip(t0.bitcast::<u64, 2>(), t2.bitcast::<u64, 2>());
                    let (c2, c3) = simd::zip(t1.bitcast::<u64, 2>(), t3.bitcast::<u64, 2>());
                    let d0 = dst + j * m + i;
                    let d1 = d0 + m;
                    let d2 = d1 + m;
                    let d3 = d2 + m;
                    simd::store_unaligned::<f32, 4>(d0, c0.bitcast::<f32, 4>());
                    simd::store_unaligned::<f32, 4>(d1, c1.bitcast::<f32, 4>());
                    simd::store_unaligned::<f32, 4>(d2, c2.bitcast::<f32, 4>());
                    simd::store_unaligned::<f32, 4>(d3, c3.bitcast::<f32, 4>());
                    j += 4;
                }
                while j < je {
                    let dp = dst + j * m + i;
                    *dp = *(s0 + j);
                    *(dp + 1) = *(s1 + j);
                    *(dp + 2) = *(s2 + j);
                    *(dp + 3) = *(s3 + j);
                    j += 1;
                }
                i += 4;
            }
            while i < ie {
                let sp = src + i * n;
                let mut j = j0;
                while j < je {
                    *(dst + j * m + i) = *(sp + j);
                    j += 1;
                }
                i += 1;
            }
            j0 = je;
        }
        i0 = ie;
    }
}

@platform(linux | android | windows)
fn transpose_f32_blocks(dst: []mut f32, src: []f32, m: usize, n: usize) {
    if fits(dst.len(), n, m) && fits(src.len(), m, n) {
        let llc = cache_sizes().llc_core;
        if m >= 16 && n >= 16 && llc > 0 && dst.len() > llc / 4 {
            transpose_f32_nt(dst, src, m, n);
            return;
        }
        let blk = transpose_block_size();
        if m >= 4 && n >= 4 {
            unsafe transpose_f32_simd(dst.as_mut_ptr(), src.as_ptr(), m, n, blk);
        } else {
            transpose_f32_blocks_checked(dst, src, m, n, blk);
        }
    }
}

@platform(macos | ios | wasm)
fn transpose_f32_blocks(dst: []mut f32, src: []f32, m: usize, n: usize) {
    if fits(dst.len(), n, m) && fits(src.len(), m, n) {
        let blk = transpose_block_size();
        if m >= 4 && n >= 4 {
            unsafe transpose_f32_simd(dst.as_mut_ptr(), src.as_ptr(), m, n, blk);
        } else {
            transpose_f32_blocks_checked(dst, src, m, n, blk);
        }
    }
}
