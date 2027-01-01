// Branchless 64-byte SIMD Stage 1 structural indexer + fused UTF-8 validator + SIMD string helpers.
// Dispatches at runtime via `std::cpu::detect::dispatch` to:
// - AArch64 NEON + PMULL (`vmull_p64` carry-less multiply + `vqtbl1q_u8`)
// - x86_64 AVX-512BW + VBMI + PCLMULQDQ
// - x86_64 AVX2 + PCLMULQDQ
// - Portable 16-byte SIMD fallback (prefix-XOR via shift-XOR, works on all targets)
import std::cpu;
import std::cpu::detect;
import std::json::pad as pad;
import std::json::utf8 as utf8;
import std::mem::ptr;
import std::simd as simd;

@arch(aarch64)
import std::simd::aarch64 as a64;

@arch(x86_64)
import std::simd::x86 as x86;

extern "C" {
    fn memcpy(dst: *mut void, src: *const void, n: usize) *mut void;
}

const EVEN_BITS: u64 = 0x5555_5555_5555_5555u64;
const ODD_BITS: u64 = 0xAAAA_AAAA_AAAA_AAAAu64;

// Two-LUT nibble classifier:
// - `ws` = (lo[b & 15] & hi[b >> 4]) & 0x03 != 0  (' ', '\t', '\n', '\r')
// - `op` = (lo[b & 15] & hi[b >> 4]) & 0x1C != 0  ('{', '}', '[', ']', ':', ',')
const LUT_LO: [u8; 16] = [
    0x01u8,
    0x00u8,
    0x00u8,
    0x00u8,
    0x00u8,
    0x00u8,
    0x00u8,
    0x00u8,
    0x00u8,
    0x02u8,
    0x06u8,
    0x10u8,
    0x08u8,
    0x12u8,
    0x00u8,
    0x00u8,
];
const LUT_HI: [u8; 16] = [
    0x02u8,
    0x00u8,
    0x09u8,
    0x04u8,
    0x00u8,
    0x10u8,
    0x00u8,
    0x10u8,
    0x00u8,
    0x00u8,
    0x00u8,
    0x00u8,
    0x00u8,
    0x00u8,
    0x00u8,
    0x00u8,
];

/// Stage 1 indexing error category.
@derive(Copy, Eq, Format)
pub enum Stage1Error {
    Ok,
    UnclosedString,
    InvalidUtf8,
    UnescapedControlChar,
    Empty,
}

/// Reusable Stage 1 structural index (byte offsets of every JSON structural token and scalar start).
/// Keeps high-water-mark buffer length to avoid zeroing or reallocating across parses.
pub struct Stage1Index {
    /// Backing storage of structural byte offsets; active tokens live in `offsets[0..count]`.
    pub offsets: Vector<u32>,
    /// Number of valid structural offsets in `offsets[0..count]`.
    pub count: usize,
    /// `true` if any backslash byte was seen in the input (enables O(1) unescape skip checks).
    pub has_escapes: bool,
    /// Total logical input length in bytes.
    pub input_len: usize,
    /// Lazily allocated reusable 2-state mask scratch for `parallel::index_parallel` (0 bytes in 1T use).
    scratch_masks: Vector<u64>,
}

extend Stage1Index {
    /// Create an empty reusable structural index.
    pub fn new() Stage1Index {
        return Stage1Index {
            offsets: Vector::<u32>::new(),
            count: 0,
            has_escapes: false,
            input_len: 0,
            scratch_masks: Vector::<u64>::new(),
        };
    }

    /// Create a structural index pre-sized for `estimated_tokens` tokens.
    pub fn with_capacity(estimated_tokens: usize) Stage1Index {
        let mut v = Vector::<u32>::new();
        v.resize_default(estimated_tokens);
        return Stage1Index {
            offsets: v,
            count: 0,
            has_escapes: false,
            input_len: 0,
            scratch_masks: Vector::<u64>::new(),
        };
    }

    /// Ensure internal parallel mask scratch has at least `words` capacity without zeroing.
    pub fn reserve_parallel_masks(self: &mut Self, words: usize) *mut u64 {
        if self.scratch_masks.capacity() < words {
            let cur = self.scratch_masks.len();
            if words > cur {
                self.scratch_masks.reserve(words - cur);
            }
        }
        unsafe self.scratch_masks.set_len(words);
        return self.scratch_masks.as_mut_ptr();
    }

    /// Reset active token count without freeing or zeroing backing storage.
    @always_inline
    pub const fn clear(self: &mut Self) {
        self.count = 0;
        self.has_escapes = false;
        self.input_len = 0;
    }

    @always_inline
    pub const fn len(self: &Self) usize {
        return self.count;
    }

    @always_inline
    pub const fn as_slice(self: &Self) []u32 {
        return unsafe Slice::<u32> { ptr: self.offsets.as_ptr(), len: self.count };
    }
}

extend Stage1Index as Default {
    pub fn default() Stage1Index {
        return Stage1Index::new();
    }
}

// Branchless 64-bit backslash-escape parity across arbitrary runs of `\\`, carrying across blocks.
@always_inline
pub const fn compute_escaped(bs: u64, prev_esc: &mut u64) u64 {
    let pe = *prev_esc;
    let bs_un = bs & ~pe;
    let starts = bs_un & ~(bs_un << 1u64);
    let even_starts = starts & EVEN_BITS;
    let odd_starts = starts & ODD_BITS;
    let even_carries = bs_un.wrapping_add(even_starts);
    let (odd_carries, odd_ovf) = bs_un.overflowing_add(odd_starts);
    let even_span = even_carries ^ bs_un;
    let odd_span = odd_carries ^ bs_un;
    *prev_esc = if odd_ovf {
        1u64
    } else {
        0u64
    };
    return even_span & ODD_BITS | odd_span & EVEN_BITS | pe;
}

// Canonical bit-level specification of 64-bit prefix XOR (unique inverse of `y ^ (y << 1)`).
spec fn prefix_xor_step(x: u64, shift: u64) u64
    requires shift < 64u64
{
    return x ^ x << shift;
}

spec fn prefix_xor_spec(x0: u64) u64 {
    let x1 = prefix_xor_step(x0, 1u64);
    let x2 = prefix_xor_step(x1, 2u64);
    let x3 = prefix_xor_step(x2, 4u64);
    let x4 = prefix_xor_step(x3, 8u64);
    let x5 = prefix_xor_step(x4, 16u64);
    return prefix_xor_step(x5, 32u64);
}

// Algebraic GF(2) doubling step: if `a ^ (a << 1) == b ^ (b << k)`, then doubling with `a ^ (a << k)`
// cancels the `b << k` term and doubles the shift to `2*k` (and eliminates it completely at `k == 32`).
lemma xor_shift_double_step(a: u64, b: u64, k: u64)
    requires k == 2u64 || k == 4u64 || k == 8u64 || k == 16u64
    requires (a ^ a << 1u64) == (b ^ b << k)
    ensures (a ^ a << k ^ (a ^ a << k) << 1u64) == (b ^ b << k + k)
{
    let d = a ^ a << 1u64;
    if k == 2u64 {
        assert d == (b ^ b << 2u64) by {};
        assert (a ^ a << 2u64 ^ (a ^ a << 2u64) << 1u64) == (d ^ d << 2u64) by {};
        assert (d ^ d << 2u64) == (b ^ b << 4u64) by {};
    } else if k == 4u64 {
        assert d == (b ^ b << 4u64) by {};
        assert (a ^ a << 4u64 ^ (a ^ a << 4u64) << 1u64) == (d ^ d << 4u64) by {};
        assert (d ^ d << 4u64) == (b ^ b << 8u64) by {};
    } else if k == 8u64 {
        assert d == (b ^ b << 8u64) by {};
        assert (a ^ a << 8u64 ^ (a ^ a << 8u64) << 1u64) == (d ^ d << 8u64) by {};
        assert (d ^ d << 8u64) == (b ^ b << 16u64) by {};
    } else {
        assert d == (b ^ b << 16u64) by {};
        assert (a ^ a << 16u64 ^ (a ^ a << 16u64) << 1u64) == (d ^ d << 16u64) by {};
        assert (d ^ d << 16u64) == (b ^ b << 32u64) by {};
    }
}

lemma xor_shift_double_final(a: u64, b: u64)
    requires (a ^ a << 1u64) == (b ^ b << 32u64)
    ensures (a ^ a << 32u64 ^ (a ^ a << 32u64) << 1u64) == b
{}

// Portable prefix-XOR over 64 bits (used when neither PMULL nor PCLMULQDQ is available).
@always_inline
@refines(prefix_xor_spec)
const fn prefix_xor_portable(x0: u64) u64
    ensures |r| (r ^ r << 1u64) == x0
{
    let x1 = x0 ^ x0 << 1u64;
    assert (x1 ^ x1 << 1u64) == (x0 ^ x0 << 2u64) by {};
    xor_shift_double_step(x1, x0, 2u64);
    let x2 = x1 ^ x1 << 2u64;
    xor_shift_double_step(x2, x0, 4u64);
    let x3 = x2 ^ x2 << 4u64;
    xor_shift_double_step(x3, x0, 8u64);
    let x4 = x3 ^ x3 << 8u64;
    xor_shift_double_step(x4, x0, 16u64);
    let x5 = x4 ^ x4 << 16u64;
    xor_shift_double_final(x5, x0);
    return x5 ^ x5 << 32u64;
}

@arch(aarch64)
@target_feature([cpu::Feature::Pmull])
@always_inline
@trusted
fn prefix_xor_pmull(x: u64) u64
    ensures |r| r == prefix_xor_spec(x) && (r ^ r << 1u64) == x
{
    return a64::pmull(x, 0xFFFF_FFFF_FFFF_FFFFu64) as u64;
}

@arch(x86_64)
@target_feature([cpu::Feature::Pclmulqdq])
@always_inline
@trusted
pub(package) fn prefix_xor_pclmul(x: u64) u64
    ensures |r| r == prefix_xor_spec(x) && (r ^ r << 1u64) == x
{
    let a = Simd::<u64, 2>::from_array([x, 0u64]);
    let b = Simd::<u64, 2>::from_array([0xFFFF_FFFF_FFFF_FFFFu64, 0u64]);
    return x86::clmul::<0>(a, b)[0];
}

// Exact bit extraction (writes strictly `popcount(bits0)` entries; safe for parallel disjoint slices).
@always_inline
pub unsafe const fn extract_bits_64(dst: *mut u32, count0: usize, base: u32, bits0: u64) usize {
    let mut bits = bits0;
    let mut cnt = count0;
    while bits != 0u64 {
        *(dst + cnt) = base.wrapping_add(bits.trailing_zeros() as u32);
        bits &= bits.wrapping_sub(1u64);
        if bits == 0u64 {
            return cnt.wrapping_add(1);
        }
        *(dst + cnt.wrapping_add(1)) = base.wrapping_add(bits.trailing_zeros() as u32);
        bits &= bits.wrapping_sub(1u64);
        if bits == 0u64 {
            return cnt.wrapping_add(2);
        }
        *(dst + cnt.wrapping_add(2)) = base.wrapping_add(bits.trailing_zeros() as u32);
        bits &= bits.wrapping_sub(1u64);
        if bits == 0u64 {
            return cnt.wrapping_add(3);
        }
        *(dst + cnt.wrapping_add(3)) = base.wrapping_add(bits.trailing_zeros() as u32);
        bits &= bits.wrapping_sub(1u64);
        cnt = cnt.wrapping_add(4);
    }
    return cnt;
}

// Branchless 8+8+8 bit flattening into direct pointer `out`.
// Caller must guarantee at least 64 entries of writable slack past `out`.
@arch(aarch64)
@always_inline
unsafe const fn extract_bits_64_into(out: *mut u32, base: u32, bits0: u64) {
    let mut bits = bits0;
    *(out + 0) = base.wrapping_add(bits.trailing_zeros() as u32);
    bits &= bits.wrapping_sub(1u64);
    *(out + 1) = base.wrapping_add(bits.trailing_zeros() as u32);
    bits &= bits.wrapping_sub(1u64);
    *(out + 2) = base.wrapping_add(bits.trailing_zeros() as u32);
    bits &= bits.wrapping_sub(1u64);
    *(out + 3) = base.wrapping_add(bits.trailing_zeros() as u32);
    bits &= bits.wrapping_sub(1u64);
    *(out + 4) = base.wrapping_add(bits.trailing_zeros() as u32);
    bits &= bits.wrapping_sub(1u64);
    *(out + 5) = base.wrapping_add(bits.trailing_zeros() as u32);
    bits &= bits.wrapping_sub(1u64);
    *(out + 6) = base.wrapping_add(bits.trailing_zeros() as u32);
    bits &= bits.wrapping_sub(1u64);
    *(out + 7) = base.wrapping_add(bits.trailing_zeros() as u32);
    bits &= bits.wrapping_sub(1u64);
    if bits != 0u64 {
        *(out + 8) = base.wrapping_add(bits.trailing_zeros() as u32);
        bits &= bits.wrapping_sub(1u64);
        *(out + 9) = base.wrapping_add(bits.trailing_zeros() as u32);
        bits &= bits.wrapping_sub(1u64);
        *(out + 10) = base.wrapping_add(bits.trailing_zeros() as u32);
        bits &= bits.wrapping_sub(1u64);
        *(out + 11) = base.wrapping_add(bits.trailing_zeros() as u32);
        bits &= bits.wrapping_sub(1u64);
        *(out + 12) = base.wrapping_add(bits.trailing_zeros() as u32);
        bits &= bits.wrapping_sub(1u64);
        *(out + 13) = base.wrapping_add(bits.trailing_zeros() as u32);
        bits &= bits.wrapping_sub(1u64);
        *(out + 14) = base.wrapping_add(bits.trailing_zeros() as u32);
        bits &= bits.wrapping_sub(1u64);
        *(out + 15) = base.wrapping_add(bits.trailing_zeros() as u32);
        bits &= bits.wrapping_sub(1u64);
        if bits != 0u64 {
            *(out + 16) = base.wrapping_add(bits.trailing_zeros() as u32);
            bits &= bits.wrapping_sub(1u64);
            *(out + 17) = base.wrapping_add(bits.trailing_zeros() as u32);
            bits &= bits.wrapping_sub(1u64);
            *(out + 18) = base.wrapping_add(bits.trailing_zeros() as u32);
            bits &= bits.wrapping_sub(1u64);
            *(out + 19) = base.wrapping_add(bits.trailing_zeros() as u32);
            bits &= bits.wrapping_sub(1u64);
            *(out + 20) = base.wrapping_add(bits.trailing_zeros() as u32);
            bits &= bits.wrapping_sub(1u64);
            *(out + 21) = base.wrapping_add(bits.trailing_zeros() as u32);
            bits &= bits.wrapping_sub(1u64);
            *(out + 22) = base.wrapping_add(bits.trailing_zeros() as u32);
            bits &= bits.wrapping_sub(1u64);
            *(out + 23) = base.wrapping_add(bits.trailing_zeros() as u32);
            bits &= bits.wrapping_sub(1u64);
            if unlikely(bits != 0u64) {
                let mut p = out + 24;
                while bits != 0u64 {
                    *p = base.wrapping_add(bits.trailing_zeros() as u32);
                    bits &= bits.wrapping_sub(1u64);
                    p = p + 1;
                }
            }
        }
    }
}

@arch(aarch64)
@always_inline
unsafe const fn extract_bits_64_ptr(out: *mut u32, base: u32, bits0: u64) *mut u32 {
    let cnt = bits0.count_ones();
    extract_bits_64_into(out, base, bits0);
    return out + cnt;
}

// Extract set bit positions from a 32-bit mask (stored in the low 32 bits of `bits0`) into `out`.
// Writes an initial 8-word pack then 4-word packs (at most 7 slack u32s past `out + popcnt(bits0)`).
@arch(aarch64)
@always_inline
unsafe const fn extract_bits_32_into(out: *mut u32, base: u32, bits0: u64) {
    let mut bits = bits0;
    *out = base.wrapping_add(bits.trailing_zeros() as u32);
    bits &= bits.wrapping_sub(1u64);
    *(out + 1) = base.wrapping_add(bits.trailing_zeros() as u32);
    bits &= bits.wrapping_sub(1u64);
    *(out + 2) = base.wrapping_add(bits.trailing_zeros() as u32);
    bits &= bits.wrapping_sub(1u64);
    *(out + 3) = base.wrapping_add(bits.trailing_zeros() as u32);
    bits &= bits.wrapping_sub(1u64);
    *(out + 4) = base.wrapping_add(bits.trailing_zeros() as u32);
    bits &= bits.wrapping_sub(1u64);
    *(out + 5) = base.wrapping_add(bits.trailing_zeros() as u32);
    bits &= bits.wrapping_sub(1u64);
    *(out + 6) = base.wrapping_add(bits.trailing_zeros() as u32);
    bits &= bits.wrapping_sub(1u64);
    *(out + 7) = base.wrapping_add(bits.trailing_zeros() as u32);
    bits &= bits.wrapping_sub(1u64);
    if bits != 0u64 {
        *(out + 8) = base.wrapping_add(bits.trailing_zeros() as u32);
        bits &= bits.wrapping_sub(1u64);
        *(out + 9) = base.wrapping_add(bits.trailing_zeros() as u32);
        bits &= bits.wrapping_sub(1u64);
        *(out + 10) = base.wrapping_add(bits.trailing_zeros() as u32);
        bits &= bits.wrapping_sub(1u64);
        *(out + 11) = base.wrapping_add(bits.trailing_zeros() as u32);
        bits &= bits.wrapping_sub(1u64);
        if unlikely(bits != 0u64) {
            let mut p = out + 12;
            while bits != 0u64 {
                *p = base.wrapping_add(bits.trailing_zeros() as u32);
                bits &= bits.wrapping_sub(1u64);
                p = p + 1;
            }
        }
    }
}

// Split-32 64-bit bit-extractor: splits `bits0` into two independent 32-bit halves (`lo`, `hi`) and
// computes both popcounts in a single SIMD `cnt` op so the OoO engine overlaps both `bits &= bits - 1`
// chains (halving serial latency on dense JSON). `hi` writes strictly after `lo` in program order at
// `out + popcnt(lo)`, cleanly overwriting any slack words from `lo`.
@arch(aarch64)
@always_inline
unsafe const fn extract_bits_64_split32_ptr(out: *mut u32, base: u32, bits0: u64) *mut u32 {
    let cnts_v = ptr::bit_cast::<Simd<u32, 2>, u64>(bits0).count_ones();
    let cnts = ptr::bit_cast::<u64, Simd<u32, 2>>(cnts_v);
    let cnt_lo = (cnts as u32) as usize;
    let cnt_hi = (cnts >> 32u64) as usize;
    let out_hi = out + cnt_lo;
    let lo = (bits0 as u32) as u64;
    let hi = bits0 >> 32u64;
    if likely(lo != 0u64) {
        extract_bits_32_into(out, base, lo);
    }
    if likely(hi != 0u64) {
        extract_bits_32_into(out_hi, base.wrapping_add(32u32), hi);
    }
    return out_hi + cnt_hi;
}

// Canonical specification of `bit_lut_entry_u8(m)` and the SWAR `<= 4 set bits` byte guard.
spec fn bit_lut_entry_valid(m: u8, r: [u32; 4]) bool {
    let cnt = m.count_ones();
    let swar_ok = ((cnt as u8).wrapping_add(3u8) & 0x08u8) == 0u8;
    let ok0 = cnt == 0 || r[0] < 8u32 && (m as u32 & 1u32 << r[0]) != 0u32;
    let ok1 = cnt <= 1 || r[1] < 8u32 && r[0] < r[1] && (m as u32 & 1u32 << r[1]) != 0u32;
    let ok2 = cnt <= 2 || r[2] < 8u32 && r[1] < r[2] && (m as u32 & 1u32 << r[2]) != 0u32;
    let ok3 = cnt <= 3 || r[3] < 8u32 && r[2] < r[3] && (m as u32 & 1u32 << r[3]) != 0u32;
    let recon = if cnt >= 1 && r[0] < 8u32 {
        1u32 << r[0]
    } else {
        0u32
    } | if cnt >= 2 && r[1] < 8u32 {
        1u32 << r[1]
    } else {
        0u32
    } | if cnt >= 3 && r[2] < 8u32 {
        1u32 << r[2]
    } else {
        0u32
    } | if cnt >= 4 && r[3] < 8u32 {
        1u32 << r[3]
    } else {
        0u32
    };
    return swar_ok == cnt <= 4 && ok0 && ok1 && ok2 && ok3 && (cnt <= 4 ==> recon == m as u32);
}

// Exhaustively verified per-byte bit-position extractor for `BIT_LUT_U32X4` (all 256 `u8` masks).
// Proves that for every byte `m` with <= 4 set bits, the extracted positions are strictly ordered
// in `0..8` and reconstruct `m` exactly, and that the SWAR `((c + 3) & 8) == 0` guard holds iff `c <= 4`.
@prove_exhaustive
pub const fn bit_lut_entry_u8(m: u8) [u32; 4]
    ensures |r| bit_lut_entry_valid(m, r)
{
    let mut out: [u32; 4] = [0u32; 4];
    let mut bits = m as u32;
    let mut k: usize = 0;
    while bits != 0u32 && k < 4 {
        out[k] = bits.trailing_zeros() as u32;
        bits &= bits.wrapping_sub(1u32);
        k += 1;
    }
    return out;
}

// 256-entry compile-time lookup table mapping an 8-bit structural mask `m` to the lane indices
// (0..7) of its lowest up to 4 set bits as four `u32` values (4 KiB total, L1d-resident).
const fn make_bit_lut_u32x4() [u32; 1024] {
    let mut tbl: [u32; 1024] = [0u32; 1024];
    for m in 0..256 {
        let entry = bit_lut_entry_u8(m as u8);
        let base = m as usize * 4;
        tbl[base] = entry[0];
        tbl[base + 1] = entry[1];
        tbl[base + 2] = entry[2];
        tbl[base + 3] = entry[3];
    }
    return tbl;
}

pub const BIT_LUT_U32X4: [u32; 1024] = make_bit_lut_u32x4();

// Portable branchless 8-byte SIMD LUT bit-extractor for x86_64 (SSE2/AVX2/AVX-512) and Wasm SIMD128.
// Uses SWAR per-byte popcount (`cnts`) and emits 8 independent 16-byte `Simd::<u32, 4>` LUT stores
// whenever every byte has <= 4 set bits, falling back to exact `extract_bits_64` on dense bytes.
// Caller must guarantee >= 64 slack `u32` entries past `out`.
@always_inline
pub unsafe const fn extract_bits_64_lut_ptr_swar(out: *mut u32, base: u32, bits0: u64, lut: *const u32) *mut u32 {
    let mut x = bits0;
    x = x.wrapping_sub(x >> 1u64 & 0x5555_5555_5555_5555u64);
    x = (x & 0x3333_3333_3333_3333u64).wrapping_add(x >> 2u64 & 0x3333_3333_3333_3333u64);
    let cnts = x.wrapping_add(x >> 4u64) & 0x0F0F_0F0F_0F0F_0F0Fu64;
    if likely((cnts.wrapping_add(0x0303_0303_0303_0303u64) & 0x0808_0808_0808_0808u64) == 0u64) {
        let p0 = out;
        let p1 = p0 + (cnts & 0xFFu64) as usize;
        let p2 = p1 + (cnts >> 8u64 & 0xFFu64) as usize;
        let p3 = p2 + (cnts >> 16u64 & 0xFFu64) as usize;
        let p4 = p3 + (cnts >> 24u64 & 0xFFu64) as usize;
        let p5 = p4 + (cnts >> 32u64 & 0xFFu64) as usize;
        let p6 = p5 + (cnts >> 40u64 & 0xFFu64) as usize;
        let p7 = p6 + (cnts >> 48u64 & 0xFFu64) as usize;
        let p8 = p7 + (cnts >> 56u64) as usize;

        let vb0 = Simd::<u32, 4>::splat(base);
        let v8 = Simd::<u32, 4>::splat(8u32);
        let vb1 = vb0.wrapping_add(v8);
        let vb2 = vb1.wrapping_add(v8);
        let vb3 = vb2.wrapping_add(v8);
        let vb4 = vb3.wrapping_add(v8);
        let vb5 = vb4.wrapping_add(v8);
        let vb6 = vb5.wrapping_add(v8);
        let vb7 = vb6.wrapping_add(v8);

        store_unaligned::<u32, 4>(
            p0,
            load_unaligned::<u32, 4>(lut + ((bits0 & 0xFFu64) as usize << 2)).wrapping_add(vb0),
        );
        store_unaligned::<u32, 4>(
            p1,
            load_unaligned::<u32, 4>(lut + ((bits0 >> 8u64 & 0xFFu64) as usize << 2)).wrapping_add(vb1),
        );
        store_unaligned::<u32, 4>(
            p2,
            load_unaligned::<u32, 4>(lut + ((bits0 >> 16u64 & 0xFFu64) as usize << 2)).wrapping_add(vb2),
        );
        store_unaligned::<u32, 4>(
            p3,
            load_unaligned::<u32, 4>(lut + ((bits0 >> 24u64 & 0xFFu64) as usize << 2)).wrapping_add(vb3),
        );
        store_unaligned::<u32, 4>(
            p4,
            load_unaligned::<u32, 4>(lut + ((bits0 >> 32u64 & 0xFFu64) as usize << 2)).wrapping_add(vb4),
        );
        store_unaligned::<u32, 4>(
            p5,
            load_unaligned::<u32, 4>(lut + ((bits0 >> 40u64 & 0xFFu64) as usize << 2)).wrapping_add(vb5),
        );
        store_unaligned::<u32, 4>(
            p6,
            load_unaligned::<u32, 4>(lut + ((bits0 >> 48u64 & 0xFFu64) as usize << 2)).wrapping_add(vb6),
        );
        store_unaligned::<u32, 4>(
            p7,
            load_unaligned::<u32, 4>(lut + ((bits0 >> 56u64) as usize << 2)).wrapping_add(vb7),
        );
        return p8;
    }
    let n = extract_bits_64(out, 0, base, bits0);
    return out + n;
}

// Branchless 8-byte SIMD LUT bit-extractor for AArch64 NEON.
// Uses a single `cnt v.8b, v.8b` to get all 8 per-byte popcounts simultaneously. When every byte
// has <= 4 set bits (checked in one SWAR test across all 8 bytes), performs 8 independent
// `ldr q + add v.4s + str q` vector stores in ascending order with zero serial `blsr` chains and
// zero per-byte branches. Caller must guarantee >= 64 slack `u32` entries past `out`.
@arch(aarch64)
@target_feature([cpu::Feature::Neon])
@always_inline
pub unsafe const fn extract_bits_64_lut_ptr(out: *mut u32, base: u32, bits0: u64, lut: *const u32) *mut u32 {
    let cnts_v = ptr::bit_cast::<Simd<u8, 8>, u64>(bits0).count_ones();
    let cnts = ptr::bit_cast::<u64, Simd<u8, 8>>(cnts_v);
    // Each byte `c_k` is in 0..=8. Adding 3 sets bit 3 (0x08) iff `c_k >= 5`.
    if likely((cnts.wrapping_add(0x0303_0303_0303_0303u64) & 0x0808_0808_0808_0808u64) == 0u64) {
        let p0 = out;
        let p1 = p0 + (cnts & 0xFFu64) as usize;
        let p2 = p1 + (cnts >> 8u64 & 0xFFu64) as usize;
        let p3 = p2 + (cnts >> 16u64 & 0xFFu64) as usize;
        let p4 = p3 + (cnts >> 24u64 & 0xFFu64) as usize;
        let p5 = p4 + (cnts >> 32u64 & 0xFFu64) as usize;
        let p6 = p5 + (cnts >> 40u64 & 0xFFu64) as usize;
        let p7 = p6 + (cnts >> 48u64 & 0xFFu64) as usize;
        let p8 = p7 + (cnts >> 56u64) as usize;

        let vb0 = Simd::<u32, 4>::splat(base);
        let v8 = Simd::<u32, 4>::splat(8u32);
        let vb1 = vb0.wrapping_add(v8);
        let vb2 = vb1.wrapping_add(v8);
        let vb3 = vb2.wrapping_add(v8);
        let vb4 = vb3.wrapping_add(v8);
        let vb5 = vb4.wrapping_add(v8);
        let vb6 = vb5.wrapping_add(v8);
        let vb7 = vb6.wrapping_add(v8);

        store_unaligned::<u32, 4>(
            p0,
            load_unaligned::<u32, 4>(lut + ((bits0 & 0xFFu64) as usize << 2)).wrapping_add(vb0),
        );
        store_unaligned::<u32, 4>(
            p1,
            load_unaligned::<u32, 4>(lut + ((bits0 >> 8u64 & 0xFFu64) as usize << 2)).wrapping_add(vb1),
        );
        store_unaligned::<u32, 4>(
            p2,
            load_unaligned::<u32, 4>(lut + ((bits0 >> 16u64 & 0xFFu64) as usize << 2)).wrapping_add(vb2),
        );
        store_unaligned::<u32, 4>(
            p3,
            load_unaligned::<u32, 4>(lut + ((bits0 >> 24u64 & 0xFFu64) as usize << 2)).wrapping_add(vb3),
        );
        store_unaligned::<u32, 4>(
            p4,
            load_unaligned::<u32, 4>(lut + ((bits0 >> 32u64 & 0xFFu64) as usize << 2)).wrapping_add(vb4),
        );
        store_unaligned::<u32, 4>(
            p5,
            load_unaligned::<u32, 4>(lut + ((bits0 >> 40u64 & 0xFFu64) as usize << 2)).wrapping_add(vb5),
        );
        store_unaligned::<u32, 4>(
            p6,
            load_unaligned::<u32, 4>(lut + ((bits0 >> 48u64 & 0xFFu64) as usize << 2)).wrapping_add(vb6),
        );
        store_unaligned::<u32, 4>(
            p7,
            load_unaligned::<u32, 4>(lut + ((bits0 >> 56u64) as usize << 2)).wrapping_add(vb7),
        );
        return p8;
    }
    return extract_bits_64_split32_ptr(out, base, bits0);
}

/// Bitmask bundle for a 64-byte JSON block.
@derive(Copy)
pub struct BlockMasks {
    pub bs: u64,
    pub quotes: u64,
    pub op: u64,
    pub ws: u64,
    pub ctrl: u64,
}

// Classify 4x16 bytes into 64-bit masks using portable 16-byte SIMD (`vqtbl1q_u8` / `pshufb`).
@always_inline
const fn classify_block64_16(v0: u8x16, v1: u8x16, v2: u8x16, v3: u8x16) BlockMasks {
    let lo_lut = Simd::<u8, 16>::from_array(LUT_LO);
    let hi_lut = Simd::<u8, 16>::from_array(LUT_HI);
    let q_v = Simd::<u8, 16>::splat(b'"');
    let bs_v = Simd::<u8, 16>::splat(b'\\');
    let ctrl_v = Simd::<u8, 16>::splat(0x20u8);
    let mask_lo = Simd::<u8, 16>::splat(0x0Fu8);
    let ws_bits = Simd::<u8, 16>::splat(0x03u8);
    let op_bits = Simd::<u8, 16>::splat(0x1Cu8);
    let zero = Simd::<u8, 16>::splat(0u8);

    let c0 = simd::swizzle_or_zero(lo_lut, v0 & mask_lo) & simd::swizzle_or_zero(hi_lut, v0 >> 4u8);
    let c1 = simd::swizzle_or_zero(lo_lut, v1 & mask_lo) & simd::swizzle_or_zero(hi_lut, v1 >> 4u8);
    let c2 = simd::swizzle_or_zero(lo_lut, v2 & mask_lo) & simd::swizzle_or_zero(hi_lut, v2 >> 4u8);
    let c3 = simd::swizzle_or_zero(lo_lut, v3 & mask_lo) & simd::swizzle_or_zero(hi_lut, v3 >> 4u8);

    let bs = v0.equal(bs_v).to_bits() | v1.equal(bs_v).to_bits() << 16u64 | v2.equal(bs_v).to_bits() << 32u64 | v3.equal(
        bs_v,
    ).to_bits() << 48u64;
    let quotes = v0.equal(q_v).to_bits() | v1.equal(q_v).to_bits() << 16u64 | v2.equal(q_v).to_bits() << 32u64 | v3.equal(
        q_v,
    ).to_bits() << 48u64;
    let ws = (c0 & ws_bits).not_equal(zero).to_bits() | (c1 & ws_bits).not_equal(zero).to_bits() << 16u64 | (c2 & ws_bits).not_equal(
        zero,
    ).to_bits() << 32u64 | (c3 & ws_bits).not_equal(zero).to_bits() << 48u64;
    let op = (c0 & op_bits).not_equal(zero).to_bits() | (c1 & op_bits).not_equal(zero).to_bits() << 16u64 | (c2 & op_bits).not_equal(
        zero,
    ).to_bits() << 32u64 | (c3 & op_bits).not_equal(zero).to_bits() << 48u64;
    let ctrl = v0.less_than(ctrl_v).to_bits() | v1.less_than(ctrl_v).to_bits() << 16u64 | v2.less_than(ctrl_v).to_bits() << 32u64 | v3.less_than(
        ctrl_v,
    ).to_bits() << 48u64;
    return BlockMasks { bs: bs, quotes: quotes, op: op, ws: ws, ctrl: ctrl };
}

// Per-block state machine shared across all ISA kernels.
// Updates `prev_esc`, `prev_in_str`, `prev_iter_ends_pseudo_pred`, `ctrl_err`, `saw_bs`
// and returns the 64-bit structural token mask for this block.
@always_inline
const fn step_block_masks(
    m: BlockMasks,
    valid_mask: u64,
    in_string_raw: u64,
    unescaped_quotes: u64,
    prev_in_str: &mut u64,
    prev_pseudo_pred: &mut u64,
    ctrl_err: &mut u64,
    saw_bs: &mut bool,
) u64 {
    if m.bs != 0u64 {
        *saw_bs = true;
    }
    let in_str = in_string_raw ^ *prev_in_str;
    // Update prev_in_str to all-ones if bit 63 is 1, else 0 (signed arithmetic shift right by 63).
    *prev_in_str = (in_str as i64 >> 63) as u64;

    // Any unescaped control character (< 0x20) inside a string (excluding quotes) is a syntax error!
    let inside_str_body = in_str & ~unescaped_quotes;
    *ctrl_err |= m.ctrl & inside_str_body & valid_mask;

    let op = m.op & ~in_str;
    let ws = m.ws & ~in_str;
    let opening_quotes = unescaped_quotes & in_str;
    let closing_quotes = unescaped_quotes & ~in_str;

    // A scalar token starts at any byte outside strings/quotes/ws/ops that follows ws, op, or closing quote.
    let pseudo_pred = op | ws | closing_quotes;
    let follows_nonquote_scalar = pseudo_pred << 1u64 | *prev_pseudo_pred;
    *prev_pseudo_pred = pseudo_pred >> 63u64;

    let scalar_bytes = ~(pseudo_pred | in_str);
    let scalar_starts = scalar_bytes & follows_nonquote_scalar;

    return (op | opening_quotes | scalar_starts) & valid_mask;
}

// Canonical specs for full 64-byte state-machine step when `bs == 0 && ws == 0 && ctrl == 0`.
spec fn step_block_clean_mask(op_raw: u64, in_string_raw: u64, quotes: u64, prev_in_str: u64, prev_pseudo_pred: u64) u64 {
    let in_str = in_string_raw ^ prev_in_str;
    let not_in_str = ~in_str;
    let op = op_raw & not_in_str;
    let opening_quotes = quotes & in_str;
    let closing_quotes = quotes & not_in_str;
    let pseudo_pred = op | closing_quotes;
    let follows = pseudo_pred << 1u64 | prev_pseudo_pred;
    let scalar_starts = ~(pseudo_pred | in_str) & follows;
    return op | opening_quotes | scalar_starts;
}

spec fn step_block_clean_next_in_str(in_string_raw: u64, prev_in_str: u64) u64 {
    let in_str = in_string_raw ^ prev_in_str;
    return (in_str as i64 >> 63) as u64;
}

spec fn step_block_clean_next_pseudo(op_raw: u64, in_string_raw: u64, quotes: u64, prev_in_str: u64) u64 {
    let in_str = in_string_raw ^ prev_in_str;
    let not_in_str = ~in_str;
    let pseudo_pred = op_raw & not_in_str | quotes & not_in_str;
    return pseudo_pred >> 63u64;
}

// Fast inline 64-byte state-machine step when `bs == 0`, `ws == 0`, `ctrl == 0`, `prev_esc == 0`
// (true for >99% of blocks in compact JSON). Proved equivalent to `step_block_masks_full` on clean blocks.
@always_inline
const fn step_block_fast_clean(
    op_raw: u64,
    in_string_raw: u64,
    quotes: u64,
    prev_in_str: &mut u64,
    prev_pseudo_pred: &mut u64,
) u64
    ensures |r| r == step_block_clean_mask(op_raw, in_string_raw, quotes, old(*prev_in_str), old(*prev_pseudo_pred))
    ensures *prev_in_str == step_block_clean_next_in_str(in_string_raw, old(*prev_in_str))
    ensures *prev_pseudo_pred == step_block_clean_next_pseudo(op_raw, in_string_raw, quotes, old(*prev_in_str))
{
    let in_str = in_string_raw ^ *prev_in_str;
    *prev_in_str = (in_str as i64 >> 63) as u64;
    let not_in_str = ~in_str;
    let op = op_raw & not_in_str;
    let opening_quotes = quotes & in_str;
    let closing_quotes = quotes & not_in_str;
    let pseudo_pred = op | closing_quotes;
    let follows = pseudo_pred << 1u64 | *prev_pseudo_pred;
    *prev_pseudo_pred = pseudo_pred >> 63u64;
    let scalar_starts = ~(pseudo_pred | in_str) & follows;
    return op | opening_quotes | scalar_starts;
}

// Fast specialization of `step_block_masks` for full 64-byte blocks (`valid_mask == ~0u64`).
@arch(aarch64)
@always_inline
const fn step_block_masks_full(
    bs: u64,
    op_raw: u64,
    ws_raw: u64,
    ctrl: u64,
    in_string_raw: u64,
    unescaped_quotes: u64,
    prev_in_str: &mut u64,
    prev_pseudo_pred: &mut u64,
    ctrl_err: &mut u64,
    saw_bs: &mut bool,
) u64
    ensures |r| bs == 0u64 && ws_raw == 0u64 && ctrl == 0u64 ==> r == step_block_clean_mask(
        op_raw,
        in_string_raw,
        unescaped_quotes,
        old(*prev_in_str),
        old(*prev_pseudo_pred),
    )
    ensures *prev_in_str == step_block_clean_next_in_str(in_string_raw, old(*prev_in_str))
    ensures bs == 0u64 && ws_raw == 0u64 && ctrl == 0u64 ==> *prev_pseudo_pred == step_block_clean_next_pseudo(
        op_raw,
        in_string_raw,
        unescaped_quotes,
        old(*prev_in_str),
    ) && *ctrl_err == old(*ctrl_err) && *saw_bs == old(*saw_bs)
{
    if bs != 0u64 {
        *saw_bs = true;
    }
    let in_str = in_string_raw ^ *prev_in_str;
    *prev_in_str = (in_str as i64 >> 63) as u64;
    *ctrl_err |= ctrl & (in_str & ~unescaped_quotes);

    let not_in_str = ~in_str;
    let op = op_raw & not_in_str;
    let ws = ws_raw & not_in_str;
    let opening_quotes = unescaped_quotes & in_str;
    let closing_quotes = unescaped_quotes & not_in_str;

    let pseudo_pred = op | ws | closing_quotes;
    assert ws_raw == 0u64 ==> ws == 0u64 && pseudo_pred == (op | closing_quotes) by {};
    let follows_nonquote_scalar = pseudo_pred << 1u64 | *prev_pseudo_pred;
    *prev_pseudo_pred = pseudo_pred >> 63u64;

    let scalar_starts = ~(pseudo_pred | in_str) & follows_nonquote_scalar;
    return op | opening_quotes | scalar_starts;
}

// Kernel signature for runtime dispatch.
type Stage1Kernel = fn(*const u8, usize, bool, &mut Stage1Index) Stage1Error;

// Ensure `idx.offsets` has room for `used + 64` entries.
@always_inline
fn ensure_offset_room(idx: &mut Stage1Index, used: usize) *mut u32 {
    if unlikely(used + 64 > idx.offsets.len()) {
        let mut new_len = idx.offsets.len() * 2;
        if new_len < used + 1024 {
            new_len = used + 1024;
        }
        idx.offsets.resize_default(new_len);
    }
    return idx.offsets.as_mut_ptr();
}

// Portable 16-byte SIMD kernel (fallback on aarch64 and x86_64).
@arch(aarch64 | x86_64)
fn stage1_portable(p: *const u8, n: usize, check_utf8: bool, idx: &mut Stage1Index) Stage1Error {
    idx.clear();
    idx.input_len = n;
    if n == 0 {
        return Empty;
    }
    let init_cap = n / 4 + 64;
    if idx.offsets.len() < init_cap {
        idx.offsets.resize_default(init_cap);
    }

    let mut prev_esc: u64 = 0u64;
    let mut prev_in_str: u64 = 0u64;
    let mut prev_pseudo_pred: u64 = 1u64; // byte 0 can start a scalar token
    let mut ctrl_err: u64 = 0u64;
    let mut saw_bs = false;
    let mut utf8_chk = utf8::Utf8Checker::new();
    let mut used: usize = 0;

    let mut i: usize = 0;
    while i < n {
        let v0 = unsafe load_unaligned::<u8, 16>(p + i);
        let v1 = unsafe load_unaligned::<u8, 16>(p + i + 16);
        let v2 = unsafe load_unaligned::<u8, 16>(p + i + 32);
        let v3 = unsafe load_unaligned::<u8, 16>(p + i + 48);

        if check_utf8 {
            if i + 64 <= n {
                utf8_chk.check_chunk64(v0, v1, v2, v3);
            } else {
                // Tail bytes past `n` are guaranteed 0x00 (valid ASCII) by PaddedBuf contract.
                utf8_chk.check_chunk64(v0, v1, v2, v3);
            }
        }

        let m = classify_block64_16(v0, v1, v2, v3);
        let rem = n - i;
        let valid_mask: u64 = if rem >= 64 {
            0xFFFF_FFFF_FFFF_FFFFu64
        } else {
            (1u64 << rem as u64) - 1u64
        };

        let escaped = compute_escaped(m.bs & valid_mask, &mut prev_esc);
        let unescaped_quotes = m.quotes & valid_mask & ~escaped;
        let in_str_raw = prefix_xor_portable(unescaped_quotes);

        let structurals = step_block_masks(
            m,
            valid_mask,
            in_str_raw,
            unescaped_quotes,
            &mut prev_in_str,
            &mut prev_pseudo_pred,
            &mut ctrl_err,
            &mut saw_bs,
        );
        if structurals != 0u64 {
            let dst = ensure_offset_room(idx, used);
            used = unsafe extract_bits_64(dst, used, i as u32, structurals);
        }
        i = i.wrapping_add(64);
    }

    idx.count = used;
    idx.has_escapes = saw_bs;

    if prev_in_str != 0u64 {
        return UnclosedString;
    }
    if ctrl_err != 0u64 {
        return UnescapedControlChar;
    }
    if check_utf8 && !utf8_chk.finish() {
        return InvalidUtf8;
    }
    if used == 0 {
        return Empty;
    }
    return Ok;
}

const NEON_BIT_MASK: [u8; 16] = [
    0x01u8,
    0x02u8,
    0x04u8,
    0x08u8,
    0x10u8,
    0x20u8,
    0x40u8,
    0x80u8,
    0x01u8,
    0x02u8,
    0x04u8,
    0x08u8,
    0x10u8,
    0x20u8,
    0x40u8,
    0x80u8,
];

@arch(aarch64)
@target_feature([cpu::Feature::Neon])
@always_inline
fn neon_movemask_bulk(p0: u8x16, p1: u8x16, p2: u8x16, p3: u8x16) u64 {
    let t0 = a64::pairwise_add_u8(p0, p1);
    let t1 = a64::pairwise_add_u8(p2, p3);
    let t2 = a64::pairwise_add_u8(t0, t1);
    let t3 = a64::pairwise_add_u8(t2, t2);
    return ptr::bit_cast::<u64x2, u8x16>(t3)[0];
}

@arch(aarch64)
struct Stage1A64State {
    prev_esc: u64,
    prev_in_str: u64,
    prev_pseudo_pred: u64,
    ctrl_err: u64,
    used: usize,
    saw_bs: bool,
    has_non_ascii: bool,
}

// Extended two-LUT nibble classifier for AArch64 NEON:
// - `ws`   = c & 0x03 != 0  (' ', '\t', '\n', '\r')
// - `op`   = c & 0x1C != 0  ('{', '}', '[', ']', ':', ',')
// - `bs`   = c & 0x40 != 0  ('\\')
// - `ctrl` = c & 0x80 != 0  (b < 0x20)
// Lets a single `max_u8(c_or & 0xC3) != 0` test `ws`, `bs`, and `ctrl` simultaneously!
@arch(aarch64)
const LUT_LO_A64: [u8; 16] = [
    0x81u8,
    0x80u8,
    0x80u8,
    0x80u8,
    0x80u8,
    0x80u8,
    0x80u8,
    0x80u8,
    0x80u8,
    0x82u8,
    0x86u8,
    0x90u8,
    0xC8u8,
    0x92u8,
    0x80u8,
    0x80u8,
];
@arch(aarch64)
const LUT_HI_A64: [u8; 16] = [
    0x82u8,
    0x80u8,
    0x09u8,
    0x04u8,
    0x00u8,
    0x50u8,
    0x00u8,
    0x10u8,
    0x00u8,
    0x00u8,
    0x00u8,
    0x00u8,
    0x00u8,
    0x00u8,
    0x00u8,
    0x00u8,
];

// Pure leaf 2x64-byte (128B/iter) SIMD kernel (ZERO `bl` calls anywhere in the function!) so
// AArch64 keeps NEON vectors and LUTs in v0..v31 without caller-saved register spills across the loop.
@arch(aarch64)
@target_feature([cpu::Feature::Pmull])
@noinline
unsafe fn stage1_aarch64_pmull_leaf(
    p: *const u8,
    start: usize,
    chunk_end: usize,
    n: usize,
    dst: *mut u32,
    st: &mut Stage1A64State,
) {
    let lo_lut = Simd::<u8, 16>::from_array(LUT_LO_A64);
    let hi_lut = Simd::<u8, 16>::from_array(LUT_HI_A64);
    let bit_mask = Simd::<u8, 16>::from_array(NEON_BIT_MASK);
    let neg4 = Simd::<i8, 16>::splat(-4i8);
    let q_v = Simd::<u8, 16>::splat(b'"');
    let mask_lo = Simd::<u8, 16>::splat(0x0Fu8);
    let op_bits = Simd::<u8, 16>::splat(0x1Cu8);
    let rare_bits = Simd::<u8, 16>::splat(0xC3u8);
    let lut: *const u32 = &BIT_LUT_U32X4[0];

    let mut prev_esc = st.prev_esc;
    let mut prev_in_str = st.prev_in_str;
    let mut prev_pseudo_pred = st.prev_pseudo_pred;
    let mut ctrl_err = st.ctrl_err;
    let mut saw_bs = st.saw_bs;
    let mut out = dst + st.used;
    let mut non_ascii = Simd::<u8, 16>::splat(0u8);

    let mut i = start;
    let mut cur = p + start;
    // Fast 2x64-byte (128B/iter) unrolled loop for full blocks (`chunk_end <= n`).
    // Fuses the rare-char (`ws | bs | ctrl`) check once per 128B, uses GPR prefix-XOR to avoid
    // GPR<->NEON round-trips on `pmull`, and extracts structural positions via branchless NEON LUT.
    while i.wrapping_add(128) <= chunk_end {
        // --- Block 0 (bytes i..i+64) ---
        let v0 = load_unaligned::<u8, 16>(cur);
        let v1 = load_unaligned::<u8, 16>(cur + 16);
        let v2 = load_unaligned::<u8, 16>(cur + 32);
        let v3 = load_unaligned::<u8, 16>(cur + 48);

        non_ascii = non_ascii | (v0 | v1 | (v2 | v3));

        let quotes0 = neon_movemask_bulk(
            a64::eq_u8(v0, q_v) & bit_mask,
            a64::eq_u8(v1, q_v) & bit_mask,
            a64::eq_u8(v2, q_v) & bit_mask,
            a64::eq_u8(v3, q_v) & bit_mask,
        );

        let c0 = simd::swizzle_or_zero(lo_lut, v0 & mask_lo) & simd::swizzle_or_zero(hi_lut, a64::shl_u8(v0, neg4));
        let c1 = simd::swizzle_or_zero(lo_lut, v1 & mask_lo) & simd::swizzle_or_zero(hi_lut, a64::shl_u8(v1, neg4));
        let c2 = simd::swizzle_or_zero(lo_lut, v2 & mask_lo) & simd::swizzle_or_zero(hi_lut, a64::shl_u8(v2, neg4));
        let c3 = simd::swizzle_or_zero(lo_lut, v3 & mask_lo) & simd::swizzle_or_zero(hi_lut, a64::shl_u8(v3, neg4));

        let op0 = neon_movemask_bulk(
            a64::tst_u8(c0, op_bits) & bit_mask,
            a64::tst_u8(c1, op_bits) & bit_mask,
            a64::tst_u8(c2, op_bits) & bit_mask,
            a64::tst_u8(c3, op_bits) & bit_mask,
        );
        let c_or0 = c0 | c1 | (c2 | c3);
        let s0 = if likely(a64::max_u8(c_or0 & rare_bits) == 0u8 && prev_esc == 0u64) {
            let in_str_raw0 = prefix_xor_portable(quotes0);
            step_block_fast_clean(op0, in_str_raw0, quotes0, &mut prev_in_str, &mut prev_pseudo_pred)
        } else {
            let ws_b = Simd::<u8, 16>::splat(0x03u8);
            let bs_b = Simd::<u8, 16>::splat(0x40u8);
            let ct_b = Simd::<u8, 16>::splat(0x80u8);
            let bs0 = if a64::max_u8(c_or0 & bs_b) != 0u8 {
                neon_movemask_bulk(
                    a64::tst_u8(c0, bs_b) & bit_mask,
                    a64::tst_u8(c1, bs_b) & bit_mask,
                    a64::tst_u8(c2, bs_b) & bit_mask,
                    a64::tst_u8(c3, bs_b) & bit_mask,
                )
            } else {
                0u64
            };
            let ws0 = if a64::max_u8(c_or0 & ws_b) != 0u8 {
                neon_movemask_bulk(
                    a64::tst_u8(c0, ws_b) & bit_mask,
                    a64::tst_u8(c1, ws_b) & bit_mask,
                    a64::tst_u8(c2, ws_b) & bit_mask,
                    a64::tst_u8(c3, ws_b) & bit_mask,
                )
            } else {
                0u64
            };
            let ctrl0 = if a64::max_u8(c_or0 & ct_b) != 0u8 {
                neon_movemask_bulk(
                    a64::tst_u8(c0, ct_b) & bit_mask,
                    a64::tst_u8(c1, ct_b) & bit_mask,
                    a64::tst_u8(c2, ct_b) & bit_mask,
                    a64::tst_u8(c3, ct_b) & bit_mask,
                )
            } else {
                0u64
            };
            let uq0 = if bs0 == 0u64 && prev_esc == 0u64 {
                quotes0
            } else {
                let escaped0 = compute_escaped(bs0, &mut prev_esc);
                quotes0 & ~escaped0
            };
            let in_str_raw0 = prefix_xor_portable(uq0);
            step_block_masks_full(
                bs0,
                op0,
                ws0,
                ctrl0,
                in_str_raw0,
                uq0,
                &mut prev_in_str,
                &mut prev_pseudo_pred,
                &mut ctrl_err,
                &mut saw_bs,
            )
        };
        if likely(s0 != 0u64) {
            out = extract_bits_64_lut_ptr(out, i as u32, s0, lut);
        }

        // --- Block 1 (bytes i+64..i+128) ---
        let v4 = load_unaligned::<u8, 16>(cur + 64);
        let v5 = load_unaligned::<u8, 16>(cur + 80);
        let v6 = load_unaligned::<u8, 16>(cur + 96);
        let v7 = load_unaligned::<u8, 16>(cur + 112);

        non_ascii = non_ascii | (v4 | v5 | (v6 | v7));

        let quotes1 = neon_movemask_bulk(
            a64::eq_u8(v4, q_v) & bit_mask,
            a64::eq_u8(v5, q_v) & bit_mask,
            a64::eq_u8(v6, q_v) & bit_mask,
            a64::eq_u8(v7, q_v) & bit_mask,
        );

        let c4 = simd::swizzle_or_zero(lo_lut, v4 & mask_lo) & simd::swizzle_or_zero(hi_lut, a64::shl_u8(v4, neg4));
        let c5 = simd::swizzle_or_zero(lo_lut, v5 & mask_lo) & simd::swizzle_or_zero(hi_lut, a64::shl_u8(v5, neg4));
        let c6 = simd::swizzle_or_zero(lo_lut, v6 & mask_lo) & simd::swizzle_or_zero(hi_lut, a64::shl_u8(v6, neg4));
        let c7 = simd::swizzle_or_zero(lo_lut, v7 & mask_lo) & simd::swizzle_or_zero(hi_lut, a64::shl_u8(v7, neg4));

        let op1 = neon_movemask_bulk(
            a64::tst_u8(c4, op_bits) & bit_mask,
            a64::tst_u8(c5, op_bits) & bit_mask,
            a64::tst_u8(c6, op_bits) & bit_mask,
            a64::tst_u8(c7, op_bits) & bit_mask,
        );
        let c_or1 = c4 | c5 | (c6 | c7);
        let s1 = if likely(a64::max_u8(c_or1 & rare_bits) == 0u8 && prev_esc == 0u64) {
            let in_str_raw1 = prefix_xor_portable(quotes1);
            step_block_fast_clean(op1, in_str_raw1, quotes1, &mut prev_in_str, &mut prev_pseudo_pred)
        } else {
            let ws_b = Simd::<u8, 16>::splat(0x03u8);
            let bs_b = Simd::<u8, 16>::splat(0x40u8);
            let ct_b = Simd::<u8, 16>::splat(0x80u8);
            let bs1 = if a64::max_u8(c_or1 & bs_b) != 0u8 {
                neon_movemask_bulk(
                    a64::tst_u8(c4, bs_b) & bit_mask,
                    a64::tst_u8(c5, bs_b) & bit_mask,
                    a64::tst_u8(c6, bs_b) & bit_mask,
                    a64::tst_u8(c7, bs_b) & bit_mask,
                )
            } else {
                0u64
            };
            let ws1 = if a64::max_u8(c_or1 & ws_b) != 0u8 {
                neon_movemask_bulk(
                    a64::tst_u8(c4, ws_b) & bit_mask,
                    a64::tst_u8(c5, ws_b) & bit_mask,
                    a64::tst_u8(c6, ws_b) & bit_mask,
                    a64::tst_u8(c7, ws_b) & bit_mask,
                )
            } else {
                0u64
            };
            let ctrl1 = if a64::max_u8(c_or1 & ct_b) != 0u8 {
                neon_movemask_bulk(
                    a64::tst_u8(c4, ct_b) & bit_mask,
                    a64::tst_u8(c5, ct_b) & bit_mask,
                    a64::tst_u8(c6, ct_b) & bit_mask,
                    a64::tst_u8(c7, ct_b) & bit_mask,
                )
            } else {
                0u64
            };
            let uq1 = if bs1 == 0u64 && prev_esc == 0u64 {
                quotes1
            } else {
                let escaped1 = compute_escaped(bs1, &mut prev_esc);
                quotes1 & ~escaped1
            };
            let in_str_raw1 = prefix_xor_portable(uq1);
            step_block_masks_full(
                bs1,
                op1,
                ws1,
                ctrl1,
                in_str_raw1,
                uq1,
                &mut prev_in_str,
                &mut prev_pseudo_pred,
                &mut ctrl_err,
                &mut saw_bs,
            )
        };
        if likely(s1 != 0u64) {
            out = extract_bits_64_lut_ptr(out, i.wrapping_add(64) as u32, s1, lut);
        }
        cur = cur + 128;
        i = i.wrapping_add(128);
    }

    let ws_bits = Simd::<u8, 16>::splat(0x03u8);
    let bs_bits = Simd::<u8, 16>::splat(0x40u8);
    let ctrl_bits = Simd::<u8, 16>::splat(0x80u8);

    // Tail 64-byte loop (0..2 iterations)
    while i < chunk_end {
        let v0 = load_unaligned::<u8, 16>(p + i);
        let v1 = load_unaligned::<u8, 16>(p + i + 16);
        let v2 = load_unaligned::<u8, 16>(p + i + 32);
        let v3 = load_unaligned::<u8, 16>(p + i + 48);

        non_ascii = non_ascii | (v0 | v1 | (v2 | v3));

        let quotes = neon_movemask_bulk(
            a64::eq_u8(v0, q_v) & bit_mask,
            a64::eq_u8(v1, q_v) & bit_mask,
            a64::eq_u8(v2, q_v) & bit_mask,
            a64::eq_u8(v3, q_v) & bit_mask,
        );

        let c0 = simd::swizzle_or_zero(lo_lut, v0 & mask_lo) & simd::swizzle_or_zero(hi_lut, a64::shl_u8(v0, neg4));
        let c1 = simd::swizzle_or_zero(lo_lut, v1 & mask_lo) & simd::swizzle_or_zero(hi_lut, a64::shl_u8(v1, neg4));
        let c2 = simd::swizzle_or_zero(lo_lut, v2 & mask_lo) & simd::swizzle_or_zero(hi_lut, a64::shl_u8(v2, neg4));
        let c3 = simd::swizzle_or_zero(lo_lut, v3 & mask_lo) & simd::swizzle_or_zero(hi_lut, a64::shl_u8(v3, neg4));

        let op = neon_movemask_bulk(
            a64::tst_u8(c0, op_bits) & bit_mask,
            a64::tst_u8(c1, op_bits) & bit_mask,
            a64::tst_u8(c2, op_bits) & bit_mask,
            a64::tst_u8(c3, op_bits) & bit_mask,
        );
        let bs = neon_movemask_bulk(
            a64::tst_u8(c0, bs_bits) & bit_mask,
            a64::tst_u8(c1, bs_bits) & bit_mask,
            a64::tst_u8(c2, bs_bits) & bit_mask,
            a64::tst_u8(c3, bs_bits) & bit_mask,
        );
        let ws = neon_movemask_bulk(
            a64::tst_u8(c0, ws_bits) & bit_mask,
            a64::tst_u8(c1, ws_bits) & bit_mask,
            a64::tst_u8(c2, ws_bits) & bit_mask,
            a64::tst_u8(c3, ws_bits) & bit_mask,
        );
        let ctrl = neon_movemask_bulk(
            a64::tst_u8(c0, ctrl_bits) & bit_mask,
            a64::tst_u8(c1, ctrl_bits) & bit_mask,
            a64::tst_u8(c2, ctrl_bits) & bit_mask,
            a64::tst_u8(c3, ctrl_bits) & bit_mask,
        );

        let m = BlockMasks { bs: bs, quotes: quotes, op: op, ws: ws, ctrl: ctrl };
        let rem = n.wrapping_sub(i);
        let valid_mask: u64 = if likely(rem >= 64) {
            0xFFFF_FFFF_FFFF_FFFFu64
        } else {
            (1u64 << rem as u64) - 1u64
        };

        let unescaped_quotes = if likely(bs == 0u64 && prev_esc == 0u64) {
            quotes & valid_mask
        } else {
            let escaped = compute_escaped(bs & valid_mask, &mut prev_esc);
            quotes & valid_mask & ~escaped
        };
        let in_str_raw = prefix_xor_pmull(unescaped_quotes);

        let structurals = step_block_masks(
            m,
            valid_mask,
            in_str_raw,
            unescaped_quotes,
            &mut prev_in_str,
            &mut prev_pseudo_pred,
            &mut ctrl_err,
            &mut saw_bs,
        );
        if likely(structurals != 0u64) {
            out = extract_bits_64_ptr(out, i as u32, structurals);
        }
        i = i.wrapping_add(64);
    }

    st.prev_esc = prev_esc;
    st.prev_in_str = prev_in_str;
    st.prev_pseudo_pred = prev_pseudo_pred;
    st.ctrl_err = ctrl_err;
    st.used = (out as usize).wrapping_sub(dst as usize) >> 2;
    st.saw_bs = saw_bs;
    if a64::max_u8(non_ascii) >= 0x80u8 {
        st.has_non_ascii = true;
    }
}

@arch(aarch64)
@target_feature([cpu::Feature::Pmull])
fn stage1_aarch64_pmull(p: *const u8, n: usize, check_utf8: bool, idx: &mut Stage1Index) Stage1Error {
    idx.clear();
    idx.input_len = n;
    if n == 0 {
        return Empty;
    }
    let init_cap = n / 2 + 4160;
    if idx.offsets.len() < init_cap {
        idx.offsets.resize_default(init_cap);
    }

    let mut st = Stage1A64State {
        prev_esc: 0u64,
        prev_in_str: 0u64,
        prev_pseudo_pred: 1u64,
        ctrl_err: 0u64,
        used: 0,
        saw_bs: false,
        has_non_ascii: false,
    };

    let mut i: usize = 0;
    while i < n {
        let mut chunk_end = i.wrapping_add(65536);
        if chunk_end > n {
            chunk_end = n;
        }
        let need_room = st.used.wrapping_add(chunk_end.wrapping_sub(i)).wrapping_add(64);
        if unlikely(need_room > idx.offsets.len()) {
            let mut new_len = idx.offsets.len().wrapping_mul(2);
            if new_len < need_room.wrapping_add(1024) {
                new_len = need_room.wrapping_add(1024);
            }
            idx.offsets.resize_default(new_len);
        }
        let dst = idx.offsets.as_mut_ptr();
        unsafe stage1_aarch64_pmull_leaf(p, i, chunk_end, n, dst, &mut st);
        i = chunk_end;
    }

    idx.count = st.used;
    idx.has_escapes = st.saw_bs;

    if st.prev_in_str != 0u64 {
        return UnclosedString;
    }
    if st.ctrl_err != 0u64 {
        return UnescapedControlChar;
    }
    if check_utf8 && unlikely(st.has_non_ascii) {
        if !utf8::validate_utf8(unsafe Slice::<u8> { ptr: p, len: n }) {
            return InvalidUtf8;
        }
    }
    if st.used == 0 {
        return Empty;
    }
    return Ok;
}

@arch(x86_64)
@target_feature(cpu::X86_64_V3_PLUS)
fn stage1_x86_avx2(p: *const u8, n: usize, check_utf8: bool, idx: &mut Stage1Index) Stage1Error {
    idx.clear();
    idx.input_len = n;
    if n == 0 {
        return Empty;
    }
    let init_cap = n / 4 + 64;
    if idx.offsets.len() < init_cap {
        idx.offsets.resize_default(init_cap);
    }

    let mut prev_esc: u64 = 0u64;
    let mut prev_in_str: u64 = 0u64;
    let mut prev_pseudo_pred: u64 = 1u64;
    let mut ctrl_err: u64 = 0u64;
    let mut saw_bs = false;
    let mut non_ascii_acc = Simd::<u8, 16>::splat(0u8);
    let mut used: usize = 0;
    let lut: *const u32 = &BIT_LUT_U32X4[0];
    let high_v = Simd::<u8, 16>::splat(0x80u8);

    let mut i: usize = 0;
    while i < n {
        let v0 = unsafe load_unaligned::<u8, 16>(p + i);
        let v1 = unsafe load_unaligned::<u8, 16>(p + i + 16);
        let v2 = unsafe load_unaligned::<u8, 16>(p + i + 32);
        let v3 = unsafe load_unaligned::<u8, 16>(p + i + 48);

        if check_utf8 {
            non_ascii_acc = non_ascii_acc | (v0 | v1 | (v2 | v3));
        }

        let m = classify_block64_16(v0, v1, v2, v3);
        let rem = n - i;
        let valid_mask: u64 = if rem >= 64 {
            0xFFFF_FFFF_FFFF_FFFFu64
        } else {
            (1u64 << rem as u64) - 1u64
        };

        let structurals = if likely(rem >= 64 && m.bs == 0u64 && prev_esc == 0u64 && m.ws == 0u64 && m.ctrl == 0u64) {
            let in_str_raw = prefix_xor_pclmul(m.quotes);
            step_block_fast_clean(m.op, in_str_raw, m.quotes, &mut prev_in_str, &mut prev_pseudo_pred)
        } else {
            let escaped = compute_escaped(m.bs & valid_mask, &mut prev_esc);
            let unescaped_quotes = m.quotes & valid_mask & ~escaped;
            let in_str_raw = prefix_xor_pclmul(unescaped_quotes);
            step_block_masks(
                m,
                valid_mask,
                in_str_raw,
                unescaped_quotes,
                &mut prev_in_str,
                &mut prev_pseudo_pred,
                &mut ctrl_err,
                &mut saw_bs,
            )
        };
        if likely(structurals != 0u64) {
            let dst = ensure_offset_room(idx, used);
            let out_end = unsafe extract_bits_64_lut_ptr_swar(dst + used, i as u32, structurals, lut);
            used = (out_end as usize).wrapping_sub(dst as usize) >> 2;
        }
        i = i.wrapping_add(64);
    }

    idx.count = used;
    idx.has_escapes = saw_bs;

    if prev_in_str != 0u64 {
        return UnclosedString;
    }
    if ctrl_err != 0u64 {
        return UnescapedControlChar;
    }
    if check_utf8 && (non_ascii_acc & high_v).not_equal(Simd::<u8, 16>::splat(0u8)).to_bits() != 0u64 {
        if !utf8::validate_utf8(unsafe Slice::<u8> { ptr: p, len: n }) {
            return InvalidUtf8;
        }
    }
    if used == 0 {
        return Empty;
    }
    return Ok;
}

@arch(x86_64)
@target_feature(cpu::X86_64_V4_PLUS)
fn stage1_x86_avx512(p: *const u8, n: usize, check_utf8: bool, idx: &mut Stage1Index) Stage1Error {
    idx.clear();
    idx.input_len = n;
    if n == 0 {
        return Empty;
    }
    let init_cap = n / 4 + 64;
    if idx.offsets.len() < init_cap {
        idx.offsets.resize_default(init_cap);
    }

    let q_v = Simd::<u8, 64>::splat(b'"');
    let bs_v = Simd::<u8, 64>::splat(b'\\');
    let ctrl_v = Simd::<u8, 64>::splat(0x20u8);
    let lo_lut = Simd::<u8, 16>::from_array(LUT_LO);
    let hi_lut = Simd::<u8, 16>::from_array(LUT_HI);
    let mask_lo = Simd::<u8, 16>::splat(0x0Fu8);
    let ws_bits = Simd::<u8, 16>::splat(0x03u8);
    let op_bits = Simd::<u8, 16>::splat(0x1Cu8);
    let zero = Simd::<u8, 16>::splat(0u8);

    let mut prev_esc: u64 = 0u64;
    let mut prev_in_str: u64 = 0u64;
    let mut prev_pseudo_pred: u64 = 1u64;
    let mut ctrl_err: u64 = 0u64;
    let mut saw_bs = false;
    let mut utf8_chk = utf8::Utf8Checker::new();
    let mut used: usize = 0;

    let mut i: usize = 0;
    while i < n {
        let v = unsafe load_unaligned::<u8, 64>(p + i);
        let v0 = unsafe load_unaligned::<u8, 16>(p + i);
        let v1 = unsafe load_unaligned::<u8, 16>(p + i + 16);
        let v2 = unsafe load_unaligned::<u8, 16>(p + i + 32);
        let v3 = unsafe load_unaligned::<u8, 16>(p + i + 48);

        if check_utf8 {
            utf8_chk.check_chunk64(v0, v1, v2, v3);
        }

        let bs = v.equal(bs_v).to_bits();
        let quotes = v.equal(q_v).to_bits();
        let ctrl = v.less_than(ctrl_v).to_bits();
        let c0 = simd::swizzle_or_zero(lo_lut, v0 & mask_lo) & simd::swizzle_or_zero(hi_lut, v0 >> 4u8);
        let c1 = simd::swizzle_or_zero(lo_lut, v1 & mask_lo) & simd::swizzle_or_zero(hi_lut, v1 >> 4u8);
        let c2 = simd::swizzle_or_zero(lo_lut, v2 & mask_lo) & simd::swizzle_or_zero(hi_lut, v2 >> 4u8);
        let c3 = simd::swizzle_or_zero(lo_lut, v3 & mask_lo) & simd::swizzle_or_zero(hi_lut, v3 >> 4u8);
        let ws = (c0 & ws_bits).not_equal(zero).to_bits() | (c1 & ws_bits).not_equal(zero).to_bits() << 16u64 | (c2 & ws_bits).not_equal(
            zero,
        ).to_bits() << 32u64 | (c3 & ws_bits).not_equal(zero).to_bits() << 48u64;
        let op = (c0 & op_bits).not_equal(zero).to_bits() | (c1 & op_bits).not_equal(zero).to_bits() << 16u64 | (c2 & op_bits).not_equal(
            zero,
        ).to_bits() << 32u64 | (c3 & op_bits).not_equal(zero).to_bits() << 48u64;

        let m = BlockMasks { bs: bs, quotes: quotes, op: op, ws: ws, ctrl: ctrl };
        let rem = n - i;
        let valid_mask: u64 = if rem >= 64 {
            0xFFFF_FFFF_FFFF_FFFFu64
        } else {
            (1u64 << rem as u64) - 1u64
        };

        let escaped = compute_escaped(m.bs & valid_mask, &mut prev_esc);
        let unescaped_quotes = m.quotes & valid_mask & ~escaped;
        let in_str_raw = prefix_xor_pclmul(unescaped_quotes);

        let structurals = step_block_masks(
            m,
            valid_mask,
            in_str_raw,
            unescaped_quotes,
            &mut prev_in_str,
            &mut prev_pseudo_pred,
            &mut ctrl_err,
            &mut saw_bs,
        );
        if structurals != 0u64 {
            let dst = ensure_offset_room(idx, used);
            let out_end = unsafe extract_bits_64_lut_ptr_swar(dst + used, i as u32, structurals, &BIT_LUT_U32X4[0]);
            used = (out_end as usize).wrapping_sub(dst as usize) >> 2;
        }
        i = i.wrapping_add(64);
    }

    idx.count = used;
    idx.has_escapes = saw_bs;

    if prev_in_str != 0u64 {
        return UnclosedString;
    }
    if ctrl_err != 0u64 {
        return UnescapedControlChar;
    }
    if check_utf8 && !utf8_chk.finish() {
        return InvalidUtf8;
    }
    if used == 0 {
        return Empty;
    }
    return Ok;
}

@arch(wasm32)
fn stage1_wasm_simd128(p: *const u8, n: usize, check_utf8: bool, idx: &mut Stage1Index) Stage1Error {
    idx.clear();
    idx.input_len = n;
    if n == 0 {
        return Empty;
    }
    let init_cap = n / 4 + 64;
    if idx.offsets.len() < init_cap {
        idx.offsets.resize_default(init_cap);
    }

    let mut prev_esc: u64 = 0u64;
    let mut prev_in_str: u64 = 0u64;
    let mut prev_pseudo_pred: u64 = 1u64;
    let mut ctrl_err: u64 = 0u64;
    let mut saw_bs = false;
    let mut non_ascii_acc = Simd::<u8, 16>::splat(0u8);
    let mut used: usize = 0;
    let lut: *const u32 = &BIT_LUT_U32X4[0];
    let high_v = Simd::<u8, 16>::splat(0x80u8);

    let mut i: usize = 0;
    while i < n {
        let v0 = unsafe load_unaligned::<u8, 16>(p + i);
        let v1 = unsafe load_unaligned::<u8, 16>(p + i + 16);
        let v2 = unsafe load_unaligned::<u8, 16>(p + i + 32);
        let v3 = unsafe load_unaligned::<u8, 16>(p + i + 48);

        if check_utf8 {
            non_ascii_acc = non_ascii_acc | (v0 | v1 | (v2 | v3));
        }

        let m = classify_block64_16(v0, v1, v2, v3);
        let rem = n - i;
        let valid_mask: u64 = if rem >= 64 {
            0xFFFF_FFFF_FFFF_FFFFu64
        } else {
            (1u64 << rem as u64) - 1u64
        };

        let structurals = if likely(rem >= 64 && m.bs == 0u64 && prev_esc == 0u64 && m.ws == 0u64 && m.ctrl == 0u64) {
            let in_str_raw = prefix_xor_portable(m.quotes);
            step_block_fast_clean(m.op, in_str_raw, m.quotes, &mut prev_in_str, &mut prev_pseudo_pred)
        } else {
            let escaped = compute_escaped(m.bs & valid_mask, &mut prev_esc);
            let unescaped_quotes = m.quotes & valid_mask & ~escaped;
            let in_str_raw = prefix_xor_portable(unescaped_quotes);
            step_block_masks(
                m,
                valid_mask,
                in_str_raw,
                unescaped_quotes,
                &mut prev_in_str,
                &mut prev_pseudo_pred,
                &mut ctrl_err,
                &mut saw_bs,
            )
        };
        if likely(structurals != 0u64) {
            let dst = ensure_offset_room(idx, used);
            let out_end = unsafe extract_bits_64_lut_ptr_swar(dst + used, i as u32, structurals, lut);
            used = (out_end as usize).wrapping_sub(dst as usize) >> 2;
        }
        i = i.wrapping_add(64);
    }

    idx.count = used;
    idx.has_escapes = saw_bs;

    if prev_in_str != 0u64 {
        return UnclosedString;
    }
    if ctrl_err != 0u64 {
        return UnescapedControlChar;
    }
    if check_utf8 && (non_ascii_acc & high_v).not_equal(Simd::<u8, 16>::splat(0u8)).to_bits() != 0u64 {
        if !utf8::validate_utf8(unsafe Slice::<u8> { ptr: p, len: n }) {
            return InvalidUtf8;
        }
    }
    if used == 0 {
        return Empty;
    }
    return Ok;
}

static mut STAGE1_DISPATCH: detect::Dispatch = detect::Dispatch::new();

@arch(aarch64)
fn resolve_stage1() Stage1Kernel {
    return unsafe detect::dispatch(
        &mut STAGE1_DISPATCH,
        [(cpu::Feature::Pmull, stage1_aarch64_pmull as Stage1Kernel)],
        stage1_portable as Stage1Kernel,
    );
}

@arch(x86_64)
fn resolve_stage1() Stage1Kernel {
    if detect::has_level(cpu::Level::V4Plus) {
        return unsafe stage1_x86_avx512;
    }
    if detect::has_level(cpu::Level::V3Plus) {
        return unsafe stage1_x86_avx2;
    }
    return stage1_portable;
}

@arch(wasm32)
fn resolve_stage1() Stage1Kernel {
    return stage1_wasm_simd128;
}

/// Run Stage 1 SIMD structural indexing (with optional fused UTF-8 validation) on a padded slice.
pub fn index_padded(input: pad::PaddedSlice, check_utf8: bool, idx: &mut Stage1Index) Stage1Error {
    let k = resolve_stage1();
    return k(input.ptr, input.len, check_utf8, idx);
}

/// Run Stage 1 SIMD structural indexing on an owned [`pad::PaddedBuf`].
pub fn index_buf(buf: &pad::PaddedBuf, check_utf8: bool, idx: &mut Stage1Index) Stage1Error {
    return index_padded(pad::PaddedSlice::from_buf(buf), check_utf8, idx);
}

// ============================================================================
// SIMD String Scanning, Escaping, and Unescaping Helpers
// ============================================================================

spec fn has_zero_byte_u64_spec(x: u64) bool {
    return (x & 0xFFu64) == 0u64 || (x >> 8u64 & 0xFFu64) == 0u64 || (x >> 16u64 & 0xFFu64) == 0u64 || (x >> 24u64 & 0xFFu64) == 0u64 || (x >> 32u64 & 0xFFu64) == 0u64 || (x >> 40u64 & 0xFFu64) == 0u64 || (x >> 48u64 & 0xFFu64) == 0u64 || (x >> 56u64 & 0xFFu64) == 0u64;
}

@always_inline
@refines(has_zero_byte_u64_spec)
const fn has_zero_byte_u64(x: u64) bool {
    return (x.wrapping_sub(0x0101_0101_0101_0101u64) & ~x & 0x8080_8080_8080_8080u64) != 0u64;
}

/// Branchless SWAR check for `'\\'` in `p[0..len]` on a 64-byte-padded buffer.
/// Takes ~5 integer ops for strings <= 8 bytes and ~8 ops for <= 16 bytes (zero SIMD overhead).
@always_inline
pub unsafe const fn has_backslash_padded(p: *const u8, len: usize) bool {
    if len == 0 {
        return false;
    }
    if likely(len <= 8) {
        let w = ptr::read_unaligned::<u64>(p);
        let x = w ^ 0x5C5C_5C5C_5C5C_5C5Cu64;
        let mask = 0xFFFF_FFFF_FFFF_FFFFu64 >> (8usize.wrapping_sub(len) as u64 << 3u64);
        return has_zero_byte_u64(x | ~mask);
    }
    if likely(len <= 16) {
        let x0 = ptr::read_unaligned::<u64>(p) ^ 0x5C5C_5C5C_5C5C_5C5Cu64;
        let x1 = ptr::read_unaligned::<u64>(p + len.wrapping_sub(8)) ^ 0x5C5C_5C5C_5C5C_5C5Cu64;
        return has_zero_byte_u64(x0) || has_zero_byte_u64(x1);
    }
    let bs_v = Simd::<u8, 16>::splat(b'\\');
    let mut i: usize = 0;
    while i < len
        invariant i <= len
        decreases len - i
    {
        let v = load_unaligned::<u8, 16>(p + i);
        let m = v.equal(bs_v).to_bits();
        if m != 0u64 {
            let off = m.trailing_zeros();
            if off < len - i {
                return true;
            }
            return false;
        }
        if len - i <= 16 {
            return false;
        }
        i += 16;
    }
    return false;
}

spec fn has_ctrl_byte_u64_spec(w: u64) bool {
    return (w & 0xFFu64) < 0x20u64 || (w >> 8u64 & 0xFFu64) < 0x20u64 || (w >> 16u64 & 0xFFu64) < 0x20u64 || (w >> 24u64 & 0xFFu64) < 0x20u64 || (w >> 32u64 & 0xFFu64) < 0x20u64 || (w >> 40u64 & 0xFFu64) < 0x20u64 || (w >> 48u64 & 0xFFu64) < 0x20u64 || (w >> 56u64 & 0xFFu64) < 0x20u64;
}

spec fn has_string_special_u64_spec(w: u64) bool {
    return has_ctrl_byte_u64_spec(w) || has_zero_byte_u64_spec(w ^ 0x2222_2222_2222_2222u64) || has_zero_byte_u64_spec(
        w ^ 0x5C5C_5C5C_5C5C_5C5Cu64,
    );
}

@always_inline
const fn ctrl_mask_u64(w: u64) u64
    ensures |r| r != 0u64 == has_ctrl_byte_u64_spec(w)
    ensures |r| (r & ~0x8080_8080_8080_8080u64) == 0u64
{
    return w.wrapping_sub(0x2020_2020_2020_2020u64) & ~w & 0x8080_8080_8080_8080u64;
}

@always_inline
const fn zero_mask_u64_q(x: u64) u64
    ensures |r| r != 0u64 == has_zero_byte_u64_spec(x)
    ensures |r| (r & ~0x8080_8080_8080_8080u64) == 0u64
{
    return x.wrapping_sub(0x0101_0101_0101_0101u64) & (~x & 0x8080_8080_8080_8080u64);
}

@always_inline
const fn zero_mask_u64_b(x: u64) u64
    ensures |r| r != 0u64 == has_zero_byte_u64_spec(x)
    ensures |r| (r & ~0x8080_8080_8080_8080u64) == 0u64
{
    return x.wrapping_sub(0x0101_0101_0101_0101u64) & 0x8080_8080_8080_8080u64 & ~x;
}

@always_inline
pub const fn find_string_special_u64(w: u64) u64
    ensures |m| m != 0u64 == has_string_special_u64_spec(w)
    ensures |m| (m & ~0x8080_8080_8080_8080u64) == 0u64
{
    // Detect bytes < 0x20, == '"', or == '\\' in pure GPRs.
    // Keep the three checks structurally distinct so SLP does not pack 2x u64 into NEON with dup/fmov.
    let mc = ctrl_mask_u64(w);
    let mq = zero_mask_u64_q(w ^ 0x2222_2222_2222_2222u64);
    let mb = zero_mask_u64_b(w ^ 0x5C5C_5C5C_5C5C_5C5Cu64);
    return mc | mq | mb;
}

// 32-byte (2x16B) SIMD string scanner using 4-bit narrowing shift (`shrn v.8b, v.8h, #4` on AArch64)
// for strings longer than 8 bytes. Checks the first 16B block before loading the second so medium strings
// (9..24 B) exit after a single `shrn`, while long strings (>= 32 B) amortize loop overhead over 32 B/iter.
// Stays 100% in SIMD registers (zero Mask<16> roundtrips) and remains `const fn` / portable across targets.
@noinline
const fn find_string_special_long_padded(p: *const u8, from: usize, to: usize) usize
    requires from <= to
    ensures |r| from <= r && r <= to
{
    let q_v = Simd::<u8, 16>::splat(b'"');
    let bs_v = Simd::<u8, 16>::splat(b'\\');
    let ctrl_v = Simd::<u8, 16>::splat(0x20u8);
    let ones = Simd::<u8, 16>::splat(1u8);
    let zeros = Simd::<u8, 16>::splat(0u8);
    let sh4 = Simd::<u16, 8>::splat(4u16);
    let mut i = from;
    while i < to
        invariant from <= i && i <= to
        decreases to - i
    {
        let v0 = unsafe load_unaligned::<u8, 16>(p + i);
        let h0 = ones.saturating_sub(v0 ^ q_v) | ones.saturating_sub(v0 ^ bs_v) | ctrl_v.saturating_sub(v0);
        let raw0 = zeros.wrapping_sub(h0.min(ones));
        let nib0 = (raw0.bitcast::<u16, 8>() >> sh4).narrow_wrapping::<u8>();
        let m0 = ptr::bit_cast::<u64, Simd<u8, 8>>(nib0);
        if m0 != 0u64 {
            let off = m0.trailing_zeros() >> 2;
            return if off < to - i {
                i + off
            } else {
                to
            };
        }
        if to - i <= 16 {
            return to;
        }
        let i1 = i + 16;
        let v1 = unsafe load_unaligned::<u8, 16>(p + i1);
        let h1 = ones.saturating_sub(v1 ^ q_v) | ones.saturating_sub(v1 ^ bs_v) | ctrl_v.saturating_sub(v1);
        let raw1 = zeros.wrapping_sub(h1.min(ones));
        let nib1 = (raw1.bitcast::<u16, 8>() >> sh4).narrow_wrapping::<u8>();
        let m1 = ptr::bit_cast::<u64, Simd<u8, 8>>(nib1);
        if m1 != 0u64 {
            let off = m1.trailing_zeros() >> 2;
            return if off < to - i1 {
                i1 + off
            } else {
                to
            };
        }
        if to - i <= 32 {
            return to;
        }
        i += 32;
    }
    return to;
}

@always_inline
const fn simd_has_high_bit(v: Simd<u8, 16>) bool
    panics if false
{
    let w16 = v.bitcast::<u16, 8>();
    let folded = (w16 | w16 >> Simd::<u16, 8>::splat(8u16)).narrow_wrapping::<u8>();
    return (ptr::bit_cast::<u64, Simd<u8, 8>>(folded) & 0x8080_8080_8080_8080u64) != 0u64;
}

@noinline
const fn find_string_special_long_padded_ascii(p: *const u8, from: usize, to: usize) (usize, bool)
    requires from <= to
    ensures |r| from <= r.0 && r.0 <= to
{
    let q_v = Simd::<u8, 16>::splat(b'"');
    let bs_v = Simd::<u8, 16>::splat(b'\\');
    let ctrl_v = Simd::<u8, 16>::splat(0x20u8);
    let ones = Simd::<u8, 16>::splat(1u8);
    let zeros = Simd::<u8, 16>::splat(0u8);
    let sh4 = Simd::<u16, 8>::splat(4u16);
    let mut hi_v = Simd::<u8, 16>::splat(0u8);
    let mut i = from;
    while i < to
        invariant from <= i && i <= to
        decreases to - i
    {
        let v0 = unsafe load_unaligned::<u8, 16>(p + i);
        let h0 = ones.saturating_sub(v0 ^ q_v) | ones.saturating_sub(v0 ^ bs_v) | ctrl_v.saturating_sub(v0);
        let raw0 = zeros.wrapping_sub(h0.min(ones));
        let nib0 = (raw0.bitcast::<u16, 8>() >> sh4).narrow_wrapping::<u8>();
        let m0 = ptr::bit_cast::<u64, Simd<u8, 8>>(nib0);
        if m0 != 0u64 {
            let off = m0.trailing_zeros() >> 2;
            let hit = if off < to - i {
                i + off
            } else {
                to
            };
            if simd_has_high_bit(hi_v) {
                return hit, true;
            }
            let tail = hit - i;
            let lo = unsafe ptr::read_unaligned::<u64>(p + i);
            let mut rem_hi: u64 = 0u64;
            if tail >= 8 {
                rem_hi = lo & 0x8080_8080_8080_8080u64;
                let t2 = tail - 8;
                if t2 > 0 {
                    let hi = unsafe ptr::read_unaligned::<u64>(p + i + 8);
                    let m2 = (1u64 << (t2 << 3) as u64).wrapping_sub(1u64);
                    rem_hi |= hi & m2 & 0x8080_8080_8080_8080u64;
                }
            } else if tail > 0 {
                let m1 = (1u64 << (tail << 3) as u64).wrapping_sub(1u64);
                rem_hi = lo & m1 & 0x8080_8080_8080_8080u64;
            }
            return hit, rem_hi != 0u64;
        }
        hi_v = hi_v | v0;
        if to - i <= 16 {
            return to, simd_has_high_bit(hi_v);
        }
        let i1 = i + 16;
        let v1 = unsafe load_unaligned::<u8, 16>(p + i1);
        let h1 = ones.saturating_sub(v1 ^ q_v) | ones.saturating_sub(v1 ^ bs_v) | ctrl_v.saturating_sub(v1);
        let raw1 = zeros.wrapping_sub(h1.min(ones));
        let nib1 = (raw1.bitcast::<u16, 8>() >> sh4).narrow_wrapping::<u8>();
        let m1 = ptr::bit_cast::<u64, Simd<u8, 8>>(nib1);
        if m1 != 0u64 {
            let off = m1.trailing_zeros() >> 2;
            let hit = if off < to - i1 {
                i1 + off
            } else {
                to
            };
            if simd_has_high_bit(hi_v) {
                return hit, true;
            }
            let tail = hit - i1;
            let lo = unsafe ptr::read_unaligned::<u64>(p + i1);
            let mut rem_hi: u64 = 0u64;
            if tail >= 8 {
                rem_hi = lo & 0x8080_8080_8080_8080u64;
                let t2 = tail - 8;
                if t2 > 0 {
                    let hi = unsafe ptr::read_unaligned::<u64>(p + i1 + 8);
                    let m2 = (1u64 << (t2 << 3) as u64).wrapping_sub(1u64);
                    rem_hi |= hi & m2 & 0x8080_8080_8080_8080u64;
                }
            } else if tail > 0 {
                let m1 = (1u64 << (tail << 3) as u64).wrapping_sub(1u64);
                rem_hi = lo & m1 & 0x8080_8080_8080_8080u64;
            }
            return hit, rem_hi != 0u64;
        }
        hi_v = hi_v | v1;
        if to - i <= 32 {
            return to, simd_has_high_bit(hi_v);
        }
        i += 32;
    }
    return to, simd_has_high_bit(hi_v);
}

/// Find the first byte in `p[from..to]` that is `'"'`, `'\\'`, or `< 0x20`, returning
/// `(hit_offset, has_non_ascii_before_hit)`. Requires >= 16 bytes of padding past `to`.
@always_inline
pub const fn find_string_special_padded_ascii(p: *const u8, from: usize, to: usize) (usize, bool)
    ensures |r| (from >= to ==> r.0 == to) && (from < to ==> from <= r.0 && r.0 <= to)
{
    if unlikely(from >= to) {
        return to, false;
    }
    return find_string_special_long_padded_ascii(p, from, to);
}

/// Find the first byte in `p[from..to]` that is `'"'`, `'\\'`, or `< 0x20`.
/// Checks the first 8 bytes with pure GPR SWAR (zero NEON overhead for short keys/strings <= 8 B),
/// then switches to 32-byte SIMD `shrn` scanning for longer strings.
/// Requires `p` to have >= 16 readable bytes of padding past `to` (satisfied by `PaddedSlice`).
@always_inline
pub const fn find_string_special_padded(p: *const u8, from: usize, to: usize) usize
    ensures |r| (from >= to ==> r == to) && (from < to ==> from <= r && r <= to)
{
    if unlikely(from >= to) {
        return to;
    }
    let w = unsafe ptr::read_unaligned::<u64>(p + from);
    let m = find_string_special_u64(w);
    if m != 0u64 {
        let off = m.trailing_zeros() >> 3;
        return if off < to - from {
            from + off
        } else {
            to
        };
    }
    if unlikely(to - from <= 8) {
        return to;
    }
    return find_string_special_long_padded(p, from + 8, to);
}

/// Find the first byte in `p[from..to]` that is `'"'`, `'\\'`, or `< 0x20` using 8-byte GPR SWAR.
@always_inline
pub const fn find_string_special(p: *const u8, from: usize, to: usize) usize
    ensures |r| (from >= to ==> r == to) && (from < to ==> from <= r && r <= to)
{
    if from >= to {
        return to;
    }
    let mut i = from;
    while to - i >= 8
        invariant from <= i && i <= to
        decreases to - i
    {
        let w = unsafe ptr::read_unaligned::<u64>(p + i);
        let m = find_string_special_u64(w);
        if m != 0u64 {
            return i + (m.trailing_zeros() >> 3);
        }
        i += 8;
    }
    while i < to
        invariant from <= i && i <= to
        decreases to - i
    {
        let b = unsafe *(p + i);
        if b == b'"' || b == b'\\' || b < 0x20u8 {
            return i;
        }
        i += 1;
    }
    return to;
}

const JSON_WS_BITMASK: u64 = 0x0000_0001_0000_2600u64;

@noinline
const fn skip_ws_slow(p: *const u8, pos0: usize, n: usize) usize
    requires pos0 <= n
    ensures |r| pos0 <= r && r <= n
{
    let mut pos = pos0;
    while pos < n
        invariant pos0 <= pos && pos <= n
        decreases n - pos
    {
        if n - pos >= 8 {
            let w = unsafe ptr::read_unaligned::<u64>(p + pos);
            let diff = w ^ 0x2020_2020_2020_2020u64;
            if diff == 0u64 {
                pos += 8;
                continue;
            }
            let sp = diff.trailing_zeros() >> 3;
            if sp > 0 {
                pos += sp;
                continue;
            }
        }
        let b = unsafe *(p + pos);
        if b > 32u8 || (JSON_WS_BITMASK >> b as u64 & 1u64) == 0u64 {
            break;
        }
        pos += 1;
    }
    return pos;
}

/// Advance `pos` past JSON ASCII whitespace (`' '`, `'\t'`, `'\n'`, `'\r'`) using a fast path.
/// Handles single space and `\n` + 0..7 spaces inline with zero function call overhead.
@always_inline
pub const fn skip_ws_fast(p: *const u8, pos0: usize, n: usize) usize
    ensures |r| (pos0 >= n ==> r == pos0) && (pos0 < n ==> pos0 <= r && r <= n)
{
    if unlikely(pos0 < n && unsafe *(p + pos0) <= b' ') {
        let b0 = unsafe *(p + pos0);
        if b0 == b' ' {
            let p1 = pos0 + 1;
            if likely(p1 < n && unsafe *(p + p1) > b' ') {
                return p1;
            }
        } else if b0 == b'\n' && n - pos0 >= 9 {
            let w = unsafe ptr::read_unaligned::<u64>(p + pos0 + 1);
            let diff = w ^ 0x2020_2020_2020_2020u64;
            if diff != 0u64 {
                let sp = diff.trailing_zeros() >> 3;
                let nb = (w >> (sp << 3) as u64 & 0xFFu64) as u8;
                if likely(nb > b' ') {
                    return pos0 + 1 + sp;
                }
            }
        }
        return skip_ws_slow(p, pos0, n);
    }
    return pos0;
}

const HEX_LOWER: [u8; 16] = [
    b'0',
    b'1',
    b'2',
    b'3',
    b'4',
    b'5',
    b'6',
    b'7',
    b'8',
    b'9',
    b'a',
    b'b',
    b'c',
    b'd',
    b'e',
    b'f',
];

/// Write `s` as a quoted, RFC 8259-escaped JSON string into `out` using 16-byte SIMD bulk copies.
pub fn write_escaped_str(s: str, out: &mut String) {
    let n = s.len();
    let p = s.ptr();
    out.reserve(n + 2);
    out.push_byte(b'"');
    let mut i: usize = 0;
    while i < n {
        let hit = find_string_special(p, i, n);
        if hit > i {
            out.push_str(unsafe str::from_raw(p + i, hit - i));
        }
        if hit >= n {
            break;
        }
        let b = unsafe *(p + hit);
        switch b {
            b'"' => out.push_str("\\\""),
            b'\\' => out.push_str("\\\\"),
            0x08u8 => out.push_str("\\b"),
            0x0Cu8 => out.push_str("\\f"),
            b'\n' => out.push_str("\\n"),
            b'\r' => out.push_str("\\r"),
            b'\t' => out.push_str("\\t"),
            _ => {
                out.push_str("\\u00");
                out.push_byte(HEX_LOWER[(b >> 4u8) as usize]);
                out.push_byte(HEX_LOWER[(b & 0x0Fu8) as usize]);
            },
        }
        i = hit + 1;
    }
    out.push_byte(b'"');
}

/// Write a compile-time/static ASCII key known to have no quotes/backslashes/controls directly.
@always_inline
pub const fn is_clean_json_key(s: str) bool {
    let n = s.len();
    for i in 0..n {
        let b = s.byte_at(i);
        if b == b'"' || b == b'\\' || b < 0x20u8 {
            return false;
        }
    }
    return true;
}

const HEX_VAL_TABLE: [i8; 256] = [
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    0i8,
    1i8,
    2i8,
    3i8,
    4i8,
    5i8,
    6i8,
    7i8,
    8i8,
    9i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    10i8,
    11i8,
    12i8,
    13i8,
    14i8,
    15i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    10i8,
    11i8,
    12i8,
    13i8,
    14i8,
    15i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
    -1i8,
];

@always_inline
const fn parse_hex4(p: *const u8) i32 {
    let d0 = HEX_VAL_TABLE[(unsafe *p) as usize] as i32;
    let d1 = HEX_VAL_TABLE[(unsafe *(p + 1)) as usize] as i32;
    let d2 = HEX_VAL_TABLE[(unsafe *(p + 2)) as usize] as i32;
    let d3 = HEX_VAL_TABLE[(unsafe *(p + 3)) as usize] as i32;
    if unlikely((d0 | d1 | d2 | d3) < 0) {
        return -1;
    }
    return d0 << 12 | d1 << 8 | d2 << 4 | d3;
}

@always_inline
fn push_codepoint_vec(out: &mut Vector<u8>, cp: u32) {
    if cp <= 0x7Fu32 {
        out.push(cp as u8);
    } else if cp <= 0x7FFu32 {
        out.push((0xC0u32 | cp >> 6u32) as u8);
        out.push((0x80u32 | cp & 0x3Fu32) as u8);
    } else if cp <= 0xFFFFu32 {
        out.push((0xE0u32 | cp >> 12u32) as u8);
        out.push((0x80u32 | cp >> 6u32 & 0x3Fu32) as u8);
        out.push((0x80u32 | cp & 0x3Fu32) as u8);
    } else {
        out.push((0xF0u32 | cp >> 18u32) as u8);
        out.push((0x80u32 | cp >> 12u32 & 0x3Fu32) as u8);
        out.push((0x80u32 | cp >> 6u32 & 0x3Fu32) as u8);
        out.push((0x80u32 | cp & 0x3Fu32) as u8);
    }
}

@always_inline
fn push_codepoint_str(out: &mut String, cp: u32) {
    if cp <= 0x7Fu32 {
        out.push_byte(cp as u8);
    } else if cp <= 0x7FFu32 {
        out.push_byte((0xC0u32 | cp >> 6u32) as u8);
        out.push_byte((0x80u32 | cp & 0x3Fu32) as u8);
    } else if cp <= 0xFFFFu32 {
        out.push_byte((0xE0u32 | cp >> 12u32) as u8);
        out.push_byte((0x80u32 | cp >> 6u32 & 0x3Fu32) as u8);
        out.push_byte((0x80u32 | cp & 0x3Fu32) as u8);
    } else {
        out.push_byte((0xF0u32 | cp >> 18u32) as u8);
        out.push_byte((0x80u32 | cp >> 12u32 & 0x3Fu32) as u8);
        out.push_byte((0x80u32 | cp >> 6u32 & 0x3Fu32) as u8);
        out.push_byte((0x80u32 | cp & 0x3Fu32) as u8);
    }
}

@always_inline
unsafe const fn push_codepoint_raw(dst: *mut u8, w: &mut usize, cp: u32) {
    let mut pos = *w;
    if cp <= 0x7Fu32 {
        *(dst + pos) = cp as u8;
        pos = pos.wrapping_add(1);
    } else if cp <= 0x7FFu32 {
        *(dst + pos) = (0xC0u32 | cp >> 6u32) as u8;
        *(dst + pos.wrapping_add(1)) = (0x80u32 | cp & 0x3Fu32) as u8;
        pos = pos.wrapping_add(2);
    } else if cp <= 0xFFFFu32 {
        *(dst + pos) = (0xE0u32 | cp >> 12u32) as u8;
        *(dst + pos.wrapping_add(1)) = (0x80u32 | cp >> 6u32 & 0x3Fu32) as u8;
        *(dst + pos.wrapping_add(2)) = (0x80u32 | cp & 0x3Fu32) as u8;
        pos = pos.wrapping_add(3);
    } else {
        *(dst + pos) = (0xF0u32 | cp >> 18u32) as u8;
        *(dst + pos.wrapping_add(1)) = (0x80u32 | cp >> 12u32 & 0x3Fu32) as u8;
        *(dst + pos.wrapping_add(2)) = (0x80u32 | cp >> 6u32 & 0x3Fu32) as u8;
        *(dst + pos.wrapping_add(3)) = (0x80u32 | cp & 0x3Fu32) as u8;
        pos = pos.wrapping_add(4);
    }
    *w = pos;
}

const ESCAPE_TABLE: [u8; 256] = [
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    b'"',
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    b'/',
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    b'\\',
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0x08u8,
    0u8,
    0u8,
    0u8,
    0x0Cu8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    b'\n',
    0u8,
    0u8,
    0u8,
    b'\r',
    0u8,
    b'\t',
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
    0u8,
];

@noinline
unsafe const fn unescape_surrogate_raw(p: *const u8, n: usize, cp1: u32, i_ref: &mut usize, dst: *mut u8, w: &mut usize) bool {
    let i = *i_ref;
    if cp1 > 0xDBFFu32 {
        return false;
    }
    if i.wrapping_add(6) > n || *(p + i) != b'\\' || *(p + i.wrapping_add(1)) != b'u' {
        return false;
    }
    let u2 = parse_hex4(p + i.wrapping_add(2));
    if u2 < 0 {
        return false;
    }
    let cp2 = u2 as u32;
    if cp2 < 0xDC00u32 || cp2 > 0xDFFFu32 {
        return false;
    }
    *i_ref = i.wrapping_add(6);
    let cp = 0x10000u32 + (cp1 - 0xD800u32 << 10u32) + (cp2 - 0xDC00u32);
    push_codepoint_raw(dst, w, cp);
    return true;
}

@always_inline
unsafe const fn unescape_unicode_raw(p: *const u8, n: usize, i_ref: &mut usize, dst: *mut u8, w: &mut usize) bool {
    let i = *i_ref;
    if unlikely(i.wrapping_add(4) > n) {
        return false;
    }
    let u1 = parse_hex4(p + i);
    if unlikely(u1 < 0) {
        return false;
    }
    *i_ref = i.wrapping_add(4);
    let cp1 = u1 as u32;
    if unlikely(cp1 >= 0xD800u32 && cp1 <= 0xDFFFu32) {
        return unescape_surrogate_raw(p, n, cp1, i_ref, dst, w);
    }
    push_codepoint_raw(dst, w, cp1);
    return true;
}

/// Unescape a JSON string body starting at `p[start..n]` when the caller already scanned to the
/// first special byte at `first_hit` (`start <= first_hit < n`).
/// Fused 8-byte SWAR load + speculative store + 256-byte LUT unescaper (zero `memcpy` calls).
/// Requires `p` to have >= 8 bytes padding past `n` and `dst` to have >= `(n - start) + 8` bytes.
/// Returns `Some((closing_quote_offset, bytes_written, has_non_ascii))` where `has_non_ascii` is
/// `true` if any raw input byte inside `p[start..closing_quote_offset]` had bit 7 set (`>= 0x80`).
@always_inline
pub unsafe const fn unescape_into_raw_at_checked(p: *const u8, start: usize, first_hit: usize, n: usize, dst: *mut u8) Option<
    (usize, usize, bool)
> {
    let mut w: usize = 0;
    let mut hi_or: u64 = 0u64;
    if first_hit > start {
        let prefix = first_hit.wrapping_sub(start);
        let mut c: usize = 0;
        while c < prefix {
            let word = ptr::read_unaligned::<u64>(p + start.wrapping_add(c));
            ptr::write_unaligned::<u64>(dst + c, word);
            let rem = prefix.wrapping_sub(c);
            if rem >= 8 {
                hi_or |= word;
            } else {
                let mask = (1u64 << (rem << 3) as u64).wrapping_sub(1u64);
                hi_or |= word & mask;
            }
            c = c.wrapping_add(8);
        }
        w = prefix;
    }
    let mut i = first_hit;
    if unlikely(i >= n) {
        return None;
    }
    let b0 = *(p + i);
    if unlikely(b0 == b'"') {
        return Some((i, w, (hi_or & 0x8080_8080_8080_8080u64) != 0u64));
    }
    if unlikely(b0 < 0x20u8 || i.wrapping_add(1) >= n) {
        return None;
    }
    let esc0 = *(p + i.wrapping_add(1));
    let m0 = ESCAPE_TABLE[esc0 as usize];
    if likely(m0 != 0u8) {
        *(dst + w) = m0;
        w = w.wrapping_add(1);
        i = i.wrapping_add(2);
    } else if esc0 == b'u' {
        i = i.wrapping_add(2);
        if !unescape_unicode_raw(p, n, &mut i, dst, &mut w) {
            return None;
        }
    } else {
        return None;
    }
    while i < n {
        let b_peek = *(p + i);
        if b_peek == b'"' {
            return Some((i, w, (hi_or & 0x8080_8080_8080_8080u64) != 0u64));
        }
        if b_peek == b'\\' {
            if unlikely(i.wrapping_add(1) >= n) {
                return None;
            }
            let esc = *(p + i.wrapping_add(1));
            let mapped = ESCAPE_TABLE[esc as usize];
            if likely(mapped != 0u8) {
                *(dst + w) = mapped;
                w = w.wrapping_add(1);
                i = i.wrapping_add(2);
                continue;
            }
            if esc == b'u' {
                i = i.wrapping_add(2);
                if !unescape_unicode_raw(p, n, &mut i, dst, &mut w) {
                    return None;
                }
                continue;
            }
            return None;
        }
        let word = ptr::read_unaligned::<u64>(p + i);
        ptr::write_unaligned::<u64>(dst + w, word);
        let mask = find_string_special_u64(word);
        if mask == 0u64 {
            hi_or |= word;
            i = i.wrapping_add(8);
            w = w.wrapping_add(8);
            continue;
        }
        let k = mask.trailing_zeros() >> 3;
        let hit = i.wrapping_add(k);
        if unlikely(hit >= n) {
            return None;
        }
        if k > 0 {
            let kmask = (1u64 << (k << 3) as u64).wrapping_sub(1u64);
            hi_or |= word & kmask;
        }
        w = w.wrapping_add(k);
        let b = *(p + hit);
        if b == b'"' {
            return Some((hit, w, (hi_or & 0x8080_8080_8080_8080u64) != 0u64));
        }
        if unlikely(b < 0x20u8 || hit.wrapping_add(1) >= n) {
            return None;
        }
        let esc = *(p + hit.wrapping_add(1));
        let mapped = ESCAPE_TABLE[esc as usize];
        if likely(mapped != 0u8) {
            *(dst + w) = mapped;
            w = w.wrapping_add(1);
            i = hit.wrapping_add(2);
        } else if esc == b'u' {
            i = hit.wrapping_add(2);
            if !unescape_unicode_raw(p, n, &mut i, dst, &mut w) {
                return None;
            }
        } else {
            return None;
        }
    }
    return None;
}

/// Fast raw unescape when UTF-8 has already been validated (no `hi_or` tracking).
/// Requires `p` to have >= 8 bytes padding past `n` and `dst` to have >= `(n - start) + 8` bytes.
@always_inline
pub unsafe const fn unescape_into_raw_at_fast(p: *const u8, start: usize, first_hit: usize, n: usize, dst: *mut u8) Option<
    (usize, usize)
> {
    let mut w: usize = 0;
    if first_hit > start {
        let prefix = first_hit.wrapping_sub(start);
        let mut c: usize = 0;
        while c < prefix {
            ptr::write_unaligned::<u64>(dst + c, ptr::read_unaligned::<u64>(p + start.wrapping_add(c)));
            c = c.wrapping_add(8);
        }
        w = prefix;
    }
    let mut i = first_hit;
    if unlikely(i >= n) {
        return None;
    }
    let b0 = *(p + i);
    if unlikely(b0 == b'"') {
        return Some((i, w));
    }
    if unlikely(b0 < 0x20u8 || i.wrapping_add(1) >= n) {
        return None;
    }
    let esc0 = *(p + i.wrapping_add(1));
    let m0 = ESCAPE_TABLE[esc0 as usize];
    if likely(m0 != 0u8) {
        *(dst + w) = m0;
        w = w.wrapping_add(1);
        i = i.wrapping_add(2);
    } else if esc0 == b'u' {
        i = i.wrapping_add(2);
        if !unescape_unicode_raw(p, n, &mut i, dst, &mut w) {
            return None;
        }
    } else {
        return None;
    }
    while i < n {
        let b_peek = *(p + i);
        if b_peek == b'"' {
            return Some((i, w));
        }
        if b_peek == b'\\' {
            if unlikely(i.wrapping_add(1) >= n) {
                return None;
            }
            let esc = *(p + i.wrapping_add(1));
            let mapped = ESCAPE_TABLE[esc as usize];
            if likely(mapped != 0u8) {
                *(dst + w) = mapped;
                w = w.wrapping_add(1);
                i = i.wrapping_add(2);
                continue;
            }
            if esc == b'u' {
                i = i.wrapping_add(2);
                if !unescape_unicode_raw(p, n, &mut i, dst, &mut w) {
                    return None;
                }
                continue;
            }
            return None;
        }
        let word = ptr::read_unaligned::<u64>(p + i);
        ptr::write_unaligned::<u64>(dst + w, word);
        let mask = find_string_special_u64(word);
        if mask == 0u64 {
            i = i.wrapping_add(8);
            w = w.wrapping_add(8);
            continue;
        }
        let k = mask.trailing_zeros() >> 3;
        let hit = i.wrapping_add(k);
        if unlikely(hit >= n) {
            return None;
        }
        w = w.wrapping_add(k);
        let b = *(p + hit);
        if b == b'"' {
            return Some((hit, w));
        }
        if unlikely(b < 0x20u8 || hit.wrapping_add(1) >= n) {
            return None;
        }
        let esc = *(p + hit.wrapping_add(1));
        let mapped = ESCAPE_TABLE[esc as usize];
        if likely(mapped != 0u8) {
            *(dst + w) = mapped;
            w = w.wrapping_add(1);
            i = hit.wrapping_add(2);
        } else if esc == b'u' {
            i = hit.wrapping_add(2);
            if !unescape_unicode_raw(p, n, &mut i, dst, &mut w) {
                return None;
            }
        } else {
            return None;
        }
    }
    return None;
}

/// Requires `p` to have >= 8 bytes padding past `n` and `dst` to have >= `(n - start) + 8` bytes.
/// Returns `Some((closing_quote_offset, bytes_written))`.
@always_inline
pub unsafe const fn unescape_into_raw_at(p: *const u8, start: usize, first_hit: usize, n: usize, dst: *mut u8) Option<
    (usize, usize)
> {
    return unescape_into_raw_at_fast(p, start, first_hit, n, dst);
}

/// Unescape a JSON string body starting at `p[start..n]` (after opening `"`) straight into a
/// caller-provided raw buffer `dst` with capacity `>= (n - start) + 8`.
/// Requires `p` to have >= 8 bytes of padding past `n`.
/// Returns `Some((closing_quote_offset, bytes_written))` or `None` on syntax/escape error.
pub unsafe const fn unescape_into_raw(p: *const u8, start: usize, n: usize, dst: *mut u8) Option<(usize, usize)> {
    let mut i = start;
    let mut w: usize = 0;
    while i < n {
        let b_peek = *(p + i);
        if b_peek == b'"' {
            return Some((i, w));
        }
        if b_peek == b'\\' {
            if unlikely(i.wrapping_add(1) >= n) {
                return None;
            }
            let esc = *(p + i.wrapping_add(1));
            let mapped = ESCAPE_TABLE[esc as usize];
            if likely(mapped != 0u8) {
                *(dst + w) = mapped;
                w = w.wrapping_add(1);
                i = i.wrapping_add(2);
                continue;
            }
            if esc == b'u' {
                i = i.wrapping_add(2);
                if !unescape_unicode_raw(p, n, &mut i, dst, &mut w) {
                    return None;
                }
                continue;
            }
            return None;
        }
        let word = ptr::read_unaligned::<u64>(p + i);
        ptr::write_unaligned::<u64>(dst + w, word);
        let mask = find_string_special_u64(word);
        if mask == 0u64 {
            i = i.wrapping_add(8);
            w = w.wrapping_add(8);
            continue;
        }
        let k = mask.trailing_zeros() >> 3;
        let hit = i.wrapping_add(k);
        if unlikely(hit >= n) {
            return None;
        }
        w = w.wrapping_add(k);
        let b = *(p + hit);
        if b == b'"' {
            return Some((hit, w));
        }
        if unlikely(b < 0x20u8 || hit.wrapping_add(1) >= n) {
            return None;
        }
        let esc = *(p + hit.wrapping_add(1));
        let mapped = ESCAPE_TABLE[esc as usize];
        if likely(mapped != 0u8) {
            *(dst + w) = mapped;
            w = w.wrapping_add(1);
            i = hit.wrapping_add(2);
        } else if esc == b'u' {
            i = hit.wrapping_add(2);
            if !unescape_unicode_raw(p, n, &mut i, dst, &mut w) {
                return None;
            }
        } else {
            return None;
        }
    }
    return None;
}

/// Unescape a JSON string body starting at `p[start..n]` (immediately after opening `"`),
/// appending UTF-8 bytes into `out`. Returns `Some(closing_quote_offset)` or `None` on syntax/escape error.
pub fn unescape_into_vec(p: *const u8, start: usize, n: usize, out: &mut Vector<u8>) Option<usize> {
    let mut i = start;
    while i < n {
        let hit = find_string_special(p, i, n);
        if hit > i {
            out.extend_from_slice(unsafe Slice::<u8> { ptr: p + i, len: hit - i });
        }
        if hit >= n {
            return None;
        }
        let b = unsafe *(p + hit);
        if b == b'"' {
            return Some(hit);
        }
        if b < 0x20u8 {
            return None;
        }
        // b == '\\'
        if hit + 1 >= n {
            return None;
        }
        let esc = unsafe *(p + hit + 1);
        i = hit + 2;
        switch esc {
            b'"' => out.push(b'"'),
            b'\\' => out.push(b'\\'),
            b'/' => out.push(b'/'),
            b'b' => out.push(0x08u8),
            b'f' => out.push(0x0Cu8),
            b'n' => out.push(b'\n'),
            b'r' => out.push(b'\r'),
            b't' => out.push(b'\t'),
            b'u' => {
                if i + 4 > n {
                    return None;
                }
                let u1 = parse_hex4(unsafe (p + i));
                if u1 < 0 {
                    return None;
                }
                i += 4;
                let cp1 = u1 as u32;
                if cp1 >= 0xD800u32 && cp1 <= 0xDBFFu32 {
                    if i + 6 > n || unsafe *(p + i) != b'\\' || unsafe *(p + i + 1) != b'u' {
                        return None;
                    }
                    let u2 = parse_hex4(unsafe (p + i + 2));
                    if u2 < 0 {
                        return None;
                    }
                    let cp2 = u2 as u32;
                    if cp2 < 0xDC00u32 || cp2 > 0xDFFFu32 {
                        return None;
                    }
                    i += 6;
                    let cp = 0x10000u32 + (cp1 - 0xD800u32 << 10u32) + (cp2 - 0xDC00u32);
                    push_codepoint_vec(out, cp);
                } else if cp1 >= 0xDC00u32 && cp1 <= 0xDFFFu32 {
                    return None;
                } else {
                    push_codepoint_vec(out, cp1);
                }
            },
            _ => {
                return None;
            },
        }
    }
    return None;
}

/// Unescape a JSON string body starting at `p[start..n]` (after opening `"`) into a `String`.
/// Fast path: when there are no escapes, reserves once and copies in a single `memcpy`.
pub fn unescape_into_string(p: *const u8, start: usize, n: usize, out: &mut String) Option<usize> {
    let first = find_string_special(p, start, n);
    if first >= n {
        return None;
    }
    let fb = unsafe *(p + first);
    if fb == b'"' {
        if first > start {
            out.push_str(unsafe str::from_raw(p + start, first - start));
        }
        return Some(first);
    }
    if fb < 0x20u8 {
        return None;
    }
    // Escaped string path: copy clean prefix then decode escapes in chunks.
    if first > start {
        out.push_str(unsafe str::from_raw(p + start, first - start));
    }
    let mut i = first;
    while i < n {
        let hit = if i == first {
            first
        } else {
            find_string_special(p, i, n)
        };
        if hit > i {
            out.push_str(unsafe str::from_raw(p + i, hit - i));
        }
        if hit >= n {
            return None;
        }
        let b = unsafe *(p + hit);
        if b == b'"' {
            return Some(hit);
        }
        if b < 0x20u8 {
            return None;
        }
        if hit + 1 >= n {
            return None;
        }
        let esc = unsafe *(p + hit + 1);
        i = hit + 2;
        let mapped = ESCAPE_TABLE[esc as usize];
        if likely(mapped != 0u8) {
            out.push_byte(mapped);
        } else if esc == b'u' {
            if i + 4 > n {
                return None;
            }
            let u1 = parse_hex4(unsafe (p + i));
            if u1 < 0 {
                return None;
            }
            i += 4;
            let cp1 = u1 as u32;
            if cp1 >= 0xD800u32 && cp1 <= 0xDBFFu32 {
                if i + 6 > n || unsafe *(p + i) != b'\\' || unsafe *(p + i + 1) != b'u' {
                    return None;
                }
                let u2 = parse_hex4(unsafe (p + i + 2));
                if u2 < 0 {
                    return None;
                }
                let cp2 = u2 as u32;
                if cp2 < 0xDC00u32 || cp2 > 0xDFFFu32 {
                    return None;
                }
                i += 6;
                let cp = 0x10000u32 + (cp1 - 0xD800u32 << 10u32) + (cp2 - 0xDC00u32);
                push_codepoint_str(out, cp);
            } else if cp1 >= 0xDC00u32 && cp1 <= 0xDFFFu32 {
                return None;
            } else {
                push_codepoint_str(out, cp1);
            }
        } else {
            return None;
        }
    }
    return None;
}

/// Result of scanning one 64-byte-aligned chunk under both `start_in_str = 0` and `start_in_str = ~0u64`.
pub struct SpecChunkResult {
    pub masks0: Vector<u64>,
    pub masks1: Vector<u64>,
    pub count0: usize,
    pub count1: usize,
    pub flip: u64,
    pub ctrl_err0: bool,
    pub ctrl_err1: bool,
    pub saw_bs: bool,
    pub utf8_ok: bool,
}

extend SpecChunkResult {
    pub fn new() SpecChunkResult {
        return SpecChunkResult {
            masks0: Vector::<u64>::new(),
            masks1: Vector::<u64>::new(),
            count0: 0,
            count1: 0,
            flip: 0u64,
            ctrl_err0: false,
            ctrl_err1: false,
            saw_bs: false,
            utf8_ok: true,
        };
    }
}

@always_inline
unsafe const fn count_preceding_backslashes(p: *const u8, pos: usize) usize
    ensures |r| r <= pos
{
    let mut k = pos;
    let mut cnt: usize = 0;
    while k > 0 && *(p + k - 1) == b'\\'
        invariant k <= pos && cnt == pos - k
        decreases k
    {
        cnt += 1;
        k -= 1;
    }
    return cnt;
}

@always_inline
const fn is_op_or_ws_byte(b: u8) bool {
    return b == b' ' || b == b'\t' || b == b'\n' || b == b'\r' || b == b'{' || b == b'}' || b == b'[' || b == b']' || b == b':' || b == b',';
}

// Compute a deterministic UTF-8 codepoint boundary <= `pos` (scanning back at most 3 continuation bytes).
// Guarantees chunk partitions `[utf8_boundary(lo), utf8_boundary(hi))` cover `[0, n)` with zero overlap
// and never split a valid multi-byte UTF-8 sequence.
@always_inline
unsafe const fn utf8_boundary(p: *const u8, pos: usize, n: usize) usize
    ensures |r| (pos == 0 || pos >= n ==> r == pos) && (pos > 0 && pos < n ==> r <= pos && pos - r <= 3)
{
    if pos == 0 || pos >= n {
        return pos;
    }
    if (*(p + pos) & 0xC0u8) != 0x80u8 {
        return pos;
    }
    let mut k = pos;
    let mut steps: usize = 0;
    while k > 0 && steps < 3 && (*(p + k) & 0xC0u8) == 0x80u8
        invariant k <= pos && steps <= 3 && pos - k == steps
        decreases 3 - steps
    {
        k -= 1;
        steps += 1;
    }
    return k;
}

type SpecChunkKernel = fn(*const u8, usize, usize, usize, bool, bool, &mut SpecChunkResult);

fn scan_chunk_spec_portable(
    p: *const u8,
    total_len: usize,
    lo: usize,
    hi: usize,
    is_first: bool,
    check_utf8: bool,
    out: &mut SpecChunkResult,
) {
    let num_blocks = (hi - lo + 63) / 64;
    out.masks0.resize_default(num_blocks);
    if !is_first {
        out.masks1.resize_default(num_blocks);
    }

    let mut prev_esc: u64 = 0u64;
    let mut prev_in_str0: u64 = 0u64;
    let mut prev_in_str1: u64 = 0xFFFF_FFFF_FFFF_FFFFu64;
    let mut prev_pseudo0: u64 = 1u64;
    let mut prev_pseudo1: u64 = 0u64;
    if !is_first {
        let bs_before = unsafe count_preceding_backslashes(p, lo);
        prev_esc = (bs_before & 1) as u64;
        let b_prev = unsafe *(p + lo - 1);
        let prev_unesc_quote = b_prev == b'"' && (unsafe count_preceding_backslashes(p, lo - 1) & 1) == 0;
        prev_pseudo0 = if prev_unesc_quote || is_op_or_ws_byte(b_prev) {
            1u64
        } else {
            0u64
        };
    }

    let mut ctrl0: u64 = 0u64;
    let mut ctrl1: u64 = 0u64;
    let mut saw_bs = false;
    let mut cnt0: usize = 0;
    let mut cnt1: usize = 0;

    let m0_ptr = out.masks0.as_mut_ptr();
    let m1_ptr = if is_first {
        m0_ptr
    } else {
        out.masks1.as_mut_ptr()
    };

    for b in 0..num_blocks {
        let i = lo + b * 64;
        let v0 = unsafe load_unaligned::<u8, 16>(p + i);
        let v1 = unsafe load_unaligned::<u8, 16>(p + i + 16);
        let v2 = unsafe load_unaligned::<u8, 16>(p + i + 32);
        let v3 = unsafe load_unaligned::<u8, 16>(p + i + 48);

        let m = classify_block64_16(v0, v1, v2, v3);
        let rem = hi - i;
        let valid_mask: u64 = if rem >= 64 {
            0xFFFF_FFFF_FFFF_FFFFu64
        } else {
            (1u64 << rem as u64) - 1u64
        };

        let escaped = compute_escaped(m.bs & valid_mask, &mut prev_esc);
        let unescaped_quotes = m.quotes & valid_mask & ~escaped;
        let in_str_raw = prefix_xor_portable(unescaped_quotes);

        let s0 = step_block_masks(
            m,
            valid_mask,
            in_str_raw,
            unescaped_quotes,
            &mut prev_in_str0,
            &mut prev_pseudo0,
            &mut ctrl0,
            &mut saw_bs,
        );
        unsafe *(m0_ptr + b) = s0;
        cnt0 += s0.count_ones();

        if !is_first {
            let s1 = step_block_masks(
                m,
                valid_mask,
                in_str_raw,
                unescaped_quotes,
                &mut prev_in_str1,
                &mut prev_pseudo1,
                &mut ctrl1,
                &mut saw_bs,
            );
            unsafe *(m1_ptr + b) = s1;
            cnt1 += s1.count_ones();
        }
    }

    out.count0 = cnt0;
    out.count1 = cnt1;
    out.flip = prev_in_str0;
    out.ctrl_err0 = ctrl0 != 0u64;
    out.ctrl_err1 = ctrl1 != 0u64;
    out.saw_bs = saw_bs;
    if check_utf8 {
        let u_start = unsafe utf8_boundary(p, lo, total_len);
        let u_end = unsafe utf8_boundary(p, hi, total_len);
        out.utf8_ok = utf8::validate_utf8(unsafe Slice::<u8> { ptr: p + u_start, len: u_end - u_start });
    } else {
        out.utf8_ok = true;
    }
}

@arch(aarch64)
struct SpecA64State {
    prev_esc: u64,
    prev_in_str0: u64,
    prev_in_str1: u64,
    prev_pseudo0: u64,
    prev_pseudo1: u64,
    ctrl0: u64,
    ctrl1: u64,
    cnt0: usize,
    cnt1: usize,
    saw_bs: bool,
    has_non_ascii: bool,
}

@arch(aarch64)
@target_feature([cpu::Feature::Pmull])
@noinline
unsafe fn scan_chunk_spec_aarch64_leaf(
    p: *const u8,
    lo: usize,
    hi: usize,
    num_blocks: usize,
    is_first: bool,
    m0_ptr: *mut u64,
    m1_ptr: *mut u64,
    st: &mut SpecA64State,
) {
    let lo_lut = Simd::<u8, 16>::from_array(LUT_LO_A64);
    let hi_lut = Simd::<u8, 16>::from_array(LUT_HI_A64);
    let bit_mask = Simd::<u8, 16>::from_array(NEON_BIT_MASK);
    let neg4 = Simd::<i8, 16>::splat(-4i8);
    let q_v = Simd::<u8, 16>::splat(b'"');
    let mask_lo = Simd::<u8, 16>::splat(0x0Fu8);
    let op_bits = Simd::<u8, 16>::splat(0x1Cu8);
    let rare_bits = Simd::<u8, 16>::splat(0xC3u8);
    let ws_bits = Simd::<u8, 16>::splat(0x03u8);
    let bs_bits = Simd::<u8, 16>::splat(0x40u8);
    let ctrl_bits = Simd::<u8, 16>::splat(0x80u8);

    let mut prev_esc = st.prev_esc;
    let mut prev_in_str0 = st.prev_in_str0;
    let mut prev_in_str1 = st.prev_in_str1;
    let mut prev_pseudo0 = st.prev_pseudo0;
    let mut prev_pseudo1 = st.prev_pseudo1;
    let mut ctrl0 = st.ctrl0;
    let mut ctrl1 = st.ctrl1;
    let mut saw_bs = st.saw_bs;
    let mut cnt0 = st.cnt0;
    let mut cnt1 = st.cnt1;
    let mut non_ascii = Simd::<u8, 16>::splat(0u8);

    // Full 2x64-byte (128B/iter) unrolled loop for all full blocks before the final partial block.
    // Uses direct advancing pointers (`cur`, `m0`, `m1`) for paired `ldp`/`stp` and `step_block_fast_clean`
    // to keep register pressure minimal (zero spills).
    let full_blocks = hi.wrapping_sub(lo) >> 6;
    let mut b: usize = 0;
    let mut cur = p + lo;
    let mut m0 = m0_ptr;
    let mut m1 = m1_ptr;
    while b.wrapping_add(2) <= full_blocks {
        // --- Block 0 ---
        let v0 = load_unaligned::<u8, 16>(cur);
        let v1 = load_unaligned::<u8, 16>(cur + 16);
        let v2 = load_unaligned::<u8, 16>(cur + 32);
        let v3 = load_unaligned::<u8, 16>(cur + 48);

        non_ascii = non_ascii | (v0 | v1 | (v2 | v3));

        let quotes0 = neon_movemask_bulk(
            a64::eq_u8(v0, q_v) & bit_mask,
            a64::eq_u8(v1, q_v) & bit_mask,
            a64::eq_u8(v2, q_v) & bit_mask,
            a64::eq_u8(v3, q_v) & bit_mask,
        );

        let c0 = simd::swizzle_or_zero(lo_lut, v0 & mask_lo) & simd::swizzle_or_zero(hi_lut, a64::shl_u8(v0, neg4));
        let c1 = simd::swizzle_or_zero(lo_lut, v1 & mask_lo) & simd::swizzle_or_zero(hi_lut, a64::shl_u8(v1, neg4));
        let c2 = simd::swizzle_or_zero(lo_lut, v2 & mask_lo) & simd::swizzle_or_zero(hi_lut, a64::shl_u8(v2, neg4));
        let c3 = simd::swizzle_or_zero(lo_lut, v3 & mask_lo) & simd::swizzle_or_zero(hi_lut, a64::shl_u8(v3, neg4));

        let op0 = neon_movemask_bulk(
            a64::tst_u8(c0, op_bits) & bit_mask,
            a64::tst_u8(c1, op_bits) & bit_mask,
            a64::tst_u8(c2, op_bits) & bit_mask,
            a64::tst_u8(c3, op_bits) & bit_mask,
        );
        let c_or0 = c0 | c1 | (c2 | c3);
        let s0_a: u64;
        let mut s1_a: u64 = 0u64;
        if likely(a64::max_u8(c_or0 & rare_bits) == 0u8 && prev_esc == 0u64) {
            let in_str_raw0 = prefix_xor_portable(quotes0);
            s0_a = step_block_fast_clean(op0, in_str_raw0, quotes0, &mut prev_in_str0, &mut prev_pseudo0);
            if !is_first {
                s1_a = step_block_fast_clean(op0, in_str_raw0, quotes0, &mut prev_in_str1, &mut prev_pseudo1);
            }
        } else {
            let bs0 = if a64::max_u8(c_or0 & bs_bits) != 0u8 {
                neon_movemask_bulk(
                    a64::tst_u8(c0, bs_bits) & bit_mask,
                    a64::tst_u8(c1, bs_bits) & bit_mask,
                    a64::tst_u8(c2, bs_bits) & bit_mask,
                    a64::tst_u8(c3, bs_bits) & bit_mask,
                )
            } else {
                0u64
            };
            let ws0 = if a64::max_u8(c_or0 & ws_bits) != 0u8 {
                neon_movemask_bulk(
                    a64::tst_u8(c0, ws_bits) & bit_mask,
                    a64::tst_u8(c1, ws_bits) & bit_mask,
                    a64::tst_u8(c2, ws_bits) & bit_mask,
                    a64::tst_u8(c3, ws_bits) & bit_mask,
                )
            } else {
                0u64
            };
            let ctrl_a = if a64::max_u8(c_or0 & ctrl_bits) != 0u8 {
                neon_movemask_bulk(
                    a64::tst_u8(c0, ctrl_bits) & bit_mask,
                    a64::tst_u8(c1, ctrl_bits) & bit_mask,
                    a64::tst_u8(c2, ctrl_bits) & bit_mask,
                    a64::tst_u8(c3, ctrl_bits) & bit_mask,
                )
            } else {
                0u64
            };
            let uq0 = if bs0 == 0u64 && prev_esc == 0u64 {
                quotes0
            } else {
                let escaped0 = compute_escaped(bs0, &mut prev_esc);
                quotes0 & ~escaped0
            };
            let in_str_raw0 = prefix_xor_pmull(uq0);
            s0_a = step_block_masks_full(
                bs0,
                op0,
                ws0,
                ctrl_a,
                in_str_raw0,
                uq0,
                &mut prev_in_str0,
                &mut prev_pseudo0,
                &mut ctrl0,
                &mut saw_bs,
            );
            if !is_first {
                s1_a = step_block_masks_full(
                    bs0,
                    op0,
                    ws0,
                    ctrl_a,
                    in_str_raw0,
                    uq0,
                    &mut prev_in_str1,
                    &mut prev_pseudo1,
                    &mut ctrl1,
                    &mut saw_bs,
                );
            }
        }

        // --- Block 1 ---
        let v4 = load_unaligned::<u8, 16>(cur + 64);
        let v5 = load_unaligned::<u8, 16>(cur + 80);
        let v6 = load_unaligned::<u8, 16>(cur + 96);
        let v7 = load_unaligned::<u8, 16>(cur + 112);

        non_ascii = non_ascii | (v4 | v5 | (v6 | v7));

        let quotes1 = neon_movemask_bulk(
            a64::eq_u8(v4, q_v) & bit_mask,
            a64::eq_u8(v5, q_v) & bit_mask,
            a64::eq_u8(v6, q_v) & bit_mask,
            a64::eq_u8(v7, q_v) & bit_mask,
        );

        let c4 = simd::swizzle_or_zero(lo_lut, v4 & mask_lo) & simd::swizzle_or_zero(hi_lut, a64::shl_u8(v4, neg4));
        let c5 = simd::swizzle_or_zero(lo_lut, v5 & mask_lo) & simd::swizzle_or_zero(hi_lut, a64::shl_u8(v5, neg4));
        let c6 = simd::swizzle_or_zero(lo_lut, v6 & mask_lo) & simd::swizzle_or_zero(hi_lut, a64::shl_u8(v6, neg4));
        let c7 = simd::swizzle_or_zero(lo_lut, v7 & mask_lo) & simd::swizzle_or_zero(hi_lut, a64::shl_u8(v7, neg4));

        let op1 = neon_movemask_bulk(
            a64::tst_u8(c4, op_bits) & bit_mask,
            a64::tst_u8(c5, op_bits) & bit_mask,
            a64::tst_u8(c6, op_bits) & bit_mask,
            a64::tst_u8(c7, op_bits) & bit_mask,
        );
        let c_or1 = c4 | c5 | (c6 | c7);
        let s0_b: u64;
        let mut s1_b: u64 = 0u64;
        if likely(a64::max_u8(c_or1 & rare_bits) == 0u8 && prev_esc == 0u64) {
            let in_str_raw1 = prefix_xor_portable(quotes1);
            s0_b = step_block_fast_clean(op1, in_str_raw1, quotes1, &mut prev_in_str0, &mut prev_pseudo0);
            if !is_first {
                s1_b = step_block_fast_clean(op1, in_str_raw1, quotes1, &mut prev_in_str1, &mut prev_pseudo1);
            }
        } else {
            let bs1 = if a64::max_u8(c_or1 & bs_bits) != 0u8 {
                neon_movemask_bulk(
                    a64::tst_u8(c4, bs_bits) & bit_mask,
                    a64::tst_u8(c5, bs_bits) & bit_mask,
                    a64::tst_u8(c6, bs_bits) & bit_mask,
                    a64::tst_u8(c7, bs_bits) & bit_mask,
                )
            } else {
                0u64
            };
            let ws1 = if a64::max_u8(c_or1 & ws_bits) != 0u8 {
                neon_movemask_bulk(
                    a64::tst_u8(c4, ws_bits) & bit_mask,
                    a64::tst_u8(c5, ws_bits) & bit_mask,
                    a64::tst_u8(c6, ws_bits) & bit_mask,
                    a64::tst_u8(c7, ws_bits) & bit_mask,
                )
            } else {
                0u64
            };
            let ctrl_b = if a64::max_u8(c_or1 & ctrl_bits) != 0u8 {
                neon_movemask_bulk(
                    a64::tst_u8(c4, ctrl_bits) & bit_mask,
                    a64::tst_u8(c5, ctrl_bits) & bit_mask,
                    a64::tst_u8(c6, ctrl_bits) & bit_mask,
                    a64::tst_u8(c7, ctrl_bits) & bit_mask,
                )
            } else {
                0u64
            };
            let uq1 = if bs1 == 0u64 && prev_esc == 0u64 {
                quotes1
            } else {
                let escaped1 = compute_escaped(bs1, &mut prev_esc);
                quotes1 & ~escaped1
            };
            let in_str_raw1 = prefix_xor_pmull(uq1);
            s0_b = step_block_masks_full(
                bs1,
                op1,
                ws1,
                ctrl_b,
                in_str_raw1,
                uq1,
                &mut prev_in_str0,
                &mut prev_pseudo0,
                &mut ctrl0,
                &mut saw_bs,
            );
            if !is_first {
                s1_b = step_block_masks_full(
                    bs1,
                    op1,
                    ws1,
                    ctrl_b,
                    in_str_raw1,
                    uq1,
                    &mut prev_in_str1,
                    &mut prev_pseudo1,
                    &mut ctrl1,
                    &mut saw_bs,
                );
            }
        }

        *m0 = s0_a;
        *(m0 + 1) = s0_b;
        cnt0 = cnt0.wrapping_add(s0_a.count_ones()).wrapping_add(s0_b.count_ones());
        if !is_first {
            *m1 = s1_a;
            *(m1 + 1) = s1_b;
            cnt1 = cnt1.wrapping_add(s1_a.count_ones()).wrapping_add(s1_b.count_ones());
        }

        cur = cur + 128;
        m0 = m0 + 2;
        m1 = m1 + 2;
        b = b.wrapping_add(2);
    }

    while b < num_blocks {
        let i = lo.wrapping_add(b << 6);
        let v0 = load_unaligned::<u8, 16>(p + i);
        let v1 = load_unaligned::<u8, 16>(p + i + 16);
        let v2 = load_unaligned::<u8, 16>(p + i + 32);
        let v3 = load_unaligned::<u8, 16>(p + i + 48);

        non_ascii = non_ascii | (v0 | v1 | (v2 | v3));

        let quotes = neon_movemask_bulk(
            a64::eq_u8(v0, q_v) & bit_mask,
            a64::eq_u8(v1, q_v) & bit_mask,
            a64::eq_u8(v2, q_v) & bit_mask,
            a64::eq_u8(v3, q_v) & bit_mask,
        );

        let c0 = simd::swizzle_or_zero(lo_lut, v0 & mask_lo) & simd::swizzle_or_zero(hi_lut, a64::shl_u8(v0, neg4));
        let c1 = simd::swizzle_or_zero(lo_lut, v1 & mask_lo) & simd::swizzle_or_zero(hi_lut, a64::shl_u8(v1, neg4));
        let c2 = simd::swizzle_or_zero(lo_lut, v2 & mask_lo) & simd::swizzle_or_zero(hi_lut, a64::shl_u8(v2, neg4));
        let c3 = simd::swizzle_or_zero(lo_lut, v3 & mask_lo) & simd::swizzle_or_zero(hi_lut, a64::shl_u8(v3, neg4));

        let op = neon_movemask_bulk(
            a64::tst_u8(c0, op_bits) & bit_mask,
            a64::tst_u8(c1, op_bits) & bit_mask,
            a64::tst_u8(c2, op_bits) & bit_mask,
            a64::tst_u8(c3, op_bits) & bit_mask,
        );
        let bs = neon_movemask_bulk(
            a64::tst_u8(c0, bs_bits) & bit_mask,
            a64::tst_u8(c1, bs_bits) & bit_mask,
            a64::tst_u8(c2, bs_bits) & bit_mask,
            a64::tst_u8(c3, bs_bits) & bit_mask,
        );
        let ws = neon_movemask_bulk(
            a64::tst_u8(c0, ws_bits) & bit_mask,
            a64::tst_u8(c1, ws_bits) & bit_mask,
            a64::tst_u8(c2, ws_bits) & bit_mask,
            a64::tst_u8(c3, ws_bits) & bit_mask,
        );
        let ctrl = neon_movemask_bulk(
            a64::tst_u8(c0, ctrl_bits) & bit_mask,
            a64::tst_u8(c1, ctrl_bits) & bit_mask,
            a64::tst_u8(c2, ctrl_bits) & bit_mask,
            a64::tst_u8(c3, ctrl_bits) & bit_mask,
        );

        let m = BlockMasks { bs: bs, quotes: quotes, op: op, ws: ws, ctrl: ctrl };
        let rem = hi.wrapping_sub(i);
        let valid_mask: u64 = if likely(rem >= 64) {
            0xFFFF_FFFF_FFFF_FFFFu64
        } else {
            (1u64 << rem as u64) - 1u64
        };

        let unescaped_quotes = if likely(bs == 0u64 && prev_esc == 0u64) {
            quotes & valid_mask
        } else {
            let escaped = compute_escaped(bs & valid_mask, &mut prev_esc);
            quotes & valid_mask & ~escaped
        };
        let in_str_raw = prefix_xor_pmull(unescaped_quotes);

        let s0 = step_block_masks(
            m,
            valid_mask,
            in_str_raw,
            unescaped_quotes,
            &mut prev_in_str0,
            &mut prev_pseudo0,
            &mut ctrl0,
            &mut saw_bs,
        );
        *(m0_ptr + b) = s0;
        cnt0 = cnt0.wrapping_add(s0.count_ones());

        if !is_first {
            let s1 = step_block_masks(
                m,
                valid_mask,
                in_str_raw,
                unescaped_quotes,
                &mut prev_in_str1,
                &mut prev_pseudo1,
                &mut ctrl1,
                &mut saw_bs,
            );
            *(m1_ptr + b) = s1;
            cnt1 = cnt1.wrapping_add(s1.count_ones());
        }
        b = b.wrapping_add(1);
    }

    st.prev_esc = prev_esc;
    st.prev_in_str0 = prev_in_str0;
    st.prev_in_str1 = prev_in_str1;
    st.prev_pseudo0 = prev_pseudo0;
    st.prev_pseudo1 = prev_pseudo1;
    st.ctrl0 = ctrl0;
    st.ctrl1 = ctrl1;
    st.cnt0 = cnt0;
    st.cnt1 = cnt1;
    st.saw_bs = saw_bs;
    st.has_non_ascii = a64::max_u8(non_ascii) >= 0x80u8;
}

@arch(aarch64)
@target_feature([cpu::Feature::Pmull])
fn scan_chunk_spec_aarch64_pmull(
    p: *const u8,
    total_len: usize,
    lo: usize,
    hi: usize,
    is_first: bool,
    check_utf8: bool,
    out: &mut SpecChunkResult,
) {
    let num_blocks = (hi - lo + 63) / 64;
    out.masks0.resize_default(num_blocks);
    if !is_first {
        out.masks1.resize_default(num_blocks);
    }

    let mut st = SpecA64State {
        prev_esc: 0u64,
        prev_in_str0: 0u64,
        prev_in_str1: 0xFFFF_FFFF_FFFF_FFFFu64,
        prev_pseudo0: 1u64,
        prev_pseudo1: 0u64,
        ctrl0: 0u64,
        ctrl1: 0u64,
        cnt0: 0,
        cnt1: 0,
        saw_bs: false,
        has_non_ascii: false,
    };
    if !is_first {
        let bs_before = unsafe count_preceding_backslashes(p, lo);
        st.prev_esc = (bs_before & 1) as u64;
        let b_prev = unsafe *(p + lo - 1);
        let prev_unesc_quote = b_prev == b'"' && (unsafe count_preceding_backslashes(p, lo - 1) & 1) == 0;
        st.prev_pseudo0 = if prev_unesc_quote || is_op_or_ws_byte(b_prev) {
            1u64
        } else {
            0u64
        };
    }

    let m0_ptr = out.masks0.as_mut_ptr();
    let m1_ptr = if is_first {
        m0_ptr
    } else {
        out.masks1.as_mut_ptr()
    };

    unsafe scan_chunk_spec_aarch64_leaf(p, lo, hi, num_blocks, is_first, m0_ptr, m1_ptr, &mut st);

    out.count0 = st.cnt0;
    out.count1 = st.cnt1;
    out.flip = st.prev_in_str0;
    out.ctrl_err0 = st.ctrl0 != 0u64;
    out.ctrl_err1 = st.ctrl1 != 0u64;
    out.saw_bs = st.saw_bs;
    if check_utf8 && unlikely(st.has_non_ascii) {
        let u_start = unsafe utf8_boundary(p, lo, total_len);
        let u_end = unsafe utf8_boundary(p, hi, total_len);
        out.utf8_ok = utf8::validate_utf8(unsafe Slice::<u8> { ptr: p + u_start, len: u_end - u_start });
    } else {
        out.utf8_ok = true;
    }
}

@arch(x86_64)
@target_feature(cpu::X86_64_V3_PLUS)
fn scan_chunk_spec_x86_avx2(
    p: *const u8,
    total_len: usize,
    lo: usize,
    hi: usize,
    is_first: bool,
    check_utf8: bool,
    out: &mut SpecChunkResult,
) {
    let num_blocks = (hi - lo + 63) / 64;
    out.masks0.resize_default(num_blocks);
    if !is_first {
        out.masks1.resize_default(num_blocks);
    }

    let mut prev_esc: u64 = 0u64;
    let mut prev_in_str0: u64 = 0u64;
    let mut prev_in_str1: u64 = 0xFFFF_FFFF_FFFF_FFFFu64;
    let mut prev_pseudo0: u64 = 1u64;
    let mut prev_pseudo1: u64 = 0u64;
    if !is_first {
        let bs_before = unsafe count_preceding_backslashes(p, lo);
        prev_esc = (bs_before & 1) as u64;
        let b_prev = unsafe *(p + lo - 1);
        let prev_unesc_quote = b_prev == b'"' && (unsafe count_preceding_backslashes(p, lo - 1) & 1) == 0;
        prev_pseudo0 = if prev_unesc_quote || is_op_or_ws_byte(b_prev) {
            1u64
        } else {
            0u64
        };
    }

    let mut ctrl0: u64 = 0u64;
    let mut ctrl1: u64 = 0u64;
    let mut saw_bs = false;
    let mut cnt0: usize = 0;
    let mut cnt1: usize = 0;

    let m0_ptr = out.masks0.as_mut_ptr();
    let m1_ptr = if is_first {
        m0_ptr
    } else {
        out.masks1.as_mut_ptr()
    };

    for b in 0..num_blocks {
        let i = lo + b * 64;
        let v0 = unsafe load_unaligned::<u8, 16>(p + i);
        let v1 = unsafe load_unaligned::<u8, 16>(p + i + 16);
        let v2 = unsafe load_unaligned::<u8, 16>(p + i + 32);
        let v3 = unsafe load_unaligned::<u8, 16>(p + i + 48);

        let m = classify_block64_16(v0, v1, v2, v3);
        let rem = hi - i;
        let valid_mask: u64 = if rem >= 64 {
            0xFFFF_FFFF_FFFF_FFFFu64
        } else {
            (1u64 << rem as u64) - 1u64
        };

        let escaped = compute_escaped(m.bs & valid_mask, &mut prev_esc);
        let unescaped_quotes = m.quotes & valid_mask & ~escaped;
        let in_str_raw = prefix_xor_pclmul(unescaped_quotes);

        let s0 = step_block_masks(
            m,
            valid_mask,
            in_str_raw,
            unescaped_quotes,
            &mut prev_in_str0,
            &mut prev_pseudo0,
            &mut ctrl0,
            &mut saw_bs,
        );
        unsafe *(m0_ptr + b) = s0;
        cnt0 += s0.count_ones();

        if !is_first {
            let s1 = step_block_masks(
                m,
                valid_mask,
                in_str_raw,
                unescaped_quotes,
                &mut prev_in_str1,
                &mut prev_pseudo1,
                &mut ctrl1,
                &mut saw_bs,
            );
            unsafe *(m1_ptr + b) = s1;
            cnt1 += s1.count_ones();
        }
    }

    out.count0 = cnt0;
    out.count1 = cnt1;
    out.flip = prev_in_str0;
    out.ctrl_err0 = ctrl0 != 0u64;
    out.ctrl_err1 = ctrl1 != 0u64;
    out.saw_bs = saw_bs;
    if check_utf8 {
        let u_start = unsafe utf8_boundary(p, lo, total_len);
        let u_end = unsafe utf8_boundary(p, hi, total_len);
        out.utf8_ok = utf8::validate_utf8(unsafe Slice::<u8> { ptr: p + u_start, len: u_end - u_start });
    } else {
        out.utf8_ok = true;
    }
}

static mut SPEC_CHUNK_DISPATCH: detect::Dispatch = detect::Dispatch::new();

@arch(aarch64)
fn select_spec_chunk_kernel() SpecChunkKernel {
    return unsafe detect::dispatch(
        &mut SPEC_CHUNK_DISPATCH,
        [(cpu::Feature::Pmull, scan_chunk_spec_aarch64_pmull as SpecChunkKernel)],
        scan_chunk_spec_portable as SpecChunkKernel,
    );
}

@arch(x86_64)
fn select_spec_chunk_kernel() SpecChunkKernel {
    if detect::has_level(cpu::Level::V3Plus) {
        return unsafe scan_chunk_spec_x86_avx2;
    }
    return scan_chunk_spec_portable;
}

@arch(wasm32)
fn select_spec_chunk_kernel() SpecChunkKernel {
    return scan_chunk_spec_portable;
}

/// Dispatch-accelerated speculative 2-state Stage 1 scan over a 64-byte-aligned chunk `[lo, hi)`
/// inside a padded buffer of logical length `total_len`.
pub unsafe fn scan_chunk_speculative(
    p: *const u8,
    total_len: usize,
    lo: usize,
    hi: usize,
    is_first: bool,
    check_utf8: bool,
    out: &mut SpecChunkResult,
) {
    let k = select_spec_chunk_kernel();
    k(p, total_len, lo, hi, is_first, check_utf8, out);
}

/// Summary metadata returned by [`scan_chunk_speculative_raw`] without owning mask vectors.
@derive(Copy)
pub struct SpecChunkSummary {
    pub count0: usize,
    pub count1: usize,
    pub flip: u64,
    pub ctrl_err0: bool,
    pub ctrl_err1: bool,
    pub saw_bs: bool,
    pub utf8_ok: bool,
}

extend SpecChunkSummary {
    pub const fn empty() SpecChunkSummary {
        return SpecChunkSummary {
            count0: 0,
            count1: 0,
            flip: 0u64,
            ctrl_err0: false,
            ctrl_err1: false,
            saw_bs: false,
            utf8_ok: true,
        };
    }
}

type SpecChunkRawKernel = fn(*const u8, usize, usize, usize, bool, bool, *mut u64, *mut u64) SpecChunkSummary;

// Branchless dual-state step when `bs == 0`, `ws == 0`, `ctrl == 0`, `prev_esc == 0`.
// Uses `in_str1 == ~in_str0` to share `op | quotes` and avoid a second `prev_in_str` register.
@arch(aarch64)
@always_inline
const fn step_block_fast_clean_dual(
    op_raw: u64,
    in_string_raw: u64,
    quotes: u64,
    prev_in_str0: &mut u64,
    prev_pseudo0: &mut u64,
    prev_pseudo1: &mut u64,
) (u64, u64) {
    let in_str0 = in_string_raw ^ *prev_in_str0;
    *prev_in_str0 = (in_str0 as i64 >> 63) as u64;
    let not_in_str0 = ~in_str0;
    let op_or_q = op_raw | quotes;
    let not_op_or_q = ~op_or_q;

    let op0 = op_raw & not_in_str0;
    let open0 = quotes & in_str0;
    let pseudo0 = op_or_q & not_in_str0;
    let follows0 = pseudo0 << 1u64 | *prev_pseudo0;
    *prev_pseudo0 = pseudo0 >> 63u64;
    let s0 = op0 | open0 | not_op_or_q & not_in_str0 & follows0;

    let op1 = op_raw & in_str0;
    let open1 = quotes & not_in_str0;
    let pseudo1 = op_or_q & in_str0;
    let follows1 = pseudo1 << 1u64 | *prev_pseudo1;
    *prev_pseudo1 = pseudo1 >> 63u64;
    let s1 = op1 | open1 | not_op_or_q & in_str0 & follows1;

    return s0, s1;
}

@arch(aarch64)
@target_feature([cpu::Feature::Pmull])
@noinline
unsafe fn scan_chunk_spec_aarch64_dual_leaf(
    p: *const u8,
    lo: usize,
    hi: usize,
    num_blocks: usize,
    m0_ptr: *mut u64,
    m1_ptr: *mut u64,
    st: &mut SpecA64State,
) {
    let lo_lut = Simd::<u8, 16>::from_array(LUT_LO_A64);
    let hi_lut = Simd::<u8, 16>::from_array(LUT_HI_A64);
    let bit_mask = Simd::<u8, 16>::from_array(NEON_BIT_MASK);
    let neg4 = Simd::<i8, 16>::splat(-4i8);
    let q_v = Simd::<u8, 16>::splat(b'"');
    let mask_lo = Simd::<u8, 16>::splat(0x0Fu8);
    let op_bits = Simd::<u8, 16>::splat(0x1Cu8);
    let rare_bits = Simd::<u8, 16>::splat(0xC3u8);
    let ws_bits = Simd::<u8, 16>::splat(0x03u8);
    let bs_bits = Simd::<u8, 16>::splat(0x40u8);
    let ctrl_bits = Simd::<u8, 16>::splat(0x80u8);

    let mut prev_esc = st.prev_esc;
    let mut prev_in_str0 = st.prev_in_str0;
    let mut prev_pseudo0 = st.prev_pseudo0;
    let mut prev_pseudo1 = st.prev_pseudo1;
    let mut ctrl0 = st.ctrl0;
    let mut ctrl1 = st.ctrl1;
    let mut saw_bs = st.saw_bs;
    let mut cnt0 = st.cnt0;
    let mut cnt1 = st.cnt1;
    let mut non_ascii = Simd::<u8, 16>::splat(0u8);

    let full_blocks = hi.wrapping_sub(lo) >> 6;
    let mut b: usize = 0;
    let mut cur = p + lo;
    let mut m0 = m0_ptr;
    let mut m1 = m1_ptr;
    while b.wrapping_add(2) <= full_blocks {
        let v0 = load_unaligned::<u8, 16>(cur);
        let v1 = load_unaligned::<u8, 16>(cur + 16);
        let v2 = load_unaligned::<u8, 16>(cur + 32);
        let v3 = load_unaligned::<u8, 16>(cur + 48);

        non_ascii = non_ascii | (v0 | v1 | (v2 | v3));

        let quotes0 = neon_movemask_bulk(
            a64::eq_u8(v0, q_v) & bit_mask,
            a64::eq_u8(v1, q_v) & bit_mask,
            a64::eq_u8(v2, q_v) & bit_mask,
            a64::eq_u8(v3, q_v) & bit_mask,
        );

        let c0 = simd::swizzle_or_zero(lo_lut, v0 & mask_lo) & simd::swizzle_or_zero(hi_lut, a64::shl_u8(v0, neg4));
        let c1 = simd::swizzle_or_zero(lo_lut, v1 & mask_lo) & simd::swizzle_or_zero(hi_lut, a64::shl_u8(v1, neg4));
        let c2 = simd::swizzle_or_zero(lo_lut, v2 & mask_lo) & simd::swizzle_or_zero(hi_lut, a64::shl_u8(v2, neg4));
        let c3 = simd::swizzle_or_zero(lo_lut, v3 & mask_lo) & simd::swizzle_or_zero(hi_lut, a64::shl_u8(v3, neg4));

        let op0 = neon_movemask_bulk(
            a64::tst_u8(c0, op_bits) & bit_mask,
            a64::tst_u8(c1, op_bits) & bit_mask,
            a64::tst_u8(c2, op_bits) & bit_mask,
            a64::tst_u8(c3, op_bits) & bit_mask,
        );
        let c_or0 = c0 | c1 | (c2 | c3);
        let s0_a: u64;
        let s1_a: u64;
        if likely(a64::max_u8(c_or0 & rare_bits) == 0u8 && prev_esc == 0u64) {
            let in_str_raw0 = prefix_xor_portable(quotes0);
            let (ra, rb) = step_block_fast_clean_dual(
                op0,
                in_str_raw0,
                quotes0,
                &mut prev_in_str0,
                &mut prev_pseudo0,
                &mut prev_pseudo1,
            );
            s0_a = ra;
            s1_a = rb;
        } else {
            let bs0 = if a64::max_u8(c_or0 & bs_bits) != 0u8 {
                neon_movemask_bulk(
                    a64::tst_u8(c0, bs_bits) & bit_mask,
                    a64::tst_u8(c1, bs_bits) & bit_mask,
                    a64::tst_u8(c2, bs_bits) & bit_mask,
                    a64::tst_u8(c3, bs_bits) & bit_mask,
                )
            } else {
                0u64
            };
            let ws0 = if a64::max_u8(c_or0 & ws_bits) != 0u8 {
                neon_movemask_bulk(
                    a64::tst_u8(c0, ws_bits) & bit_mask,
                    a64::tst_u8(c1, ws_bits) & bit_mask,
                    a64::tst_u8(c2, ws_bits) & bit_mask,
                    a64::tst_u8(c3, ws_bits) & bit_mask,
                )
            } else {
                0u64
            };
            let ctrl_a = if a64::max_u8(c_or0 & ctrl_bits) != 0u8 {
                neon_movemask_bulk(
                    a64::tst_u8(c0, ctrl_bits) & bit_mask,
                    a64::tst_u8(c1, ctrl_bits) & bit_mask,
                    a64::tst_u8(c2, ctrl_bits) & bit_mask,
                    a64::tst_u8(c3, ctrl_bits) & bit_mask,
                )
            } else {
                0u64
            };
            let uq0 = if bs0 == 0u64 && prev_esc == 0u64 {
                quotes0
            } else {
                let escaped0 = compute_escaped(bs0, &mut prev_esc);
                quotes0 & ~escaped0
            };
            let in_str_raw0 = prefix_xor_portable(uq0);
            let mut prev_in_str1 = ~prev_in_str0;
            s0_a = step_block_masks_full(
                bs0,
                op0,
                ws0,
                ctrl_a,
                in_str_raw0,
                uq0,
                &mut prev_in_str0,
                &mut prev_pseudo0,
                &mut ctrl0,
                &mut saw_bs,
            );
            s1_a = step_block_masks_full(
                bs0,
                op0,
                ws0,
                ctrl_a,
                in_str_raw0,
                uq0,
                &mut prev_in_str1,
                &mut prev_pseudo1,
                &mut ctrl1,
                &mut saw_bs,
            );
        }

        let v4 = load_unaligned::<u8, 16>(cur + 64);
        let v5 = load_unaligned::<u8, 16>(cur + 80);
        let v6 = load_unaligned::<u8, 16>(cur + 96);
        let v7 = load_unaligned::<u8, 16>(cur + 112);

        non_ascii = non_ascii | (v4 | v5 | (v6 | v7));

        let quotes1 = neon_movemask_bulk(
            a64::eq_u8(v4, q_v) & bit_mask,
            a64::eq_u8(v5, q_v) & bit_mask,
            a64::eq_u8(v6, q_v) & bit_mask,
            a64::eq_u8(v7, q_v) & bit_mask,
        );

        let c4 = simd::swizzle_or_zero(lo_lut, v4 & mask_lo) & simd::swizzle_or_zero(hi_lut, a64::shl_u8(v4, neg4));
        let c5 = simd::swizzle_or_zero(lo_lut, v5 & mask_lo) & simd::swizzle_or_zero(hi_lut, a64::shl_u8(v5, neg4));
        let c6 = simd::swizzle_or_zero(lo_lut, v6 & mask_lo) & simd::swizzle_or_zero(hi_lut, a64::shl_u8(v6, neg4));
        let c7 = simd::swizzle_or_zero(lo_lut, v7 & mask_lo) & simd::swizzle_or_zero(hi_lut, a64::shl_u8(v7, neg4));

        let op1 = neon_movemask_bulk(
            a64::tst_u8(c4, op_bits) & bit_mask,
            a64::tst_u8(c5, op_bits) & bit_mask,
            a64::tst_u8(c6, op_bits) & bit_mask,
            a64::tst_u8(c7, op_bits) & bit_mask,
        );
        let c_or1 = c4 | c5 | (c6 | c7);
        let s0_b: u64;
        let s1_b: u64;
        if likely(a64::max_u8(c_or1 & rare_bits) == 0u8 && prev_esc == 0u64) {
            let in_str_raw1 = prefix_xor_portable(quotes1);
            let (ra, rb) = step_block_fast_clean_dual(
                op1,
                in_str_raw1,
                quotes1,
                &mut prev_in_str0,
                &mut prev_pseudo0,
                &mut prev_pseudo1,
            );
            s0_b = ra;
            s1_b = rb;
        } else {
            let bs1 = if a64::max_u8(c_or1 & bs_bits) != 0u8 {
                neon_movemask_bulk(
                    a64::tst_u8(c4, bs_bits) & bit_mask,
                    a64::tst_u8(c5, bs_bits) & bit_mask,
                    a64::tst_u8(c6, bs_bits) & bit_mask,
                    a64::tst_u8(c7, bs_bits) & bit_mask,
                )
            } else {
                0u64
            };
            let ws1 = if a64::max_u8(c_or1 & ws_bits) != 0u8 {
                neon_movemask_bulk(
                    a64::tst_u8(c4, ws_bits) & bit_mask,
                    a64::tst_u8(c5, ws_bits) & bit_mask,
                    a64::tst_u8(c6, ws_bits) & bit_mask,
                    a64::tst_u8(c7, ws_bits) & bit_mask,
                )
            } else {
                0u64
            };
            let ctrl_b = if a64::max_u8(c_or1 & ctrl_bits) != 0u8 {
                neon_movemask_bulk(
                    a64::tst_u8(c4, ctrl_bits) & bit_mask,
                    a64::tst_u8(c5, ctrl_bits) & bit_mask,
                    a64::tst_u8(c6, ctrl_bits) & bit_mask,
                    a64::tst_u8(c7, ctrl_bits) & bit_mask,
                )
            } else {
                0u64
            };
            let uq1 = if bs1 == 0u64 && prev_esc == 0u64 {
                quotes1
            } else {
                let escaped1 = compute_escaped(bs1, &mut prev_esc);
                quotes1 & ~escaped1
            };
            let in_str_raw1 = prefix_xor_portable(uq1);
            let mut prev_in_str1 = ~prev_in_str0;
            s0_b = step_block_masks_full(
                bs1,
                op1,
                ws1,
                ctrl_b,
                in_str_raw1,
                uq1,
                &mut prev_in_str0,
                &mut prev_pseudo0,
                &mut ctrl0,
                &mut saw_bs,
            );
            s1_b = step_block_masks_full(
                bs1,
                op1,
                ws1,
                ctrl_b,
                in_str_raw1,
                uq1,
                &mut prev_in_str1,
                &mut prev_pseudo1,
                &mut ctrl1,
                &mut saw_bs,
            );
        }

        *m0 = s0_a;
        *(m0 + 1) = s0_b;
        *m1 = s1_a;
        *(m1 + 1) = s1_b;
        cnt0 = cnt0.wrapping_add(s0_a.count_ones()).wrapping_add(s0_b.count_ones());
        cnt1 = cnt1.wrapping_add(s1_a.count_ones()).wrapping_add(s1_b.count_ones());

        cur = cur + 128;
        m0 = m0 + 2;
        m1 = m1 + 2;
        b = b.wrapping_add(2);
    }

    let mut prev_in_str1 = ~prev_in_str0;
    while b < num_blocks {
        let i = lo.wrapping_add(b << 6);
        let v0 = load_unaligned::<u8, 16>(p + i);
        let v1 = load_unaligned::<u8, 16>(p + i + 16);
        let v2 = load_unaligned::<u8, 16>(p + i + 32);
        let v3 = load_unaligned::<u8, 16>(p + i + 48);

        non_ascii = non_ascii | (v0 | v1 | (v2 | v3));

        let quotes = neon_movemask_bulk(
            a64::eq_u8(v0, q_v) & bit_mask,
            a64::eq_u8(v1, q_v) & bit_mask,
            a64::eq_u8(v2, q_v) & bit_mask,
            a64::eq_u8(v3, q_v) & bit_mask,
        );

        let c0 = simd::swizzle_or_zero(lo_lut, v0 & mask_lo) & simd::swizzle_or_zero(hi_lut, a64::shl_u8(v0, neg4));
        let c1 = simd::swizzle_or_zero(lo_lut, v1 & mask_lo) & simd::swizzle_or_zero(hi_lut, a64::shl_u8(v1, neg4));
        let c2 = simd::swizzle_or_zero(lo_lut, v2 & mask_lo) & simd::swizzle_or_zero(hi_lut, a64::shl_u8(v2, neg4));
        let c3 = simd::swizzle_or_zero(lo_lut, v3 & mask_lo) & simd::swizzle_or_zero(hi_lut, a64::shl_u8(v3, neg4));

        let op = neon_movemask_bulk(
            a64::tst_u8(c0, op_bits) & bit_mask,
            a64::tst_u8(c1, op_bits) & bit_mask,
            a64::tst_u8(c2, op_bits) & bit_mask,
            a64::tst_u8(c3, op_bits) & bit_mask,
        );
        let bs = neon_movemask_bulk(
            a64::tst_u8(c0, bs_bits) & bit_mask,
            a64::tst_u8(c1, bs_bits) & bit_mask,
            a64::tst_u8(c2, bs_bits) & bit_mask,
            a64::tst_u8(c3, bs_bits) & bit_mask,
        );
        let ws = neon_movemask_bulk(
            a64::tst_u8(c0, ws_bits) & bit_mask,
            a64::tst_u8(c1, ws_bits) & bit_mask,
            a64::tst_u8(c2, ws_bits) & bit_mask,
            a64::tst_u8(c3, ws_bits) & bit_mask,
        );
        let ctrl = neon_movemask_bulk(
            a64::tst_u8(c0, ctrl_bits) & bit_mask,
            a64::tst_u8(c1, ctrl_bits) & bit_mask,
            a64::tst_u8(c2, ctrl_bits) & bit_mask,
            a64::tst_u8(c3, ctrl_bits) & bit_mask,
        );

        let m = BlockMasks { bs: bs, quotes: quotes, op: op, ws: ws, ctrl: ctrl };
        let rem = hi.wrapping_sub(i);
        let valid_mask: u64 = if likely(rem >= 64) {
            0xFFFF_FFFF_FFFF_FFFFu64
        } else {
            (1u64 << rem as u64) - 1u64
        };

        let unescaped_quotes = if likely(bs == 0u64 && prev_esc == 0u64) {
            quotes & valid_mask
        } else {
            let escaped = compute_escaped(bs & valid_mask, &mut prev_esc);
            quotes & valid_mask & ~escaped
        };
        let in_str_raw = prefix_xor_portable(unescaped_quotes);

        let s0 = step_block_masks(
            m,
            valid_mask,
            in_str_raw,
            unescaped_quotes,
            &mut prev_in_str0,
            &mut prev_pseudo0,
            &mut ctrl0,
            &mut saw_bs,
        );
        *(m0_ptr + b) = s0;
        cnt0 = cnt0.wrapping_add(s0.count_ones());

        let s1 = step_block_masks(
            m,
            valid_mask,
            in_str_raw,
            unescaped_quotes,
            &mut prev_in_str1,
            &mut prev_pseudo1,
            &mut ctrl1,
            &mut saw_bs,
        );
        *(m1_ptr + b) = s1;
        cnt1 = cnt1.wrapping_add(s1.count_ones());
        b = b.wrapping_add(1);
    }

    st.prev_esc = prev_esc;
    st.prev_in_str0 = prev_in_str0;
    st.prev_in_str1 = prev_in_str1;
    st.prev_pseudo0 = prev_pseudo0;
    st.prev_pseudo1 = prev_pseudo1;
    st.ctrl0 = ctrl0;
    st.ctrl1 = ctrl1;
    st.cnt0 = cnt0;
    st.cnt1 = cnt1;
    st.saw_bs = saw_bs;
    st.has_non_ascii = a64::max_u8(non_ascii) >= 0x80u8;
}

fn scan_chunk_spec_raw_portable(
    p: *const u8,
    total_len: usize,
    lo: usize,
    hi: usize,
    is_first: bool,
    check_utf8: bool,
    m0_ptr: *mut u64,
    m1_ptr: *mut u64,
) SpecChunkSummary {
    let num_blocks = (hi - lo + 63) / 64;
    let mut prev_esc: u64 = 0u64;
    let mut prev_in_str0: u64 = 0u64;
    let mut prev_in_str1: u64 = 0xFFFF_FFFF_FFFF_FFFFu64;
    let mut prev_pseudo0: u64 = 1u64;
    let mut prev_pseudo1: u64 = 0u64;
    if !is_first {
        let bs_before = unsafe count_preceding_backslashes(p, lo);
        prev_esc = (bs_before & 1) as u64;
        let b_prev = unsafe *(p + lo - 1);
        let prev_unesc_quote = b_prev == b'"' && (unsafe count_preceding_backslashes(p, lo - 1) & 1) == 0;
        prev_pseudo0 = if prev_unesc_quote || is_op_or_ws_byte(b_prev) {
            1u64
        } else {
            0u64
        };
    }

    let mut ctrl0: u64 = 0u64;
    let mut ctrl1: u64 = 0u64;
    let mut saw_bs = false;
    let mut cnt0: usize = 0;
    let mut cnt1: usize = 0;

    for b in 0..num_blocks {
        let i = lo + b * 64;
        let v0 = unsafe load_unaligned::<u8, 16>(p + i);
        let v1 = unsafe load_unaligned::<u8, 16>(p + i + 16);
        let v2 = unsafe load_unaligned::<u8, 16>(p + i + 32);
        let v3 = unsafe load_unaligned::<u8, 16>(p + i + 48);

        let m = classify_block64_16(v0, v1, v2, v3);
        let rem = hi - i;
        let valid_mask: u64 = if rem >= 64 {
            0xFFFF_FFFF_FFFF_FFFFu64
        } else {
            (1u64 << rem as u64) - 1u64
        };

        let escaped = compute_escaped(m.bs & valid_mask, &mut prev_esc);
        let unescaped_quotes = m.quotes & valid_mask & ~escaped;
        let in_str_raw = prefix_xor_portable(unescaped_quotes);

        let s0 = step_block_masks(
            m,
            valid_mask,
            in_str_raw,
            unescaped_quotes,
            &mut prev_in_str0,
            &mut prev_pseudo0,
            &mut ctrl0,
            &mut saw_bs,
        );
        unsafe *(m0_ptr + b) = s0;
        cnt0 += s0.count_ones();

        if !is_first {
            let s1 = step_block_masks(
                m,
                valid_mask,
                in_str_raw,
                unescaped_quotes,
                &mut prev_in_str1,
                &mut prev_pseudo1,
                &mut ctrl1,
                &mut saw_bs,
            );
            unsafe *(m1_ptr + b) = s1;
            cnt1 += s1.count_ones();
        }
    }

    let utf8_ok = if check_utf8 {
        let u_start = unsafe utf8_boundary(p, lo, total_len);
        let u_end = unsafe utf8_boundary(p, hi, total_len);
        utf8::validate_utf8(unsafe Slice::<u8> { ptr: p + u_start, len: u_end - u_start })
    } else {
        true
    };
    return SpecChunkSummary {
        count0: cnt0,
        count1: cnt1,
        flip: prev_in_str0,
        ctrl_err0: ctrl0 != 0u64,
        ctrl_err1: ctrl1 != 0u64,
        saw_bs: saw_bs,
        utf8_ok: utf8_ok,
    };
}

@arch(aarch64)
@target_feature([cpu::Feature::Pmull])
fn scan_chunk_spec_raw_aarch64_pmull(
    p: *const u8,
    total_len: usize,
    lo: usize,
    hi: usize,
    is_first: bool,
    check_utf8: bool,
    m0_ptr: *mut u64,
    m1_ptr: *mut u64,
) SpecChunkSummary {
    let num_blocks = (hi - lo + 63) / 64;
    let mut st = SpecA64State {
        prev_esc: 0u64,
        prev_in_str0: 0u64,
        prev_in_str1: 0xFFFF_FFFF_FFFF_FFFFu64,
        prev_pseudo0: 1u64,
        prev_pseudo1: 0u64,
        ctrl0: 0u64,
        ctrl1: 0u64,
        cnt0: 0,
        cnt1: 0,
        saw_bs: false,
        has_non_ascii: false,
    };
    if is_first {
        unsafe scan_chunk_spec_aarch64_leaf(p, lo, hi, num_blocks, true, m0_ptr, m0_ptr, &mut st);
    } else {
        let bs_before = unsafe count_preceding_backslashes(p, lo);
        st.prev_esc = (bs_before & 1) as u64;
        let b_prev = unsafe *(p + lo - 1);
        let prev_unesc_quote = b_prev == b'"' && (unsafe count_preceding_backslashes(p, lo - 1) & 1) == 0;
        st.prev_pseudo0 = if prev_unesc_quote || is_op_or_ws_byte(b_prev) {
            1u64
        } else {
            0u64
        };
        unsafe scan_chunk_spec_aarch64_dual_leaf(p, lo, hi, num_blocks, m0_ptr, m1_ptr, &mut st);
    }

    let utf8_ok = if check_utf8 && unlikely(st.has_non_ascii) {
        let u_start = unsafe utf8_boundary(p, lo, total_len);
        let u_end = unsafe utf8_boundary(p, hi, total_len);
        utf8::validate_utf8(unsafe Slice::<u8> { ptr: p + u_start, len: u_end - u_start })
    } else {
        true
    };
    return SpecChunkSummary {
        count0: st.cnt0,
        count1: st.cnt1,
        flip: st.prev_in_str0,
        ctrl_err0: st.ctrl0 != 0u64,
        ctrl_err1: st.ctrl1 != 0u64,
        saw_bs: st.saw_bs,
        utf8_ok: utf8_ok,
    };
}

@arch(x86_64)
@target_feature(cpu::X86_64_V3_PLUS)
fn scan_chunk_spec_raw_x86_avx2(
    p: *const u8,
    total_len: usize,
    lo: usize,
    hi: usize,
    is_first: bool,
    check_utf8: bool,
    m0_ptr: *mut u64,
    m1_ptr: *mut u64,
) SpecChunkSummary {
    let num_blocks = (hi - lo + 63) / 64;
    let mut prev_esc: u64 = 0u64;
    let mut prev_in_str0: u64 = 0u64;
    let mut prev_in_str1: u64 = 0xFFFF_FFFF_FFFF_FFFFu64;
    let mut prev_pseudo0: u64 = 1u64;
    let mut prev_pseudo1: u64 = 0u64;
    if !is_first {
        let bs_before = unsafe count_preceding_backslashes(p, lo);
        prev_esc = (bs_before & 1) as u64;
        let b_prev = unsafe *(p + lo - 1);
        let prev_unesc_quote = b_prev == b'"' && (unsafe count_preceding_backslashes(p, lo - 1) & 1) == 0;
        prev_pseudo0 = if prev_unesc_quote || is_op_or_ws_byte(b_prev) {
            1u64
        } else {
            0u64
        };
    }

    let mut ctrl0: u64 = 0u64;
    let mut ctrl1: u64 = 0u64;
    let mut saw_bs = false;
    let mut cnt0: usize = 0;
    let mut cnt1: usize = 0;

    for b in 0..num_blocks {
        let i = lo + b * 64;
        let v0 = unsafe load_unaligned::<u8, 16>(p + i);
        let v1 = unsafe load_unaligned::<u8, 16>(p + i + 16);
        let v2 = unsafe load_unaligned::<u8, 16>(p + i + 32);
        let v3 = unsafe load_unaligned::<u8, 16>(p + i + 48);

        let m = classify_block64_16(v0, v1, v2, v3);
        let rem = hi - i;
        let valid_mask: u64 = if rem >= 64 {
            0xFFFF_FFFF_FFFF_FFFFu64
        } else {
            (1u64 << rem as u64) - 1u64
        };

        let escaped = compute_escaped(m.bs & valid_mask, &mut prev_esc);
        let unescaped_quotes = m.quotes & valid_mask & ~escaped;
        let in_str_raw = prefix_xor_pclmul(unescaped_quotes);

        let s0 = step_block_masks(
            m,
            valid_mask,
            in_str_raw,
            unescaped_quotes,
            &mut prev_in_str0,
            &mut prev_pseudo0,
            &mut ctrl0,
            &mut saw_bs,
        );
        unsafe *(m0_ptr + b) = s0;
        cnt0 += s0.count_ones();

        if !is_first {
            let s1 = step_block_masks(
                m,
                valid_mask,
                in_str_raw,
                unescaped_quotes,
                &mut prev_in_str1,
                &mut prev_pseudo1,
                &mut ctrl1,
                &mut saw_bs,
            );
            unsafe *(m1_ptr + b) = s1;
            cnt1 += s1.count_ones();
        }
    }

    let utf8_ok = if check_utf8 {
        let u_start = unsafe utf8_boundary(p, lo, total_len);
        let u_end = unsafe utf8_boundary(p, hi, total_len);
        utf8::validate_utf8(unsafe Slice::<u8> { ptr: p + u_start, len: u_end - u_start })
    } else {
        true
    };
    return SpecChunkSummary {
        count0: cnt0,
        count1: cnt1,
        flip: prev_in_str0,
        ctrl_err0: ctrl0 != 0u64,
        ctrl_err1: ctrl1 != 0u64,
        saw_bs: saw_bs,
        utf8_ok: utf8_ok,
    };
}

static mut SPEC_CHUNK_RAW_DISPATCH: detect::Dispatch = detect::Dispatch::new();

@arch(aarch64)
fn select_spec_chunk_raw_kernel() SpecChunkRawKernel {
    return unsafe detect::dispatch(
        &mut SPEC_CHUNK_RAW_DISPATCH,
        [(cpu::Feature::Pmull, scan_chunk_spec_raw_aarch64_pmull as SpecChunkRawKernel)],
        scan_chunk_spec_raw_portable as SpecChunkRawKernel,
    );
}

@arch(x86_64)
fn select_spec_chunk_raw_kernel() SpecChunkRawKernel {
    if detect::has_level(cpu::Level::V3Plus) {
        return unsafe scan_chunk_spec_raw_x86_avx2;
    }
    return scan_chunk_spec_raw_portable;
}

@arch(wasm32)
fn select_spec_chunk_raw_kernel() SpecChunkRawKernel {
    return scan_chunk_spec_raw_portable;
}

/// Zero-allocation speculative 2-state Stage 1 scan writing block masks directly into caller-owned
/// disjoint buffers `m0_ptr[0..num_blocks]` and (when `!is_first`) `m1_ptr[0..num_blocks]`.
pub unsafe fn scan_chunk_speculative_raw(
    p: *const u8,
    total_len: usize,
    lo: usize,
    hi: usize,
    is_first: bool,
    check_utf8: bool,
    m0_ptr: *mut u64,
    m1_ptr: *mut u64,
) SpecChunkSummary {
    let k = select_spec_chunk_raw_kernel();
    return k(p, total_len, lo, hi, is_first, check_utf8, m0_ptr, m1_ptr);
}

// Pure-leaf NEON LUT bit-extraction kernel for parallel Stage 1 Pass 2 scatter.
// Uses branchless NEON LUT extraction on all safe interior blocks (whenever >= 72 output entries
// remain within this chunk's disjoint slice `[out_start, out_start + chunk_tokens)`), then falls
// back to exact `extract_bits_64` on the final <= 2 blocks so disjoint worker slices never race.
@arch(aarch64)
@target_feature([cpu::Feature::Neon])
@noinline
unsafe fn extract_masks_chunk_aarch64_leaf(
    masks_ptr: *const u64,
    nblocks: usize,
    base_lo: usize,
    dst: *mut u32,
    out_start: usize,
    chunk_tokens: usize,
) {
    let lut: *const u32 = &BIT_LUT_U32X4[0];
    let mut out = dst + out_start;
    let mut b: usize = 0;
    let mut base = base_lo as u32;
    if likely(chunk_tokens >= 72) {
        let safe_end = out + chunk_tokens.wrapping_sub(72);
        while b < nblocks && out <= safe_end {
            let bits = *(masks_ptr + b);
            if likely(bits != 0u64) {
                out = extract_bits_64_lut_ptr(out, base, bits, lut);
            }
            base = base.wrapping_add(64u32);
            b = b.wrapping_add(1);
        }
    }
    let mut cursor = (out as usize).wrapping_sub(dst as usize) >> 2;
    while b < nblocks {
        let bits = *(masks_ptr + b);
        if bits != 0u64 {
            cursor = extract_bits_64(dst, cursor, base, bits);
        }
        base = base.wrapping_add(64u32);
        b = b.wrapping_add(1);
    }
}

/// Extract structural `u32` byte offsets from `masks_ptr[0..nblocks]` strictly into the disjoint
/// slice `dst[out_start .. out_start + chunk_tokens]` (never writing outside that range).
@arch(aarch64)
pub unsafe fn extract_masks_chunk(
    masks_ptr: *const u64,
    nblocks: usize,
    base_lo: usize,
    dst: *mut u32,
    out_start: usize,
    chunk_tokens: usize,
) {
    extract_masks_chunk_aarch64_leaf(masks_ptr, nblocks, base_lo, dst, out_start, chunk_tokens);
}

@arch(x86_64)
pub unsafe fn extract_masks_chunk(
    masks_ptr: *const u64,
    nblocks: usize,
    base_lo: usize,
    dst: *mut u32,
    out_start: usize,
    chunk_tokens: usize,
) {
    let lut: *const u32 = &BIT_LUT_U32X4[0];
    let mut out = dst + out_start;
    let mut b: usize = 0;
    let mut base = base_lo as u32;
    if likely(chunk_tokens >= 72) {
        let safe_end = out + chunk_tokens.wrapping_sub(72);
        while b < nblocks && out <= safe_end {
            let bits = *(masks_ptr + b);
            if likely(bits != 0u64) {
                out = extract_bits_64_lut_ptr_swar(out, base, bits, lut);
            }
            base = base.wrapping_add(64u32);
            b = b.wrapping_add(1);
        }
    }
    let mut cursor = (out as usize).wrapping_sub(dst as usize) >> 2;
    while b < nblocks {
        let bits = *(masks_ptr + b);
        if bits != 0u64 {
            cursor = extract_bits_64(dst, cursor, base, bits);
        }
        base = base.wrapping_add(64u32);
        b = b.wrapping_add(1);
    }
}

@arch(wasm32)
pub unsafe fn extract_masks_chunk(
    masks_ptr: *const u64,
    nblocks: usize,
    base_lo: usize,
    dst: *mut u32,
    out_start: usize,
    chunk_tokens: usize,
) {
    let lut: *const u32 = &BIT_LUT_U32X4[0];
    let mut out = dst + out_start;
    let mut b: usize = 0;
    let mut base = base_lo as u32;
    if likely(chunk_tokens >= 72) {
        let safe_end = out + chunk_tokens.wrapping_sub(72);
        while b < nblocks && out <= safe_end {
            let bits = *(masks_ptr + b);
            if likely(bits != 0u64) {
                out = extract_bits_64_lut_ptr_swar(out, base, bits, lut);
            }
            base = base.wrapping_add(64u32);
            b = b.wrapping_add(1);
        }
    }
    let mut cursor = (out as usize).wrapping_sub(dst as usize) >> 2;
    while b < nblocks {
        let bits = *(masks_ptr + b);
        if bits != 0u64 {
            cursor = extract_bits_64(dst, cursor, base, bits);
        }
        base = base.wrapping_add(64u32);
        b = b.wrapping_add(1);
    }
}
