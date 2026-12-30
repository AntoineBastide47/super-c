// SIMD slice ordering keys, sortedness checks, and 2-lane bitonic sort.
import std::spec::seq as *;

pub(package) const SIMD_POP4: [u8; 16] = [0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4];
pub(package) const SIMD_PERM4_32: [u8; 256] = [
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
pub(package) const SIMD_PERM4_16: [u8; 128] = [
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

pub(package) interface SimdMax: SimdInt + Ord + Copy {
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
    pub(package) spec fn max_spec() i8 {
        return i8::MAX;
    }
    pub const fn max_value() i8 {
        return i8::MAX;
    }
    pub(package) lemma max_is_top(x: i8, m: i8) {}
    pub(package) lemma max_antisym(a: i8, b: i8) {}
}
extend i16 as SimdMax {
    pub(package) spec fn max_spec() i16 {
        return i16::MAX;
    }
    pub const fn max_value() i16 {
        return i16::MAX;
    }
    pub(package) lemma max_is_top(x: i16, m: i16) {}
    pub(package) lemma max_antisym(a: i16, b: i16) {}
}
extend i32 as SimdMax {
    pub(package) spec fn max_spec() i32 {
        return i32::MAX;
    }
    pub const fn max_value() i32 {
        return i32::MAX;
    }
    pub(package) lemma max_is_top(x: i32, m: i32) {}
    pub(package) lemma max_antisym(a: i32, b: i32) {}
}
extend i64 as SimdMax {
    pub(package) spec fn max_spec() i64 {
        return i64::MAX;
    }
    pub const fn max_value() i64 {
        return i64::MAX;
    }
    pub(package) lemma max_is_top(x: i64, m: i64) {}
    pub(package) lemma max_antisym(a: i64, b: i64) {}
}
extend u8 as SimdMax {
    pub(package) spec fn max_spec() u8 {
        return u8::MAX;
    }
    pub const fn max_value() u8 {
        return u8::MAX;
    }
    pub(package) lemma max_is_top(x: u8, m: u8) {}
    pub(package) lemma max_antisym(a: u8, b: u8) {}
}
extend u16 as SimdMax {
    pub(package) spec fn max_spec() u16 {
        return u16::MAX;
    }
    pub const fn max_value() u16 {
        return u16::MAX;
    }
    pub(package) lemma max_is_top(x: u16, m: u16) {}
    pub(package) lemma max_antisym(a: u16, b: u16) {}
}
extend u32 as SimdMax {
    pub(package) spec fn max_spec() u32 {
        return u32::MAX;
    }
    pub const fn max_value() u32 {
        return u32::MAX;
    }
    pub(package) lemma max_is_top(x: u32, m: u32) {}
    pub(package) lemma max_antisym(a: u32, b: u32) {}
}
extend u64 as SimdMax {
    pub(package) spec fn max_spec() u64 {
        return u64::MAX;
    }
    pub const fn max_value() u64 {
        return u64::MAX;
    }
    pub(package) lemma max_is_top(x: u64, m: u64) {}
    pub(package) lemma max_antisym(a: u64, b: u64) {}
}

pub(package) interface SimdOrder<T: SimdElement + Ord + Copy, K: SimdMax, const N: usize>: Copy {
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
pub(package) struct SimdIntOrder<T: Copy, const N: usize> {
    pub(package) max_val: T, // sentinel value padded into partial tail lanes so they sort to the high end
}

extend<T: SimdMax, const N: usize> SimdIntOrder<T, N> as SimdOrder<T, T, N> {
    pub(package) spec fn to_key_spec(x: T) T {
        return x;
    }

    pub(package) spec fn key_max_spec() T {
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

    pub(package) lemma key_lt(self: Self, a: T, b: T, ka: T, kb: T) {}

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
pub(package) struct SimdF32Order {}

extend SimdF32Order as SimdOrder<f32, u32, 4> {
    pub(package) spec fn to_key_spec(x: f32) u32 {
        return simd_f32_key_scalar(x);
    }

    pub(package) spec fn key_max_spec() u32 {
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

    pub(package) lemma key_lt(self: Self, a: f32, b: f32, ka: u32, kb: u32) {}

    lemma key_injective(self: Self, a: f32, b: f32) {
        assert a.to_bits() == b.to_bits() by {};
        assert simd_val_eq(f32::from_bits(a.to_bits()), a) && simd_val_eq(f32::from_bits(b.to_bits()), b) by {};
    }

    lemma key_is_max(self: Self, x: f32, km: u32, kx: u32) {}
}

@derive(Copy)
// Order-preserving `SimdOrder<f64, u64, 2>` mapping IEEE-754 `f64` lanes bijectively to `u64` keys.
pub(package) struct SimdF64Order {}

extend SimdF64Order as SimdOrder<f64, u64, 2> {
    pub(package) spec fn to_key_spec(x: f64) u64 {
        return simd_f64_key_scalar(x);
    }

    pub(package) spec fn key_max_spec() u64 {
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

    pub(package) lemma key_lt(self: Self, a: f64, b: f64, ka: u64, kb: u64) {}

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

pub(package) const fn simd_is_sorted_vec<T: SimdElement + Ord + Copy, K: SimdMax, const N: usize, O: SimdOrder<T, K, N>>(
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
pub(package) const fn simd_is_sorted_mut_vec<
    T: SimdElement + Ord + Copy,
    K: SimdMax,
    const N: usize,
    O: SimdOrder<T, K, N>
>(v: []mut T, lo: usize, hi: usize, ord: O) bool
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

pub(package) spec fn simd_seq<K: SimdElement, const N: usize>(v: Simd<K, N>) Seq<K> {
    return simd_seq_rec(v, N as int);
}

pub(package) lemma simd_seq_props<K: SimdElement, const N: usize>(v: Simd<K, N>)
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

pub(package) spec fn seq_cx_pair<K: Ord>(a: Seq<K>, b: Seq<K>, lo: Seq<K>, hi: Seq<K>) bool {
    return a.len() == b.len() && lo.len() == a.len() && hi.len() == a.len() && forall i in 0..a.len() as int {
        lo[i] == a[i] && hi[i] == b[i] && !K::less(&b[i], &a[i]) || lo[i] == b[i] && hi[i] == a[i] && !K::less(
            &a[i],
            &b[i],
        )
    };
}

pub(package) lemma simd_minmax_cx<K: SimdMax, const N: usize>(
    a: Simd<K, N>,
    b: Simd<K, N>,
    lo: Simd<K, N>,
    hi: Simd<K, N>,
)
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

pub(package) lemma seq_cx_pair_concat<K: Ord>(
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

pub(package) lemma seq_cx_pair_perm<K: Ord>(a: Seq<K>, b: Seq<K>, lo: Seq<K>, hi: Seq<K>)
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

pub(package) spec fn seq_is_rev<K>(r: Seq<K>, s: Seq<K>) bool {
    return r.len() == s.len() && forall i in 0..s.len() as int { r[i] == s[s.len() - 1 - i] };
}

pub(package) lemma seq_is_rev_concat<K>(r1: Seq<K>, r2: Seq<K>, s1: Seq<K>, s2: Seq<K>)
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

pub(package) lemma seq_rev_perm<K>(r: Seq<K>, s: Seq<K>)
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

pub(package) lemma seq_perm_concat<K>(a1: Seq<K>, a2: Seq<K>, b1: Seq<K>, b2: Seq<K>)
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

pub(package) spec fn bit_in<K: Ord>(s: Seq<K>, t: K) bool {
    return s.len() == 0 || !K::less(&s[0], &t);
}

pub(package) spec fn bit_p<K: Ord>(s: Seq<K>, t: K) int {
    if s.len() == 0 {
        return 0;
    }
    return bit_first_ne_rem(s, t, K::less(&s[0], &t), s.len());
}

pub(package) spec fn bit_q<K: Ord>(s: Seq<K>, t: K) int {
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

pub(package) spec fn seq_bitonic_at<K: Ord>(s: Seq<K>, t: K) bool {
    return seq_bitonic_w(s, t, bit_p(s, t), bit_q(s, t), bit_in(s, t));
}

pub(package) lemma seq_bitonic_canon<K: Ord>(s: Seq<K>, t: K, p0: int, q0: int, inner0: bool)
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

pub(package) lemma bitonic_from_sorted_rev<K: Ord>(a: Seq<K>, b: Seq<K>, rb: Seq<K>, t: K)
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

pub(package) lemma bitonic_half_clean<K: Ord>(a: Seq<K>, b: Seq<K>, lo: Seq<K>, hi: Seq<K>, t: K)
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

pub(package) lemma bitonic_half_le_at<K: Ord>(a: Seq<K>, b: Seq<K>, lo: Seq<K>, hi: Seq<K>, idx: int)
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

pub(package) lemma seq_sorted_concat_le<K: Ord>(a: Seq<K>, b: Seq<K>)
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

pub(package) lemma seq_le_across_perms<K: Ord>(a0: Seq<K>, b0: Seq<K>, a1: Seq<K>, b1: Seq<K>)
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

pub(package) lemma seq_sorted_unpad<K: SimdMax>(orig: Seq<K>, padded: Seq<K>, sorted: Seq<K>, max_k: K)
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

pub(package) lemma seq_subrange_replace_perm_sorted<T: Ord>(s0: Seq<T>, s1: Seq<T>, lo: int, hi: int)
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

pub(package) lemma seq_cat2_key_match<T, K: SimdMax, const N: usize, O: SimdOrder<T, K, N>>(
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

pub(package) lemma seq_cat2_pad_match<K>(a: Seq<K>, b: Seq<K>, lim: int, max_k: K)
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

pub(package) lemma seq_cat4_key_match<T, K: SimdMax, const N: usize, O: SimdOrder<T, K, N>>(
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

pub(package) lemma seq_cat4_pad_match<K>(a0: Seq<K>, a1: Seq<K>, a2: Seq<K>, a3: Seq<K>, lim: int, max_k: K)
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

pub(package) lemma simd_sort_finish_padded<
    T: SimdElement + Ord + Copy,
    K: SimdMax,
    const N: usize,
    O: SimdOrder<T, K, N>
>(ord: O, s0: Seq<T>, s1: Seq<T>, lo: int, hi: int, padded: Seq<K>, sorted_k: Seq<K>, max_k: K)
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

pub(package) const fn simd_sort_small_v2<T: SimdElement + Ord + Copy, K: SimdMax, O: SimdOrder<T, K, 2>>(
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
