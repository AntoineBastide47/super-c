// Portable fixed-width SIMD vectors (`Simd<T, N>`) and lane masks (`Mask<N>`).
// `Simd<T, N>` and `Mask<N>` are compiler-backed `Copy` types (`N` a power of two in `2..=64`,
// vector width at most 512 bits). Operations run lane-wise or across lanes via shuffles,
// reductions, and masked memory transfers; `Simd` has no C ABI (pass `[T; N]` across FFI).

/// Fixed-width SIMD vector of `N` lanes of `T`.
///
/// `N` is a power of two in `2..=64` and `sizeof(T) * N <= 64`. `Simd` is `Copy`, aligns to
/// `max(alignof(T), min(sizeof(T) * N, 16))`, and has no C ABI (pass `[T; N]` across FFI).
pub struct Simd<T: SimdElement, const N: usize> {
    lanes: [T; N],
}

/// Fixed-width boolean lane mask of `N` lanes (`N` a power of two in `2..=64`).
///
/// `Mask` is `Copy`; lane `i` maps to bit `i` of [`Mask::to_bits`] with bits `>= N` always zero.
pub struct Mask<const N: usize> {
    bits: u64,
}

/// 128-bit vector of 4 `f32` lanes (`Simd<f32, 4>`).
pub type f32x4 = Simd<f32, 4>;
/// 256-bit vector of 8 `f32` lanes (`Simd<f32, 8>`).
pub type f32x8 = Simd<f32, 8>;
/// 512-bit vector of 16 `f32` lanes (`Simd<f32, 16>`).
pub type f32x16 = Simd<f32, 16>;
/// 128-bit vector of 2 `f64` lanes (`Simd<f64, 2>`).
pub type f64x2 = Simd<f64, 2>;
/// 256-bit vector of 4 `f64` lanes (`Simd<f64, 4>`).
pub type f64x4 = Simd<f64, 4>;
/// 512-bit vector of 8 `f64` lanes (`Simd<f64, 8>`).
pub type f64x8 = Simd<f64, 8>;
/// 128-bit vector of 16 `i8` lanes (`Simd<i8, 16>`).
pub type i8x16 = Simd<i8, 16>;
/// 256-bit vector of 32 `i8` lanes (`Simd<i8, 32>`).
pub type i8x32 = Simd<i8, 32>;
/// 512-bit vector of 64 `i8` lanes (`Simd<i8, 64>`).
pub type i8x64 = Simd<i8, 64>;
/// 128-bit vector of 16 `u8` lanes (`Simd<u8, 16>`).
pub type u8x16 = Simd<u8, 16>;
/// 256-bit vector of 32 `u8` lanes (`Simd<u8, 32>`).
pub type u8x32 = Simd<u8, 32>;
/// 512-bit vector of 64 `u8` lanes (`Simd<u8, 64>`).
pub type u8x64 = Simd<u8, 64>;
/// 128-bit vector of 8 `i16` lanes (`Simd<i16, 8>`).
pub type i16x8 = Simd<i16, 8>;
/// 256-bit vector of 16 `i16` lanes (`Simd<i16, 16>`).
pub type i16x16 = Simd<i16, 16>;
/// 512-bit vector of 32 `i16` lanes (`Simd<i16, 32>`).
pub type i16x32 = Simd<i16, 32>;
/// 128-bit vector of 8 `u16` lanes (`Simd<u16, 8>`).
pub type u16x8 = Simd<u16, 8>;
/// 256-bit vector of 16 `u16` lanes (`Simd<u16, 16>`).
pub type u16x16 = Simd<u16, 16>;
/// 512-bit vector of 32 `u16` lanes (`Simd<u16, 32>`).
pub type u16x32 = Simd<u16, 32>;
/// 128-bit vector of 4 `i32` lanes (`Simd<i32, 4>`).
pub type i32x4 = Simd<i32, 4>;
/// 256-bit vector of 8 `i32` lanes (`Simd<i32, 8>`).
pub type i32x8 = Simd<i32, 8>;
/// 512-bit vector of 16 `i32` lanes (`Simd<i32, 16>`).
pub type i32x16 = Simd<i32, 16>;
/// 128-bit vector of 4 `u32` lanes (`Simd<u32, 4>`).
pub type u32x4 = Simd<u32, 4>;
/// 256-bit vector of 8 `u32` lanes (`Simd<u32, 8>`).
pub type u32x8 = Simd<u32, 8>;
/// 512-bit vector of 16 `u32` lanes (`Simd<u32, 16>`).
pub type u32x16 = Simd<u32, 16>;
/// 128-bit vector of 2 `i64` lanes (`Simd<i64, 2>`).
pub type i64x2 = Simd<i64, 2>;
/// 256-bit vector of 4 `i64` lanes (`Simd<i64, 4>`).
pub type i64x4 = Simd<i64, 4>;
/// 512-bit vector of 8 `i64` lanes (`Simd<i64, 8>`).
pub type i64x8 = Simd<i64, 8>;
/// 128-bit vector of 2 `u64` lanes (`Simd<u64, 2>`).
pub type u64x2 = Simd<u64, 2>;
/// 256-bit vector of 4 `u64` lanes (`Simd<u64, 4>`).
pub type u64x4 = Simd<u64, 4>;
/// 512-bit vector of 8 `u64` lanes (`Simd<u64, 8>`).
pub type u64x8 = Simd<u64, 8>;
/// 2-lane boolean SIMD mask (`Mask<2>`).
pub type mask2 = Mask<2>;
/// 4-lane boolean SIMD mask (`Mask<4>`).
pub type mask4 = Mask<4>;
/// 8-lane boolean SIMD mask (`Mask<8>`).
pub type mask8 = Mask<8>;
/// 16-lane boolean SIMD mask (`Mask<16>`).
pub type mask16 = Mask<16>;
/// 32-lane boolean SIMD mask (`Mask<32>`).
pub type mask32 = Mask<32>;
/// 64-lane boolean SIMD mask (`Mask<64>`).
pub type mask64 = Mask<64>;

spec fn simd_lane<T: SimdElement, const N: usize>(v: Simd<T, N>, i: usize) T
    requires i < N
{
    return v[i];
}

extend<T: SimdElement, const N: usize> Simd<T, N> {
    /// Number of lanes (`N`).
    pub const LANES: usize = N;

    /// Broadcasts `value` into every lane.
    @always_inline
    pub const fn splat(value: T) Self
        ensures |r| forall i in 0..N { simd_lane(r, i) == value }
        panics if false
    {
        return [value; N];
    }

    /// Constructs a vector from lane array `a`.
    pub const fn from_array(a: [T; N]) Self
        ensures |r| forall i in 0..N { simd_lane(r, i) == a[i] }
        panics if false
    {
        return a as Self;
    }

    /// Copies all lanes into a fixed-size array.
    pub const fn to_array(self: Self) [T; N]
        ensures |r| forall i in 0..N { r[i] == self[i] }
        panics if false
    {
        return self as [T; N];
    }

    /// Returns lane `i`.
    ///
    /// Panics: if `i >= N`.
    pub const fn get(self: &Self, i: usize) T
        ensures |r| r == (*self)[i]
        panics if i >= N
    {
        return self[i];
    }

    /// Sets lane `i` to `value`.
    ///
    /// Panics: if `i >= N`.
    pub const fn set(self: &mut Self, i: usize, value: T)
        ensures (*self)[i] == value
        ensures forall j in 0..N { j != i ==> (*self)[j] == old(*self)[j] }
        panics if i >= N
    {
        self[i] = value;
    }

    /// Returns compile-time lane `I` (`I < N` checked at compile time).
    pub const fn extract<const I: usize>(self: &Self) T
        ensures |r| r == (*self)[I]
        panics if false
    {
        static_assert(I < N, "extract: the lane index I must be below the lane count N");
        return self[I];
    }

    /// Returns a copy with compile-time lane `I` set to `value` (`I < N` checked at compile time).
    pub const fn replace<const I: usize>(self: Self, value: T) Self
        ensures |r| simd_lane(r, I) == value
        ensures |r| forall j in 0..N { j != I ==> simd_lane(r, j) == self[j] }
        panics if false
    {
        static_assert(I < N, "replace: the lane index I must be below the lane count N");
        let mut v = self;
        v[I] = value;
        return v;
    }

    /// Compares lanes with `==`; float NaN lanes yield `false`.
    @intrinsic("simd.eq")
    pub const fn equal(self: Self, other: Self) Mask<N>;

    /// Compares lanes with `!=`; float NaN lanes yield `true`.
    @intrinsic("simd.ne")
    pub const fn not_equal(self: Self, other: Self) Mask<N>;

    /// Compares lanes with `<`; float NaN lanes yield `false`.
    @intrinsic("simd.lt")
    pub const fn less_than(self: Self, other: Self) Mask<N>;

    /// Compares lanes with `<=`; float NaN lanes yield `false`.
    @intrinsic("simd.le")
    pub const fn less_equal(self: Self, other: Self) Mask<N>;

    /// Compares lanes with `>`; float NaN lanes yield `false`.
    @intrinsic("simd.gt")
    pub const fn greater_than(self: Self, other: Self) Mask<N>;

    /// Compares lanes with `>=`; float NaN lanes yield `false`.
    @intrinsic("simd.ge")
    pub const fn greater_equal(self: Self, other: Self) Mask<N>;

    /// Clamps each lane into `[lo, hi]` using `min_num`/`max_num` on float lanes.
    ///
    /// Panics: if any lane has `!(lo <= hi)` (including NaN bounds).
    pub const fn clamp(self: Self, lo: Self, hi: Self) Self
        panics if !lo.less_equal(hi).all()
    {
        if !lo.less_equal(hi).all() {
            panic("Simd::clamp: a lane has lo > hi or a NaN bound");
        }
        return lo.lane_max(self.lane_min(hi));
    }

    @intrinsic("simd.min")
    const fn lane_min(self: Self, other: Self) Self;

    @intrinsic("simd.max")
    const fn lane_max(self: Self, other: Self) Self;

    /// Converts each lane to `U` with scalar `as` semantics (wrapping ints, saturating float-to-int with NaN -> 0, nearest-even to float).
    @intrinsic("simd.cast")
    pub const fn cast<U: SimdElement>(self: Self) Simd<U, N>;

    /// Returns `self.cast::<U>()` paired with a mask of lanes whose value changed or held NaN.
    pub const fn cast_checked<U: SimdElement>(self: Self) (Simd<U, N>, Mask<N>)
        panics if false
    {
        let r = self.cast::<U>();
        return (r, self.cast_changed::<U>(r));
    }

    @intrinsic("simd.cast_changed")
    const fn cast_changed<U: SimdElement>(self: Self, r: Simd<U, N>) Mask<N>;

    /// Losslessly widens each lane to wider same-kind element type `U`.
    pub const fn widen<U: SimdElement>(self: Self) Simd<U, N>
        panics if false
    {
        static_assert(sizeof(U) > sizeof(T) && type_info::<U>().kind == type_info::<T>().kind, "widen: U must be a wider lane type of the same kind as T");
        return self.cast::<U>();
    }

    /// Reinterprets the vector bytes as `Simd<U, M>` where `sizeof(T) * N == sizeof(U) * M`.
    pub const fn bitcast<U: SimdElement, const M: usize>(self: Self) Simd<U, M>
        panics if false
    {
        static_assert(sizeof(T) * N == sizeof(U) * M, "bitcast: the two vectors must have the same size");
        return self.bitcast_bytes::<U, M>();
    }

    @intrinsic("simd.bitcast")
    const fn bitcast_bytes<U: SimdElement, const M: usize>(self: Self) Simd<U, M>;

    /// Returns lanes `0..N/2` (`N >= 4`).
    pub const fn low_half(self: Self) Simd<T, {N / 2}>
        panics if false
    {
        static_assert(N >= 4, "low_half: the vector needs at least 4 lanes");
        return self.low_lanes();
    }

    @intrinsic("simd.low_half")
    const fn low_lanes(self: Self) Simd<T, {N / 2}>;

    /// Returns lanes `N/2..N` (`N >= 4`).
    pub const fn high_half(self: Self) Simd<T, {N / 2}>
        panics if false
    {
        static_assert(N >= 4, "high_half: the vector needs at least 4 lanes");
        return self.high_lanes();
    }

    @intrinsic("simd.high_half")
    const fn high_lanes(self: Self) Simd<T, {N / 2}>;
}

extend<T: SimdInt, const N: usize> Simd<T, N> {
    /// Lane-wise wrapping addition modulo `2^W`.
    @intrinsic("simd.wrapping_add")
    pub const fn wrapping_add(self: Self, other: Self) Self;

    /// Lane-wise wrapping subtraction modulo `2^W`.
    @intrinsic("simd.wrapping_sub")
    pub const fn wrapping_sub(self: Self, other: Self) Self;

    /// Lane-wise wrapping multiplication modulo `2^W`.
    @intrinsic("simd.wrapping_mul")
    pub const fn wrapping_mul(self: Self, other: Self) Self;

    /// Lane-wise wrapping negation modulo `2^W` (`MIN` maps to `MIN`).
    @intrinsic("simd.wrapping_neg")
    pub const fn wrapping_neg(self: Self) Self;

    /// Lane-wise left shift by `n % W`.
    @intrinsic("simd.wrapping_shl")
    pub const fn wrapping_shl(self: Self, n: Self) Self;

    /// Lane-wise right shift (arithmetic for signed lanes) by `n % W`.
    @intrinsic("simd.wrapping_shr")
    pub const fn wrapping_shr(self: Self, n: Self) Self;

    /// Returns `(wrapping_add(other), overflow_mask)`.
    pub const fn checked_add(self: Self, other: Self) (Self, Mask<N>)
        panics if false
    {
        return (self.wrapping_add(other), self.overflow_add(other));
    }

    /// Returns `(wrapping_sub(other), overflow_mask)`.
    pub const fn checked_sub(self: Self, other: Self) (Self, Mask<N>)
        panics if false
    {
        return (self.wrapping_sub(other), self.overflow_sub(other));
    }

    /// Returns `(wrapping_mul(other), overflow_mask)`.
    pub const fn checked_mul(self: Self, other: Self) (Self, Mask<N>)
        panics if false
    {
        return (self.wrapping_mul(other), self.overflow_mul(other));
    }

    @intrinsic("simd.overflow_add")
    const fn overflow_add(self: Self, other: Self) Mask<N>;

    @intrinsic("simd.overflow_sub")
    const fn overflow_sub(self: Self, other: Self) Mask<N>;

    @intrinsic("simd.overflow_mul")
    const fn overflow_mul(self: Self, other: Self) Mask<N>;

    /// Lane-wise addition clamped to `[MIN, MAX]`.
    @intrinsic("simd.saturating_add")
    pub const fn saturating_add(self: Self, other: Self) Self;

    /// Lane-wise subtraction clamped to `[MIN, MAX]`.
    @intrinsic("simd.saturating_sub")
    pub const fn saturating_sub(self: Self, other: Self) Self;

    /// Lane-wise minimum.
    @intrinsic("simd.min")
    pub const fn min(self: Self, other: Self) Self;

    /// Lane-wise maximum.
    @intrinsic("simd.max")
    pub const fn max(self: Self, other: Self) Self;

    /// Counts leading zero bits in each lane (`W` for zero).
    @intrinsic("simd.leading_zeros")
    pub const fn leading_zeros(self: Self) Self;

    /// Counts trailing zero bits in each lane (`W` for zero).
    @intrinsic("simd.trailing_zeros")
    pub const fn trailing_zeros(self: Self) Self;

    /// Counts set bits in each lane.
    @intrinsic("simd.count_ones")
    pub const fn count_ones(self: Self) Self;

    /// Rotates each lane left by `n % W` bits.
    @intrinsic("simd.rotate_left")
    pub const fn rotate_left(self: Self, n: Self) Self;

    /// Rotates each lane right by `n % W` bits.
    @intrinsic("simd.rotate_right")
    pub const fn rotate_right(self: Self, n: Self) Self;

    /// Reverses the bit order of each lane.
    @intrinsic("simd.reverse_bits")
    pub const fn reverse_bits(self: Self) Self;

    /// Reverses the byte order of each lane.
    @intrinsic("simd.swap_bytes")
    pub const fn swap_bytes(self: Self) Self;

    /// Computes exact `|self - other|` per lane in the matching unsigned lane type.
    @intrinsic("simd.abs_diff")
    pub const fn abs_diff(self: Self, other: Self) Simd<T::Unsigned, N>;

    /// Narrows each integer lane to `U`.
    ///
    /// Panics: if any lane is outside the range of `U`.
    pub const fn narrow<U: SimdInt>(self: Self) Simd<U, N> {
        static_assert(sizeof(U) < sizeof(T), "narrow: U must be a narrower integer type than T");
        return self.narrow_checked::<U>();
    }

    @intrinsic("simd.narrow")
    const fn narrow_checked<U: SimdInt>(self: Self) Simd<U, N>;

    /// Narrows each integer lane to `U`, clamping out-of-range values to `U::MIN..=U::MAX`.
    pub const fn narrow_saturating<U: SimdInt>(self: Self) Simd<U, N>
        panics if false
    {
        static_assert(sizeof(U) < sizeof(T), "narrow_saturating: U must be a narrower integer type than T");
        return self.narrow_clamped::<U>();
    }

    @intrinsic("simd.narrow_saturating")
    const fn narrow_clamped<U: SimdInt>(self: Self) Simd<U, N>;

    /// Truncates each integer lane to the low bits of narrower type `U`.
    pub const fn narrow_wrapping<U: SimdInt>(self: Self) Simd<U, N>
        panics if false
    {
        static_assert(sizeof(U) < sizeof(T), "narrow_wrapping: U must be a narrower integer type than T");
        return self.cast::<U>();
    }

    /// Narrows each integer lane to `U` without runtime range checks; requires every lane to fit in `U`.
    pub const fn narrow_in_range<U: SimdInt>(self: Self) Simd<U, N>
        requires self.cast_checked::<U>().1.none()
        panics if false
    {
        static_assert(sizeof(U) < sizeof(T), "narrow_in_range: U must be a narrower integer type than T");
        return self.cast::<U>();
    }
}

extend<T: SimdSigned, const N: usize> Simd<T, N> {
    /// Lane-wise absolute value.
    ///
    /// Panics: on signed integer lanes equal to `MIN`.
    @intrinsic("simd.abs")
    pub const fn abs(self: Self) Self;
}

extend<T: SimdInt + SimdSigned, const N: usize> Simd<T, N> {
    /// Lane-wise absolute value modulo `2^W` (`MIN` maps to `MIN`).
    @intrinsic("simd.wrapping_abs")
    pub const fn wrapping_abs(self: Self) Self;
}

extend<T: SimdFloat, const N: usize> Simd<T, N> {
    /// Combines the magnitude of `self` with the sign bit of `sign` per lane.
    @intrinsic("simd.copysign")
    pub const fn copysign(self: Self, sign: Self) Self;

    /// IEEE 754-2019 `minimumNumber` per lane (non-NaN wins; `-0.0 < +0.0`).
    @intrinsic("simd.min")
    pub const fn min_num(self: Self, other: Self) Self;

    /// IEEE 754-2019 `maximumNumber` per lane (non-NaN wins; `+0.0 > -0.0`).
    @intrinsic("simd.max")
    pub const fn max_num(self: Self, other: Self) Self;

    /// IEEE 754-2019 `minimumNumber` over lanes proven finite by the caller.
    pub const fn min_finite(self: Self, other: Self) Self
        requires self.is_finite().all() && other.is_finite().all()
        panics if false
    {
        return self.min_num(other);
    }

    /// IEEE 754-2019 `maximumNumber` over lanes proven finite by the caller.
    pub const fn max_finite(self: Self, other: Self) Self
        requires self.is_finite().all() && other.is_finite().all()
        panics if false
    {
        return self.max_num(other);
    }

    /// Truncates finite float lanes to integer type `U` without NaN or saturation guards; requires every lane to fit in `U`.
    pub const fn cast_in_range<U: SimdInt>(self: Self) Simd<U, N>
        requires self.trunc().cast_checked::<U>().1.none()
        panics if false
    {
        return self.cast::<U>();
    }

    /// IEEE 754-2019 `minimum` per lane (propagates NaN; `-0.0 < +0.0`).
    @intrinsic("simd.minimum")
    pub const fn minimum(self: Self, other: Self) Self;

    /// IEEE 754-2019 `maximum` per lane (propagates NaN; `+0.0 > -0.0`).
    @intrinsic("simd.maximum")
    pub const fn maximum(self: Self, other: Self) Self;

    /// Correctly rounded square root of each lane.
    @intrinsic("simd.sqrt")
    pub const fn sqrt(self: Self) Self;

    /// Rounds each lane upward toward positive infinity.
    @intrinsic("simd.ceil")
    pub const fn ceil(self: Self) Self;

    /// Rounds each lane downward toward negative infinity.
    @intrinsic("simd.floor")
    pub const fn floor(self: Self) Self;

    /// Rounds each lane toward zero.
    @intrinsic("simd.trunc")
    pub const fn trunc(self: Self) Self;

    /// Rounds each lane to the nearest integer, ties to even.
    @intrinsic("simd.round_even")
    pub const fn round_even(self: Self) Self;

    /// Fused multiply-add `self * b + c` per lane with a single rounding.
    @intrinsic("simd.fma")
    pub const fn fma(self: Self, b: Self, c: Self) Self;

    /// Returns a mask of lanes holding NaN.
    pub const fn is_nan(self: Self) Mask<N>
        panics if false
    {
        return self.not_equal(self);
    }

    /// Returns a mask of lanes holding positive or negative infinity.
    pub const fn is_infinite(self: Self) Mask<N>
        panics if false
    {
        let d = self - self;
        return d.not_equal(d) & self.equal(self);
    }

    /// Returns a mask of lanes holding neither infinity nor NaN.
    pub const fn is_finite(self: Self) Mask<N>
        panics if false
    {
        let d = self - self;
        return d.equal(d);
    }

    /// Returns a mask of lanes holding normal numbers (non-zero, non-subnormal, finite).
    @intrinsic("simd.is_normal")
    pub const fn is_normal(self: Self) Mask<N>;

    /// Returns a mask of lanes holding subnormal numbers.
    @intrinsic("simd.is_subnormal")
    pub const fn is_subnormal(self: Self) Mask<N>;

    /// Returns a mask of lanes whose sign bit is set (including `-0.0` and negative NaN).
    @intrinsic("simd.is_sign_negative")
    pub const fn is_sign_negative(self: Self) Mask<N>;
}

extend<T: SimdFloat, const N: usize> Simd<T, N> {
    /// Reinterprets each float lane as its raw unsigned integer bit pattern.
    @intrinsic("simd.bitcast")
    pub const fn to_bits(self: Self) Simd<T::Bits, N>;

    /// Constructs a float vector from raw unsigned integer lane bit patterns.
    @intrinsic("simd.bitcast")
    pub const fn from_bits(bits: Simd<T::Bits, N>) Self;
}

extend<T: SimdElement, const N: usize> Simd<T, N> as Add {
    type Output = Self;
    @intrinsic("simd.add")
    pub fn add(self: &Self, other: &Self) Self;
}

extend<T: SimdElement, const N: usize> Simd<T, N> as Sub {
    type Output = Self;
    @intrinsic("simd.sub")
    pub fn sub(self: &Self, other: &Self) Self;
}

extend<T: SimdElement, const N: usize> Simd<T, N> as Mul {
    type Output = Self;
    @intrinsic("simd.mul")
    pub fn mul(self: &Self, other: &Self) Self;
}

extend<T: SimdElement, const N: usize> Simd<T, N> as Div {
    type Output = Self;
    @intrinsic("simd.div")
    pub fn div(self: &Self, other: &Self) Self;
}

extend<T: SimdInt, const N: usize> Simd<T, N> as Rem {
    type Output = Self;
    @intrinsic("simd.rem")
    pub fn rem(self: &Self, other: &Self) Self;
}

extend<T: SimdInt, const N: usize> Simd<T, N> as BitAnd {
    type Output = Self;
    @intrinsic("simd.and")
    pub fn bit_and(self: &Self, other: &Self) Self;
}

extend<T: SimdInt, const N: usize> Simd<T, N> as BitOr {
    type Output = Self;
    @intrinsic("simd.or")
    pub fn bit_or(self: &Self, other: &Self) Self;
}

extend<T: SimdInt, const N: usize> Simd<T, N> as BitXor {
    type Output = Self;
    @intrinsic("simd.xor")
    pub fn bit_xor(self: &Self, other: &Self) Self;
}

extend<T: SimdInt, const N: usize> Simd<T, N> as BitNot {
    type Output = Self;
    @intrinsic("simd.not")
    pub fn bit_not(self: &Self) Self;
}

extend<T: SimdInt, const N: usize> Simd<T, N> as Shl<Simd<T, N>> {
    type Output = Self;
    @intrinsic("simd.shl")
    pub fn shl(self: &Self, amount: Self) Self;
}

extend<T: SimdInt, const N: usize> Simd<T, N> as Shl<T> {
    type Output = Self;
    @intrinsic("simd.shl")
    pub fn shl(self: &Self, amount: T) Self;
}

extend<T: SimdInt, const N: usize> Simd<T, N> as Shr<Simd<T, N>> {
    type Output = Self;
    @intrinsic("simd.shr")
    pub fn shr(self: &Self, amount: Self) Self;
}

extend<T: SimdInt, const N: usize> Simd<T, N> as Shr<T> {
    type Output = Self;
    @intrinsic("simd.shr")
    pub fn shr(self: &Self, amount: T) Self;
}

extend<T: SimdElement, const N: usize> Simd<T, N> as Add<T> {
    type Output = Self;
    @intrinsic("simd.add")
    pub fn add(self: &Self, other: &T) Self;
}

extend<T: SimdElement, const N: usize> Simd<T, N> as Sub<T> {
    type Output = Self;
    @intrinsic("simd.sub")
    pub fn sub(self: &Self, other: &T) Self;
}

extend<T: SimdElement, const N: usize> Simd<T, N> as Mul<T> {
    type Output = Self;
    @intrinsic("simd.mul")
    pub fn mul(self: &Self, other: &T) Self;
}

extend<T: SimdElement, const N: usize> Simd<T, N> as Div<T> {
    type Output = Self;
    @intrinsic("simd.div")
    pub fn div(self: &Self, other: &T) Self;
}

extend<T: SimdInt, const N: usize> Simd<T, N> as Rem<T> {
    type Output = Self;
    @intrinsic("simd.rem")
    pub fn rem(self: &Self, other: &T) Self;
}

extend<T: SimdInt, const N: usize> Simd<T, N> as BitAnd<T> {
    type Output = Self;
    @intrinsic("simd.and")
    pub fn bit_and(self: &Self, other: &T) Self;
}

extend<T: SimdInt, const N: usize> Simd<T, N> as BitOr<T> {
    type Output = Self;
    @intrinsic("simd.or")
    pub fn bit_or(self: &Self, other: &T) Self;
}

extend<T: SimdInt, const N: usize> Simd<T, N> as BitXor<T> {
    type Output = Self;
    @intrinsic("simd.xor")
    pub fn bit_xor(self: &Self, other: &T) Self;
}

extend<T: SimdElement, const N: usize> T as Add<Simd<T, N>> {
    type Output = Simd<T, N>;
    @intrinsic("simd.add")
    pub fn add(self: &Self, other: &Simd<T, N>) Simd<T, N>;
}

extend<T: SimdElement, const N: usize> T as Sub<Simd<T, N>> {
    type Output = Simd<T, N>;
    @intrinsic("simd.sub")
    pub fn sub(self: &Self, other: &Simd<T, N>) Simd<T, N>;
}

extend<T: SimdElement, const N: usize> T as Mul<Simd<T, N>> {
    type Output = Simd<T, N>;
    @intrinsic("simd.mul")
    pub fn mul(self: &Self, other: &Simd<T, N>) Simd<T, N>;
}

extend<T: SimdElement, const N: usize> T as Div<Simd<T, N>> {
    type Output = Simd<T, N>;
    @intrinsic("simd.div")
    pub fn div(self: &Self, other: &Simd<T, N>) Simd<T, N>;
}

extend<T: SimdInt, const N: usize> T as Rem<Simd<T, N>> {
    type Output = Simd<T, N>;
    @intrinsic("simd.rem")
    pub fn rem(self: &Self, other: &Simd<T, N>) Simd<T, N>;
}

extend<T: SimdInt, const N: usize> T as BitAnd<Simd<T, N>> {
    type Output = Simd<T, N>;
    @intrinsic("simd.and")
    pub fn bit_and(self: &Self, other: &Simd<T, N>) Simd<T, N>;
}

extend<T: SimdInt, const N: usize> T as BitOr<Simd<T, N>> {
    type Output = Simd<T, N>;
    @intrinsic("simd.or")
    pub fn bit_or(self: &Self, other: &Simd<T, N>) Simd<T, N>;
}

extend<T: SimdInt, const N: usize> T as BitXor<Simd<T, N>> {
    type Output = Simd<T, N>;
    @intrinsic("simd.xor")
    pub fn bit_xor(self: &Self, other: &Simd<T, N>) Simd<T, N>;
}

extend<T: SimdInt, const N: usize> T as Shl<Simd<T, N>> {
    type Output = Simd<T, N>;
    @intrinsic("simd.shl")
    pub fn shl(self: &Self, amount: Simd<T, N>) Simd<T, N>;
}

extend<T: SimdInt, const N: usize> T as Shr<Simd<T, N>> {
    type Output = Simd<T, N>;
    @intrinsic("simd.shr")
    pub fn shr(self: &Self, amount: Simd<T, N>) Simd<T, N>;
}

/// Free-function form of [`Simd::equal`].
@intrinsic("simd.eq")
pub const fn equal<T: SimdElement, const N: usize>(a: Simd<T, N>, b: Simd<T, N>) Mask<N>;

/// Free-function form of [`Simd::not_equal`].
@intrinsic("simd.ne")
pub const fn not_equal<T: SimdElement, const N: usize>(a: Simd<T, N>, b: Simd<T, N>) Mask<N>;

/// Free-function form of [`Simd::less_than`].
@intrinsic("simd.lt")
pub const fn less_than<T: SimdElement, const N: usize>(a: Simd<T, N>, b: Simd<T, N>) Mask<N>;

/// Free-function form of [`Simd::less_equal`].
@intrinsic("simd.le")
pub const fn less_equal<T: SimdElement, const N: usize>(a: Simd<T, N>, b: Simd<T, N>) Mask<N>;

/// Free-function form of [`Simd::greater_than`].
@intrinsic("simd.gt")
pub const fn greater_than<T: SimdElement, const N: usize>(a: Simd<T, N>, b: Simd<T, N>) Mask<N>;

/// Free-function form of [`Simd::greater_equal`].
@intrinsic("simd.ge")
pub const fn greater_equal<T: SimdElement, const N: usize>(a: Simd<T, N>, b: Simd<T, N>) Mask<N>;

/// Free-function form of [`Simd::clamp`].
pub const fn clamp<T: SimdElement, const N: usize>(v: Simd<T, N>, lo: Simd<T, N>, hi: Simd<T, N>) Simd<T, N>
    panics if !lo.less_equal(hi).all()
{
    return v.clamp(lo, hi);
}

/// Free-function form of [`Simd::wrapping_add`].
@intrinsic("simd.wrapping_add")
pub const fn wrapping_add<T: SimdInt, const N: usize>(a: Simd<T, N>, b: Simd<T, N>) Simd<T, N>;

/// Free-function form of [`Simd::wrapping_sub`].
@intrinsic("simd.wrapping_sub")
pub const fn wrapping_sub<T: SimdInt, const N: usize>(a: Simd<T, N>, b: Simd<T, N>) Simd<T, N>;

/// Free-function form of [`Simd::wrapping_mul`].
@intrinsic("simd.wrapping_mul")
pub const fn wrapping_mul<T: SimdInt, const N: usize>(a: Simd<T, N>, b: Simd<T, N>) Simd<T, N>;

/// Free-function form of [`Simd::saturating_add`].
@intrinsic("simd.saturating_add")
pub const fn saturating_add<T: SimdInt, const N: usize>(a: Simd<T, N>, b: Simd<T, N>) Simd<T, N>;

/// Free-function form of [`Simd::saturating_sub`].
@intrinsic("simd.saturating_sub")
pub const fn saturating_sub<T: SimdInt, const N: usize>(a: Simd<T, N>, b: Simd<T, N>) Simd<T, N>;

/// Free-function form of [`Simd::min`].
@intrinsic("simd.min")
pub const fn min<T: SimdInt, const N: usize>(a: Simd<T, N>, b: Simd<T, N>) Simd<T, N>;

/// Free-function form of [`Simd::max`].
@intrinsic("simd.max")
pub const fn max<T: SimdInt, const N: usize>(a: Simd<T, N>, b: Simd<T, N>) Simd<T, N>;

/// Free-function form of [`Simd::wrapping_shl`].
@intrinsic("simd.wrapping_shl")
pub const fn wrapping_shl<T: SimdInt, const N: usize>(a: Simd<T, N>, n: Simd<T, N>) Simd<T, N>;

/// Free-function form of [`Simd::wrapping_shr`].
@intrinsic("simd.wrapping_shr")
pub const fn wrapping_shr<T: SimdInt, const N: usize>(a: Simd<T, N>, n: Simd<T, N>) Simd<T, N>;

/// Free-function form of [`Simd::rotate_left`].
@intrinsic("simd.rotate_left")
pub const fn rotate_left<T: SimdInt, const N: usize>(a: Simd<T, N>, n: Simd<T, N>) Simd<T, N>;

/// Free-function form of [`Simd::rotate_right`].
@intrinsic("simd.rotate_right")
pub const fn rotate_right<T: SimdInt, const N: usize>(a: Simd<T, N>, n: Simd<T, N>) Simd<T, N>;

/// Free-function form of [`Simd::wrapping_neg`].
@intrinsic("simd.wrapping_neg")
pub const fn wrapping_neg<T: SimdInt, const N: usize>(a: Simd<T, N>) Simd<T, N>;

/// Free-function form of [`Simd::leading_zeros`].
@intrinsic("simd.leading_zeros")
pub const fn leading_zeros<T: SimdInt, const N: usize>(a: Simd<T, N>) Simd<T, N>;

/// Free-function form of [`Simd::trailing_zeros`].
@intrinsic("simd.trailing_zeros")
pub const fn trailing_zeros<T: SimdInt, const N: usize>(a: Simd<T, N>) Simd<T, N>;

/// Free-function form of [`Simd::count_ones`].
@intrinsic("simd.count_ones")
pub const fn count_ones<T: SimdInt, const N: usize>(a: Simd<T, N>) Simd<T, N>;

/// Free-function form of [`Simd::reverse_bits`].
@intrinsic("simd.reverse_bits")
pub const fn reverse_bits<T: SimdInt, const N: usize>(a: Simd<T, N>) Simd<T, N>;

/// Free-function form of [`Simd::swap_bytes`].
@intrinsic("simd.swap_bytes")
pub const fn swap_bytes<T: SimdInt, const N: usize>(a: Simd<T, N>) Simd<T, N>;

/// Free-function form of [`Simd::checked_add`].
pub const fn checked_add<T: SimdInt, const N: usize>(a: Simd<T, N>, b: Simd<T, N>) (Simd<T, N>, Mask<N>) {
    return (a.wrapping_add(b), a.overflow_add(b));
}

/// Free-function form of [`Simd::checked_sub`].
pub const fn checked_sub<T: SimdInt, const N: usize>(a: Simd<T, N>, b: Simd<T, N>) (Simd<T, N>, Mask<N>) {
    return (a.wrapping_sub(b), a.overflow_sub(b));
}

/// Free-function form of [`Simd::checked_mul`].
pub const fn checked_mul<T: SimdInt, const N: usize>(a: Simd<T, N>, b: Simd<T, N>) (Simd<T, N>, Mask<N>) {
    return (a.wrapping_mul(b), a.overflow_mul(b));
}

/// Free-function form of [`Simd::abs_diff`].
@intrinsic("simd.abs_diff")
pub const fn abs_diff<T: SimdInt, const N: usize>(a: Simd<T, N>, b: Simd<T, N>) Simd<T::Unsigned, N>;

/// Free-function form of [`Simd::abs`].
@intrinsic("simd.abs")
pub const fn abs<T: SimdSigned, const N: usize>(a: Simd<T, N>) Simd<T, N>;

/// Free-function form of [`Simd::wrapping_abs`].
@intrinsic("simd.wrapping_abs")
pub const fn wrapping_abs<T: SimdInt + SimdSigned, const N: usize>(a: Simd<T, N>) Simd<T, N>;

/// Free-function form of [`Simd::copysign`].
@intrinsic("simd.copysign")
pub const fn copysign<T: SimdFloat, const N: usize>(a: Simd<T, N>, sign: Simd<T, N>) Simd<T, N>;

/// Free-function form of [`Simd::min_num`].
@intrinsic("simd.min")
pub const fn min_num<T: SimdFloat, const N: usize>(a: Simd<T, N>, b: Simd<T, N>) Simd<T, N>;

/// Free-function form of [`Simd::max_num`].
@intrinsic("simd.max")
pub const fn max_num<T: SimdFloat, const N: usize>(a: Simd<T, N>, b: Simd<T, N>) Simd<T, N>;

/// Free-function form of [`Simd::minimum`].
@intrinsic("simd.minimum")
pub const fn minimum<T: SimdFloat, const N: usize>(a: Simd<T, N>, b: Simd<T, N>) Simd<T, N>;

/// Free-function form of [`Simd::maximum`].
@intrinsic("simd.maximum")
pub const fn maximum<T: SimdFloat, const N: usize>(a: Simd<T, N>, b: Simd<T, N>) Simd<T, N>;

/// Free-function form of [`Simd::sqrt`].
@intrinsic("simd.sqrt")
pub const fn sqrt<T: SimdFloat, const N: usize>(a: Simd<T, N>) Simd<T, N>;

/// Free-function form of [`Simd::ceil`].
@intrinsic("simd.ceil")
pub const fn ceil<T: SimdFloat, const N: usize>(a: Simd<T, N>) Simd<T, N>;

/// Free-function form of [`Simd::floor`].
@intrinsic("simd.floor")
pub const fn floor<T: SimdFloat, const N: usize>(a: Simd<T, N>) Simd<T, N>;

/// Free-function form of [`Simd::trunc`].
@intrinsic("simd.trunc")
pub const fn trunc<T: SimdFloat, const N: usize>(a: Simd<T, N>) Simd<T, N>;

/// Free-function form of [`Simd::round_even`].
@intrinsic("simd.round_even")
pub const fn round_even<T: SimdFloat, const N: usize>(a: Simd<T, N>) Simd<T, N>;

/// Free-function form of [`Simd::fma`].
@intrinsic("simd.fma")
pub const fn fma<T: SimdFloat, const N: usize>(a: Simd<T, N>, b: Simd<T, N>, c: Simd<T, N>) Simd<T, N>;

/// Free-function form of [`Simd::is_nan`].
@intrinsic("simd.is_nan")
pub const fn is_nan<T: SimdFloat, const N: usize>(a: Simd<T, N>) Mask<N>;

/// Free-function form of [`Simd::is_infinite`].
@intrinsic("simd.is_infinite")
pub const fn is_infinite<T: SimdFloat, const N: usize>(a: Simd<T, N>) Mask<N>;

/// Free-function form of [`Simd::is_finite`].
@intrinsic("simd.is_finite")
pub const fn is_finite<T: SimdFloat, const N: usize>(a: Simd<T, N>) Mask<N>;

/// Free-function form of [`Simd::is_normal`].
@intrinsic("simd.is_normal")
pub const fn is_normal<T: SimdFloat, const N: usize>(a: Simd<T, N>) Mask<N>;

/// Free-function form of [`Simd::is_subnormal`].
@intrinsic("simd.is_subnormal")
pub const fn is_subnormal<T: SimdFloat, const N: usize>(a: Simd<T, N>) Mask<N>;

/// Free-function form of [`Simd::is_sign_negative`].
@intrinsic("simd.is_sign_negative")
pub const fn is_sign_negative<T: SimdFloat, const N: usize>(a: Simd<T, N>) Mask<N>;

/// Free-function form of [`Simd::to_bits`].
@intrinsic("simd.bitcast")
pub const fn to_bits<T: SimdFloat, const N: usize>(a: Simd<T, N>) Simd<T::Bits, N>;

/// Free-function form of [`Simd::from_bits`].
@intrinsic("simd.bitcast")
pub const fn from_bits<T: SimdFloat, const N: usize>(bits: Simd<T::Bits, N>) Simd<T, N>;

/// Returns the compile-time native lane count for `T` under the active CPU features and `--simd-width`.
///
/// Yields `16 / sizeof(T)` on 128-bit baselines, `32 / sizeof(T)` on AVX2 and default AVX-512,
/// and `64 / sizeof(T)` on AVX-512 with `--simd-width=512`.
@intrinsic("simd.native_lanes")
pub const fn native_lanes<T: SimdElement>() usize;

/// Dispatches to `f512`, `f256`, or `f128` based on `native_lanes::<T>() * sizeof(T)`.
///
/// Under `--simd-dispatch`, multiversioning folds each target level to a single direct call.
pub fn dispatch_width<T: SimdElement, R, F128: fn() R, F256: fn() R, F512: fn() R>(f128: F128, f256: F256, f512: F512) R {
    let w = native_lanes::<T>() * sizeof(T);
    if w >= 64 {
        return f512();
    }
    if w >= 32 {
        return f256();
    }
    return f128();
}

/// Returns the vector `[0, 1, ..., N - 1]`.
@intrinsic("simd.iota")
pub const fn iota<T: SimdElement, const N: usize>() Simd<T, N>;

/// Free-function form of [`Mask::choose`].
@intrinsic("simd.choose")
pub const fn choose<T: SimdElement, const N: usize>(m: Mask<N>, when_true: Simd<T, N>, when_false: Simd<T, N>) Simd<
    T,
    N
>;

/// Concatenates lanes of `a` followed by `b` into a `2 * N`-lane vector.
@intrinsic("simd.concat")
pub const fn concat<T: SimdElement, const N: usize>(a: Simd<T, N>, b: Simd<T, N>) Simd<T, {2 * N}>;

/// Loads `N` elements from `s[start..start + N]`.
///
/// Panics: if `start > s.len()` or `N > s.len() - start`.
@intrinsic("simd.load")
pub const fn load<T: SimdElement, const N: usize>(s: []T, start: usize) Simd<T, N>;

/// Stores `v` into `s[start..start + N]`.
///
/// Panics: if `start > s.len()` or `N > s.len() - start`.
@intrinsic("simd.store")
pub const fn store<T: SimdElement, const N: usize>(s: []mut T, start: usize, v: Simd<T, N>);

/// Loads `N` elements from raw pointer `p` without alignment requirements.
///
/// Safety: `p` must be readable for `N` initialized elements.
@intrinsic("simd.load_raw")
pub unsafe const fn load_unaligned<T: SimdElement, const N: usize>(p: *const T) Simd<T, N>;

/// Stores `N` elements of `v` to raw pointer `p` without alignment requirements.
///
/// Safety: `p` must be writable for `N` elements.
@intrinsic("simd.store_raw")
pub unsafe const fn store_unaligned<T: SimdElement, const N: usize>(p: *mut T, v: Simd<T, N>);

/// Loads `N` elements from `A`-byte aligned pointer `p` (`A` power of two `>= alignof(T)`).
///
/// Safety: `p` must be `A`-byte aligned and readable for `N` initialized elements.
pub unsafe const fn load_aligned<T: SimdElement, const N: usize, const A: usize>(p: *const T) Simd<T, N> {
    static_assert(A >= alignof(T) && (A & A - 1) == 0, "load_aligned: A must be a power of two of at least alignof(T)");
    return load_unaligned::<T, N>(p);
}

/// Stores `N` elements of `v` to `A`-byte aligned pointer `p` (`A` power of two `>= alignof(T)`).
///
/// Safety: `p` must be `A`-byte aligned and writable for `N` elements.
pub unsafe const fn store_aligned<T: SimdElement, const N: usize, const A: usize>(p: *mut T, v: Simd<T, N>) {
    static_assert(A >= alignof(T) && (A & A - 1) == 0, "store_aligned: A must be a power of two of at least alignof(T)");
    store_unaligned::<T, N>(p, v);
}

/// Performs a non-temporal (streaming) load of `N` elements from `p`, bypassing cache allocation where supported.
///
/// Safety: `p` must be non-null, aligned to `sizeof(Simd<T, N>)`, and readable for `N` initialized elements.
@intrinsic("simd.load_nt")
pub unsafe const fn load_nt<T: SimdElement, const N: usize>(p: *const T) Simd<T, N>;

/// Performs a non-temporal (streaming) store of `v` to `p`, bypassing cache allocation where supported.
///
/// Follow with [`sfence`] before publishing written memory to other threads on x86-64.
///
/// Safety: `p` must be non-null, aligned to `sizeof(Simd<T, N>)`, and writable for `N` elements.
@intrinsic("simd.store_nt")
pub unsafe const fn store_nt<T: SimdElement, const N: usize>(p: *mut T, v: Simd<T, N>);

@intrinsic("mem.sfence")
unsafe const fn intrin_simd_sfence();

/// Orders prior non-temporal stores ([`store_nt`]) before subsequent stores (`sfence` on x86-64, `dmb ishst` on arm64).
pub const fn sfence()
    panics if false
{
    unsafe intrin_simd_sfence();
}

@intrinsic("simd.load_interleaved_raw")
unsafe const fn load_interleaved_raw<T: SimdElement, const N: usize, const K: usize>(p: *const T) [Simd<T, N>; K];

@intrinsic("simd.store_interleaved_raw")
unsafe const fn store_interleaved_raw<T: SimdElement, const N: usize, const K: usize>(p: *mut T, v: [Simd<T, N>; K]);

/// Deinterleaving load of 2 channels of `N` lanes from `s[start..start + 2 * N]`.
///
/// Panics: if `start > s.len()` or `2 * N > s.len() - start`.
pub const fn load_interleaved2<T: SimdElement, const N: usize>(s: []T, start: usize) [Simd<T, N>; 2] {
    if !(start <= s.len() && 2 * N <= s.len() - start) {
        panic("simd::load_interleaved2: slice range out of bounds");
    }
    return unsafe load_interleaved_raw::<T, N, 2>(s.as_ptr() + start);
}

/// Interleaving store of 2 channels of `N` lanes into `s[start..start + 2 * N]`.
///
/// Panics: if `start > s.len()` or `2 * N > s.len() - start`.
pub const fn store_interleaved2<T: SimdElement, const N: usize>(s: []mut T, start: usize, v: [Simd<T, N>; 2]) {
    if !(start <= s.len() && 2 * N <= s.len() - start) {
        panic("simd::store_interleaved2: slice range out of bounds");
    }
    unsafe store_interleaved_raw::<T, N, 2>(s.as_mut_ptr() + start, v);
}

/// Deinterleaving load of 3 channels of `N` lanes from `s[start..start + 3 * N]`.
///
/// Panics: if `start > s.len()` or `3 * N > s.len() - start`.
pub const fn load_interleaved3<T: SimdElement, const N: usize>(s: []T, start: usize) [Simd<T, N>; 3] {
    if !(start <= s.len() && 3 * N <= s.len() - start) {
        panic("simd::load_interleaved3: slice range out of bounds");
    }
    return unsafe load_interleaved_raw::<T, N, 3>(s.as_ptr() + start);
}

/// Interleaving store of 3 channels of `N` lanes into `s[start..start + 3 * N]`.
///
/// Panics: if `start > s.len()` or `3 * N > s.len() - start`.
pub const fn store_interleaved3<T: SimdElement, const N: usize>(s: []mut T, start: usize, v: [Simd<T, N>; 3]) {
    if !(start <= s.len() && 3 * N <= s.len() - start) {
        panic("simd::store_interleaved3: slice range out of bounds");
    }
    unsafe store_interleaved_raw::<T, N, 3>(s.as_mut_ptr() + start, v);
}

/// Deinterleaving load of 4 channels of `N` lanes from `s[start..start + 4 * N]`.
///
/// Panics: if `start > s.len()` or `4 * N > s.len() - start`.
pub const fn load_interleaved4<T: SimdElement, const N: usize>(s: []T, start: usize) [Simd<T, N>; 4] {
    if !(start <= s.len() && 4 * N <= s.len() - start) {
        panic("simd::load_interleaved4: slice range out of bounds");
    }
    return unsafe load_interleaved_raw::<T, N, 4>(s.as_ptr() + start);
}

/// Interleaving store of 4 channels of `N` lanes into `s[start..start + 4 * N]`.
///
/// Panics: if `start > s.len()` or `4 * N > s.len() - start`.
pub const fn store_interleaved4<T: SimdElement, const N: usize>(s: []mut T, start: usize, v: [Simd<T, N>; 4]) {
    if !(start <= s.len() && 4 * N <= s.len() - start) {
        panic("simd::store_interleaved4: slice range out of bounds");
    }
    unsafe store_interleaved_raw::<T, N, 4>(s.as_mut_ptr() + start, v);
}

/// Transposes up to 4 byte rows (`stride` bytes apart at `src`) into `cols` packed `u32` words at `dst`.
///
/// Word `j` stores byte `j` of row `r` in bits `8 * r..8 * r + 8`, zero-filling rows `>= rows`.
///
/// Safety: `src` must allow reading `rows` (`1..=4`) rows of `cols` bytes at `stride` spacing, and `dst` must be writable for `cols` words.
pub unsafe const fn interleave_rows4(dst: *mut u32, src: *const u8, stride: usize, rows: usize, cols: usize) {
    if cols < 16 {
        for j in 0..cols {
            let mut w = src[j] as u32;
            for r in 1..rows {
                w |= src[r * stride + j] as u32 << (8 * r) as u32;
            }
            dst[j] = w;
        }
        return;
    }
    let r = [src, src + stride, src + 2 * stride, src + 3 * stride];
    let full = cols & ~15usize;
    let mut j: usize = 0;
    while j < full {
        interleave_rows4_16(dst + j, r, j, rows);
        j += 16;
    }
    if full < cols {
        interleave_rows4_16(dst + cols - 16, r, cols - 16, rows);
    }
}

unsafe const fn interleave_rows4_16(dst: *mut u32, r: [*const u8; 4], at: usize, rows: usize) {
    let z = Simd::<u8, 16>::splat(0);
    let x0 = load_unaligned::<u8, 16>(r[0] + at);
    let x1 = if rows > 1 {
        load_unaligned::<u8, 16>(r[1] + at)
    } else {
        z
    };
    let x2 = if rows > 2 {
        load_unaligned::<u8, 16>(r[2] + at)
    } else {
        z
    };
    let x3 = if rows > 3 {
        load_unaligned::<u8, 16>(r[3] + at)
    } else {
        z
    };
    let lo01 = interleave_low(x0, x1).bitcast::<u16, 8>();
    let hi01 = interleave_high(x0, x1).bitcast::<u16, 8>();
    let lo23 = interleave_low(x2, x3).bitcast::<u16, 8>();
    let hi23 = interleave_high(x2, x3).bitcast::<u16, 8>();
    store_unaligned(dst, interleave_low(lo01, lo23).bitcast::<u32, 4>());
    store_unaligned(dst + 4, interleave_high(lo01, lo23).bitcast::<u32, 4>());
    store_unaligned(dst + 8, interleave_low(hi01, hi23).bitcast::<u32, 4>());
    store_unaligned(dst + 12, interleave_high(hi01, hi23).bitcast::<u32, 4>());
}

/// Permutes `v` using compile-time indices `idx` (`lane i = v[idx[i]]`, every index `< N`).
@intrinsic("simd.swizzle")
pub const fn swizzle<T: SimdElement, const N: usize, const M: usize>(v: Simd<T, N>, idx: [usize; M]) Simd<T, M>;

/// Selects lanes from `a` (`idx[i] < N`) or `b` (`N <= idx[i] < 2 * N`) using compile-time indices.
@intrinsic("simd.shuffle")
pub const fn shuffle<T: SimdElement, const N: usize, const M: usize>(a: Simd<T, N>, b: Simd<T, N>, idx: [usize; M]) Simd<
    T,
    M
>;

/// Dynamically permutes `v` by unsigned indices `idx`, producing `0` for lanes with `idx[i] >= N`.
pub const fn swizzle_or_zero<T: SimdElement, U: SimdInt, const N: usize, const M: usize>(v: Simd<T, N>, idx: Simd<U, M>) Simd<
    T,
    M
>
    panics if false
{
    static_assert(type_info::<U>().kind == type_info::<u8>().kind, "swizzle_or_zero: the indexes must be unsigned");
    return swizzle_zero(v, idx);
}

/// Returns `(swizzle_or_zero(v, idx), oob_mask)` marking lanes where `idx[i] >= N`.
pub const fn swizzle_checked<T: SimdElement, U: SimdInt, const N: usize, const M: usize>(v: Simd<T, N>, idx: Simd<U, M>) (
    Simd<T, M>,
    Mask<M>
)
    panics if false
{
    static_assert(type_info::<U>().kind == type_info::<u8>().kind, "swizzle_checked: the indexes must be unsigned");
    return (swizzle_zero(v, idx), swizzle_oob(v, idx));
}

@intrinsic("simd.swizzle_or_zero")
const fn swizzle_zero<T: SimdElement, U: SimdInt, const N: usize, const M: usize>(v: Simd<T, N>, idx: Simd<U, M>) Simd<
    T,
    M
>;

@intrinsic("simd.swizzle_oob")
const fn swizzle_oob<T: SimdElement, U: SimdInt, const N: usize, const M: usize>(v: Simd<T, N>, idx: Simd<U, M>) Mask<M>;

/// Dynamically selects lanes from `a ++ b` by unsigned indices `idx`, producing `0` for `idx[i] >= 2 * N`.
pub const fn swizzle2_or_zero<T: SimdElement, U: SimdInt, const N: usize, const M: usize>(
    a: Simd<T, N>,
    b: Simd<T, N>,
    idx: Simd<U, M>,
) Simd<T, M>
    panics if false
{
    static_assert(type_info::<U>().kind == type_info::<u8>().kind, "swizzle2_or_zero: the indexes must be unsigned");
    return swizzle2_zero(a, b, idx);
}

/// Returns `(swizzle2_or_zero(a, b, idx), oob_mask)` marking lanes where `idx[i] >= 2 * N`.
pub const fn swizzle2_checked<T: SimdElement, U: SimdInt, const N: usize, const M: usize>(
    a: Simd<T, N>,
    b: Simd<T, N>,
    idx: Simd<U, M>,
) (Simd<T, M>, Mask<M>)
    panics if false
{
    static_assert(type_info::<U>().kind == type_info::<u8>().kind, "swizzle2_checked: the indexes must be unsigned");
    return (swizzle2_zero(a, b, idx), swizzle2_oob(a, b, idx));
}

@intrinsic("simd.swizzle2_or_zero")
const fn swizzle2_zero<T: SimdElement, U: SimdInt, const N: usize, const M: usize>(
    a: Simd<T, N>,
    b: Simd<T, N>,
    idx: Simd<U, M>,
) Simd<T, M>;

@intrinsic("simd.swizzle2_oob")
const fn swizzle2_oob<T: SimdElement, U: SimdInt, const N: usize, const M: usize>(
    a: Simd<T, N>,
    b: Simd<T, N>,
    idx: Simd<U, M>,
) Mask<M>;

/// Extracts `N` contiguous lanes starting at offset `K` of `a ++ b`.
pub const fn slide<const K: usize, T: SimdElement, const N: usize>(a: Simd<T, N>, b: Simd<T, N>) Simd<T, N>
    requires K <= N
    ensures |r| true
{
    static_assert(K <= N, "slide: K must be at most N");
    return shuffle(a, b, slide_list::<N>(K));
}

const fn slide_list<const N: usize>(k: usize) [usize; N]
    requires N >= 2 && N <= 64 && k <= N
    ensures |a| forall i in 0..N { a[i] == k + i }
    panics if false
{
    let mut a = [0usize; N];
    for i in 0..N
        invariant forall j in 0..i { a[j] == k + j }
    {
        a[i] = k + i;
    }
    return a;
}

/// Reverses lane order (`lane i = v[N - 1 - i]`).
pub const fn reverse<T: SimdElement, const N: usize>(v: Simd<T, N>) Simd<T, N>
    ensures |r| true
{
    return swizzle(v, lane_list::<N>(N - 1, 0, 1, 0));
}

/// Rotates lanes left by `K` positions (`lane i = v[(i + K) % N]`).
pub const fn rotate_lanes_left<const K: usize, T: SimdElement, const N: usize>(v: Simd<T, N>) Simd<T, N>
    ensures |r| true
{
    return swizzle(v, lane_list::<N>(K % N, 1, 0, 1));
}

/// Rotates lanes right by `K` positions (`lane i = v[(i + N - K % N) % N]`).
pub const fn rotate_lanes_right<const K: usize, T: SimdElement, const N: usize>(v: Simd<T, N>) Simd<T, N>
    ensures |r| true
{
    return swizzle(v, lane_list::<N>(N - K % N, 1, 0, 1));
}

/// Interleaves the lower halves of `a` and `b` (`a[0], b[0], a[1], b[1], ...`).
pub const fn interleave_low<T: SimdElement, const N: usize>(a: Simd<T, N>, b: Simd<T, N>) Simd<T, N>
    ensures |r| true
{
    return shuffle(a, b, lane_list::<N>(0, 2, 0, 0));
}

/// Interleaves the upper halves of `a` and `b` (`a[N/2], b[N/2], ...`).
pub const fn interleave_high<T: SimdElement, const N: usize>(a: Simd<T, N>, b: Simd<T, N>) Simd<T, N>
    ensures |r| true
{
    return shuffle(a, b, lane_list::<N>(N / 2, 2, 0, 0));
}

/// Collects even-indexed lanes of `a` followed by even-indexed lanes of `b`.
pub const fn deinterleave_even<T: SimdElement, const N: usize>(a: Simd<T, N>, b: Simd<T, N>) Simd<T, N>
    ensures |r| true
{
    return shuffle(a, b, lane_list::<N>(0, 3, 0, 0));
}

/// Collects odd-indexed lanes of `a` followed by odd-indexed lanes of `b`.
pub const fn deinterleave_odd<T: SimdElement, const N: usize>(a: Simd<T, N>, b: Simd<T, N>) Simd<T, N>
    ensures |r| true
{
    return shuffle(a, b, lane_list::<N>(1, 3, 0, 0));
}

/// Returns `(interleave_low(a, b), interleave_high(a, b))`.
pub const fn zip<T: SimdElement, const N: usize>(a: Simd<T, N>, b: Simd<T, N>) (Simd<T, N>, Simd<T, N>)
    ensures |r| true
{
    return (shuffle(a, b, lane_list::<N>(0, 2, 0, 0)), shuffle(a, b, lane_list::<N>(N / 2, 2, 0, 0)));
}

/// Returns `(deinterleave_even(a, b), deinterleave_odd(a, b))`.
pub const fn unzip<T: SimdElement, const N: usize>(a: Simd<T, N>, b: Simd<T, N>) (Simd<T, N>, Simd<T, N>)
    ensures |r| true
{
    return (shuffle(a, b, lane_list::<N>(0, 3, 0, 0)), shuffle(a, b, lane_list::<N>(1, 3, 0, 0)));
}

const fn lane_list<const N: usize>(base: usize, kind: u8, down: usize, up: usize) [usize; N]
    requires N >= 2 && N <= 64 && kind <= 3
    requires kind == 0 ==> base < N && down <= 1 && (N - 1) * down <= base
    requires kind == 1 ==> base <= N && up <= 1
    requires kind == 2 ==> base <= N / 2
    requires kind == 3 ==> base <= 1
    ensures |a| forall i in 0..N {
        if kind == 0 {
            a[i] == base - i * down
        } else if kind == 1 {
            a[i] == (base + i * up) % N
        } else if kind == 2 {
            a[i] == base + i / 2 + i % 2 * N
        } else {
            a[i] == base + 2 * i
        }
    }
    panics if false
{
    let mut a = [0usize; N];
    for i in 0..N
        invariant forall j in 0..i {
            if kind == 0 {
                a[j] == base - j * down
            } else if kind == 1 {
                a[j] == (base + j * up) % N
            } else if kind == 2 {
                a[j] == base + j / 2 + j % 2 * N
            } else {
                a[j] == base + 2 * j
            }
        }
    {
        a[i] = if kind == 0 {
            base - i * down
        } else if kind == 1 {
            (base + i * up) % N
        } else if kind == 2 {
            base + i / 2 + i % 2 * N
        } else {
            base + 2 * i
        };
    }
    return a;
}

/// Packs active lanes of `v` contiguously from lane `0`, filling remaining positions from `fill`.
@intrinsic("simd.compress")
pub const fn compress<T: SimdElement, const N: usize>(m: Mask<N>, v: Simd<T, N>, fill: Simd<T, N>) Simd<T, N>;

/// Scatters contiguous lanes of `packed` into active lanes of `m`, filling inactive lanes from `fill`.
@intrinsic("simd.expand")
pub const fn expand<T: SimdElement, const N: usize>(m: Mask<N>, packed: Simd<T, N>, fill: Simd<T, N>) Simd<T, N>;

/// Wrapping sum of all integer lanes modulo `2^W`.
@intrinsic("simd.reduce_add")
pub const fn reduce_add<T: SimdInt, const N: usize>(v: Simd<T, N>) T;

/// Wrapping product of all integer lanes modulo `2^W`.
@intrinsic("simd.reduce_mul")
pub const fn reduce_mul<T: SimdInt, const N: usize>(v: Simd<T, N>) T;

/// Exact sum of all integer lanes, or `None` on overflow.
pub const fn reduce_add_checked<T: SimdInt, const N: usize>(v: Simd<T, N>) Option<T>
    panics if false
{
    if reduce_add_overflows(v) {
        return None;
    }
    return Some(reduce_add(v));
}

/// Exact product of all integer lanes, or `None` on overflow.
pub const fn reduce_mul_checked<T: SimdInt, const N: usize>(v: Simd<T, N>) Option<T>
    panics if false
{
    if reduce_mul_overflows(v) {
        return None;
    }
    return Some(reduce_mul(v));
}

@intrinsic("simd.reduce_add_overflows")
const fn reduce_add_overflows<T: SimdInt, const N: usize>(v: Simd<T, N>) bool;

@intrinsic("simd.reduce_mul_overflows")
const fn reduce_mul_overflows<T: SimdInt, const N: usize>(v: Simd<T, N>) bool;

/// Left-to-right float sum `((-0.0 + v[0]) + v[1]) + ... + v[N - 1]`.
@intrinsic("simd.reduce_add_ordered")
pub const fn reduce_add_ordered<T: SimdFloat, const N: usize>(v: Simd<T, N>) T;

/// Left-to-right float product `((1.0 * v[0]) * v[1]) * ... * v[N - 1]`.
@intrinsic("simd.reduce_mul_ordered")
pub const fn reduce_mul_ordered<T: SimdFloat, const N: usize>(v: Simd<T, N>) T;

/// Pairwise tree float sum reducing halves (`v[i] + v[i + N / 2]`) until one scalar remains.
@intrinsic("simd.reduce_add_tree")
pub const fn reduce_add_tree<T: SimdFloat, const N: usize>(v: Simd<T, N>) T;

/// Pairwise tree float product reducing halves until one scalar remains.
@intrinsic("simd.reduce_mul_tree")
pub const fn reduce_mul_tree<T: SimdFloat, const N: usize>(v: Simd<T, N>) T;

/// Returns the smallest integer lane.
@intrinsic("simd.reduce_min")
pub const fn reduce_min<T: SimdInt, const N: usize>(v: Simd<T, N>) T;

/// Returns the largest integer lane.
@intrinsic("simd.reduce_max")
pub const fn reduce_max<T: SimdInt, const N: usize>(v: Simd<T, N>) T;

/// Reduces float lanes with `min_num` (returns NaN only if every lane is NaN).
@intrinsic("simd.reduce_min_num")
pub const fn reduce_min_num<T: SimdFloat, const N: usize>(v: Simd<T, N>) T;

/// Reduces float lanes with `max_num` (returns NaN only if every lane is NaN).
@intrinsic("simd.reduce_max_num")
pub const fn reduce_max_num<T: SimdFloat, const N: usize>(v: Simd<T, N>) T;

/// Reduces float lanes with `minimum` (returns NaN if any lane is NaN).
@intrinsic("simd.reduce_minimum")
pub const fn reduce_minimum<T: SimdFloat, const N: usize>(v: Simd<T, N>) T;

/// Reduces float lanes with `maximum` (returns NaN if any lane is NaN).
@intrinsic("simd.reduce_maximum")
pub const fn reduce_maximum<T: SimdFloat, const N: usize>(v: Simd<T, N>) T;

/// Bitwise AND across all integer lanes.
@intrinsic("simd.reduce_and")
pub const fn reduce_and<T: SimdInt, const N: usize>(v: Simd<T, N>) T;

/// Bitwise OR across all integer lanes.
@intrinsic("simd.reduce_or")
pub const fn reduce_or<T: SimdInt, const N: usize>(v: Simd<T, N>) T;

/// Bitwise XOR across all integer lanes.
@intrinsic("simd.reduce_xor")
pub const fn reduce_xor<T: SimdInt, const N: usize>(v: Simd<T, N>) T;

/// Returns the lowest lane index holding the minimum integer value.
@intrinsic("simd.arg_min")
pub const fn arg_min<T: SimdInt, const N: usize>(v: Simd<T, N>) usize;

/// Returns the lowest lane index holding the maximum integer value.
@intrinsic("simd.arg_max")
pub const fn arg_max<T: SimdInt, const N: usize>(v: Simd<T, N>) usize;

/// Returns the lowest lane index holding the smallest non-NaN float (`-0.0 < +0.0`), or `None` if all lanes are NaN.
pub const fn arg_min_num<T: SimdFloat, const N: usize>(v: Simd<T, N>) Option<usize>
    panics if false
{
    let i = arg_min_lane(v);
    if i == N {
        return None;
    }
    return Some(i);
}

/// Returns the lowest lane index holding the largest non-NaN float (`+0.0 > -0.0`), or `None` if all lanes are NaN.
pub const fn arg_max_num<T: SimdFloat, const N: usize>(v: Simd<T, N>) Option<usize>
    panics if false
{
    let i = arg_max_lane(v);
    if i == N {
        return None;
    }
    return Some(i);
}

@intrinsic("simd.arg_min_num")
const fn arg_min_lane<T: SimdFloat, const N: usize>(v: Simd<T, N>) usize;

@intrinsic("simd.arg_max_num")
const fn arg_max_lane<T: SimdFloat, const N: usize>(v: Simd<T, N>) usize;

/// Computes the dot product of `a` and `b` accumulated in wider-or-equal type `A` (wrapping for ints, ordered sum for floats).
pub const fn dot<A: SimdElement, T: SimdElement, const N: usize>(a: Simd<T, N>, b: Simd<T, N>) A
    panics if false
{
    static_assert(sizeof(A) >= sizeof(T) && type_info::<A>().kind == type_info::<f64>().kind == (type_info::<T>().kind == type_info::<
        f64
    >().kind), "dot: A must be a type of the same kind as T, at least as wide");
    return dot_lanes::<A>(a, b);
}

@intrinsic("simd.dot")
const fn dot_lanes<A: SimdElement, T: SimdElement, const N: usize>(a: Simd<T, N>, b: Simd<T, N>) A;

/// Widening lane-wise sum into `(lo, hi)` of double-width same-signedness type `W` (`N >= 4`).
pub const fn widening_add<W: SimdInt, T: SimdInt, const N: usize>(a: Simd<T, N>, b: Simd<T, N>) (
    Simd<W, {N / 2}>,
    Simd<W, {N / 2}>
)
    panics if false
{
    static_assert(N >= 4 && sizeof(W) == 2 * sizeof(T) && type_info::<W>().kind == type_info::<T>().kind, "widening_add: W must be an integer type of T's signedness with twice the width, and N >= 4");
    return (widen_add_lo::<W>(a, b), widen_add_hi::<W>(a, b));
}

/// Widening lane-wise product into `(lo, hi)` of double-width same-signedness type `W` (`N >= 4`).
pub const fn widening_mul<W: SimdInt, T: SimdInt, const N: usize>(a: Simd<T, N>, b: Simd<T, N>) (
    Simd<W, {N / 2}>,
    Simd<W, {N / 2}>
)
    panics if false
{
    static_assert(N >= 4 && sizeof(W) == 2 * sizeof(T) && type_info::<W>().kind == type_info::<T>().kind, "widening_mul: W must be an integer type of T's signedness with twice the width, and N >= 4");
    return (widen_mul_lo::<W>(a, b), widen_mul_hi::<W>(a, b));
}

/// Widening sum of adjacent lane pairs (`a[2*i] + a[2*i + 1]`) in double-width type `W` (`N >= 4`).
pub const fn pairwise_add_widen<W: SimdInt, T: SimdInt, const N: usize>(a: Simd<T, N>) Simd<W, {N / 2}>
    panics if false
{
    static_assert(N >= 4 && sizeof(W) == 2 * sizeof(T) && type_info::<W>().kind == type_info::<T>().kind, "pairwise_add_widen: W must be an integer type of T's signedness with twice the width, and N >= 4");
    return pairwise_add_widen_lanes::<W>(a);
}

/// Pairwise widening multiply-add of adjacent lanes modulo `2^bits(W)` (`N >= 4`).
pub const fn pairwise_dot<W: SimdInt, T: SimdInt, const N: usize>(a: Simd<T, N>, b: Simd<T, N>) Simd<W, {N / 2}>
    panics if false
{
    static_assert(N >= 4 && sizeof(W) == 2 * sizeof(T) && type_info::<W>().kind == type_info::<T>().kind, "pairwise_dot: W must be an integer type of T's signedness with twice the width, and N >= 4");
    return pairwise_dot_lanes::<W>(a, b);
}

/// Four-way 8-bit dot-product accumulate into `acc` modulo `2^32` (`A`, `B` in `{i8, u8}`, `N >= 8`).
pub const fn dot4_add<A: SimdInt, B: SimdInt, const N: usize>(acc: Simd<i32, {N / 4}>, a: Simd<A, N>, b: Simd<B, N>) Simd<
    i32,
    {N / 4}
>
    panics if false
{
    static_assert(N >= 8 && sizeof(A) == 1 && sizeof(B) == 1, "dot4_add: A and B must be 8-bit integer types (i8 or u8), and N >= 8");
    return dot4_add_lanes(acc, a, b);
}

@intrinsic("simd.widen_add_lo")
const fn widen_add_lo<W: SimdInt, T: SimdInt, const N: usize>(a: Simd<T, N>, b: Simd<T, N>) Simd<W, {N / 2}>;

@intrinsic("simd.widen_add_hi")
const fn widen_add_hi<W: SimdInt, T: SimdInt, const N: usize>(a: Simd<T, N>, b: Simd<T, N>) Simd<W, {N / 2}>;

@intrinsic("simd.widen_mul_lo")
const fn widen_mul_lo<W: SimdInt, T: SimdInt, const N: usize>(a: Simd<T, N>, b: Simd<T, N>) Simd<W, {N / 2}>;

@intrinsic("simd.widen_mul_hi")
const fn widen_mul_hi<W: SimdInt, T: SimdInt, const N: usize>(a: Simd<T, N>, b: Simd<T, N>) Simd<W, {N / 2}>;

@intrinsic("simd.pairwise_add_widen")
const fn pairwise_add_widen_lanes<W: SimdInt, T: SimdInt, const N: usize>(a: Simd<T, N>) Simd<W, {N / 2}>;

@intrinsic("simd.pairwise_dot")
const fn pairwise_dot_lanes<W: SimdInt, T: SimdInt, const N: usize>(a: Simd<T, N>, b: Simd<T, N>) Simd<W, {N / 2}>;

@intrinsic("simd.dot4_add")
const fn dot4_add_lanes<A: SimdInt, B: SimdInt, const N: usize>(acc: Simd<i32, {N / 4}>, a: Simd<A, N>, b: Simd<B, N>) Simd<
    i32,
    {N / 4}
>;

/// Loads `s[start + i]` where in bounds and takes `fallback[i]` past the end; never panics.
@intrinsic("simd.load_or")
pub const fn load_or<T: SimdElement, const N: usize>(s: []T, start: usize, fallback: Simd<T, N>) Simd<T, N>;

/// Loads `s[start + i]` for active lanes in `m` and takes `fallback[i]` for inactive lanes.
///
/// Panics: if any active lane is out of bounds of `s`.
@intrinsic("simd.load_masked")
pub const fn load_masked<T: SimdElement, const N: usize>(s: []T, start: usize, m: Mask<N>, fallback: Simd<T, N>) Simd<
    T,
    N
>;

/// Stores active lanes of `v` into `s[start + i]`.
///
/// Panics: before any write if any active lane is out of bounds of `s`.
@intrinsic("simd.store_masked")
pub const fn store_masked<T: SimdElement, const N: usize>(s: []mut T, start: usize, m: Mask<N>, v: Simd<T, N>);

/// Gathers `s[idx[i]]` for active lanes in `m` and takes `fallback[i]` for inactive lanes.
///
/// Panics: if any active index is out of bounds of `s`.
@always_inline
pub const fn gather<T: SimdElement, I: SimdInt, const N: usize>(
    s: []T,
    idx: Simd<I, N>,
    m: Mask<N>,
    fallback: Simd<T, N>,
) Simd<T, N> {
    static_assert(sizeof(I) >= 4 && type_info::<I>().kind == type_info::<u8>().kind, "gather: the indexes must be u32 or u64");
    return gather_lanes(s, idx, m, fallback);
}

/// Unchecked form of [`gather`].
///
/// Safety: every active index in `idx` must be `< s.len()`.
@always_inline
pub unsafe const fn gather_unchecked<T: SimdElement, I: SimdInt, const N: usize>(
    s: []T,
    idx: Simd<I, N>,
    m: Mask<N>,
    fallback: Simd<T, N>,
) Simd<T, N> {
    static_assert(sizeof(I) >= 4 && type_info::<I>().kind == type_info::<u8>().kind, "gather_unchecked: the indexes must be u32 or u64");
    return gather_unchecked_lanes(s, idx, m, fallback);
}

@intrinsic("simd.gather_unchecked")
unsafe const fn gather_unchecked_lanes<T: SimdElement, I: SimdInt, const N: usize>(
    s: []T,
    idx: Simd<I, N>,
    m: Mask<N>,
    fallback: Simd<T, N>,
) Simd<T, N>;

/// Scatters active lanes of `v` into `s[idx[i]]` in lane order (highest lane wins on duplicate indices).
///
/// Panics: before any write if any active index is out of bounds of `s`.
@always_inline
pub const fn scatter<T: SimdElement, I: SimdInt, const N: usize>(s: []mut T, idx: Simd<I, N>, m: Mask<N>, v: Simd<T, N>) {
    static_assert(sizeof(I) >= 4 && type_info::<I>().kind == type_info::<u8>().kind, "scatter: the indexes must be u32 or u64");
    scatter_lanes(s, idx, m, v);
}

@intrinsic("simd.gather")
const fn gather_lanes<T: SimdElement, I: SimdInt, const N: usize>(
    s: []T,
    idx: Simd<I, N>,
    m: Mask<N>,
    fallback: Simd<T, N>,
) Simd<T, N>;

@intrinsic("simd.scatter")
const fn scatter_lanes<T: SimdElement, I: SimdInt, const N: usize>(
    s: []mut T,
    idx: Simd<I, N>,
    m: Mask<N>,
    v: Simd<T, N>,
);

/// Stores active lanes of `v` contiguously into `s[start..start + count]` and returns `count`.
///
/// Elements in `s[start + count..min(start + N, s.len())]` may be overwritten with unspecified values.
///
/// Panics: before any write if `start + count > s.len()`.
@intrinsic("simd.compress_store")
pub const fn compress_store<T: SimdElement, const N: usize>(s: []mut T, start: usize, m: Mask<N>, v: Simd<T, N>) usize;

/// Loads `*p[i]` for active lanes in `m` and takes `fallback[i]` for inactive lanes.
///
/// Safety: every active lane pointer in `p` must be readable.
@intrinsic("simd.gather_ptr")
pub unsafe const fn gather_ptr<T: SimdElement, const N: usize>(p: [*const T; N], m: Mask<N>, fallback: Simd<T, N>) Simd<
    T,
    N
>;

/// Stores active lane `i` of `v` to `*p[i]` in lane order.
///
/// Safety: every active lane pointer in `p` must be writable.
@intrinsic("simd.scatter_ptr")
pub unsafe const fn scatter_ptr<T: SimdElement, const N: usize>(p: [*mut T; N], m: Mask<N>, v: Simd<T, N>);

/// Loads `p[i]` for active lanes in `m` and takes `fallback[i]` for inactive lanes.
///
/// Safety: `p + i` must be readable for every active lane `i`.
@intrinsic("simd.load_masked_ptr")
pub unsafe const fn load_masked_ptr<T: SimdElement, const N: usize>(p: *const T, m: Mask<N>, fallback: Simd<T, N>) Simd<
    T,
    N
>;

/// Stores active lane `i` of `v` to `p[i]`.
///
/// Safety: `p + i` must be writable for every active lane `i`.
@intrinsic("simd.store_masked_ptr")
pub unsafe const fn store_masked_ptr<T: SimdElement, const N: usize>(p: *mut T, m: Mask<N>, v: Simd<T, N>);

extend<const N: usize> Mask<N> {
    /// Broadcasts `b` into every lane of the mask.
    @always_inline
    pub const fn splat(b: bool) Self
        ensures |r| !b ==> r as u64 == 0
        ensures |r| b ==> r as u64 == ~0u64 >> (64 - N) as u64
        panics if false
    {
        if b {
            return (~0u64 >> (64 - N) as u64) as Self;
        }
        return 0u64 as Self;
    }

    /// Constructs a mask from boolean lane array `a`.
    pub const fn from_array(a: [bool; N]) Self
        panics if false
    {
        let mut bits: u64 = 0;
        for i in 0..N {
            if a[i] {
                bits |= 1u64 << i as u64;
            }
        }
        return bits as Self;
    }

    /// Copies mask lanes into a boolean array.
    pub const fn to_array(self: Self) [bool; N]
        ensures |r| forall i in 0..N { r[i] == self.get(i) }
        panics if false
    {
        let mut a = [false; N];
        let bits = self as u64;
        for i in 0..N
            invariant forall j in 0..i { a[j] == self.get(j) }
        {
            a[i] = (bits >> i as u64 & 1) != 0;
        }
        return a;
    }

    /// Returns lane `i`.
    ///
    /// Panics: if `i >= N`.
    pub const fn get(self: &Self, i: usize) bool
        panics if i >= N
    {
        if i >= N {
            panic("Mask::get: index out of bounds");
        }
        return ((*self) as u64 >> i as u64 & 1) != 0;
    }

    /// Sets lane `i` to `b`.
    ///
    /// Panics: if `i >= N`.
    pub const fn set(self: &mut Self, i: usize, b: bool)
        ensures self.get(i) == b
        panics if i >= N
    {
        if i >= N {
            panic("Mask::set: index out of bounds");
        }
        let bit = 1u64 << i as u64;
        let bits = (*self) as u64;
        let nb = if b {
            bits | bit
        } else {
            bits & ~bit
        };
        *self = nb as Self;
    }

    /// Returns `true` if at least one lane is set.
    pub const fn any(self: Self) bool
        ensures |r| r == exists i in 0..N { self.get(i) }
        panics if false
    {
        return self as u64 != 0;
    }

    /// Returns `true` if every lane is set.
    pub const fn all(self: Self) bool
        ensures |r| r == forall i in 0..N { self.get(i) }
        panics if false
    {
        return self as u64 == ~0u64 >> (64 - N) as u64;
    }

    /// Returns `true` if no lane is set.
    pub const fn none(self: Self) bool
        ensures |r| r == forall i in 0..N { !self.get(i) }
        panics if false
    {
        return self as u64 == 0;
    }

    /// Returns the number of set lanes.
    pub const fn count(self: Self) usize
        ensures |r| r <= 64
        panics if false
    {
        return (self as u64).count_ones();
    }

    /// Returns the lowest set lane index, or `None` if all lanes are clear.
    pub const fn first_set(self: Self) Option<usize>
        ensures |r| switch r {
            Some(i) => i < 64,
            None => self as u64 == 0,
        }
        panics if false
    {
        let bits = self as u64;
        if bits == 0 {
            return None;
        }
        return Some(bits.trailing_zeros());
    }

    /// Returns the highest set lane index, or `None` if all lanes are clear.
    pub const fn last_set(self: Self) Option<usize>
        ensures |r| switch r {
            Some(i) => i < 64,
            None => self as u64 == 0,
        }
        panics if false
    {
        let bits = self as u64;
        if bits == 0 {
            return None;
        }
        return Some(63 - bits.leading_zeros());
    }

    /// Packs lanes into a `u64` bitmask (lane `i` at bit `i`, bits `>= N` zero).
    pub const fn to_bits(self: Self) u64
        ensures |r| r == self as u64
        ensures |r| forall i in 0..N { (r >> i as u64 & 1) != 0 == self.get(i) }
        panics if false
    {
        return self as u64;
    }

    /// Builds a mask from the low `N` bits of `b`, ignoring bits `>= N`.
    pub const fn from_bits_truncate(b: u64) Self
        panics if false
    {
        return (b & ~0u64 >> (64 - N) as u64) as Self;
    }

    /// Selects lane `i` from `when_true` if lane `i` is set, else from `when_false`.
    @intrinsic("simd.choose")
    pub const fn choose<T: SimdElement>(self: Self, when_true: Simd<T, N>, when_false: Simd<T, N>) Simd<T, N>;

    /// Builds a mask from `b`, or returns `None` if any bit at position `>= N` is set.
    pub const fn from_bits(b: u64) Option<Mask<N>>
        ensures |r| switch r {
            Some(_) => (b & ~(~0u64 >> (64 - N) as u64)) == 0,
            None => (b & ~(~0u64 >> (64 - N) as u64)) != 0,
        }
        panics if false
    {
        if (b & ~(~0u64 >> (64 - N) as u64)) != 0 {
            return None;
        }
        return Some(b as Self);
    }
}

extend<const N: usize> Mask<N> as Eq {
    spec fn equiv(self: &Self, other: &Self) bool {
        return (*self) as u64 == (*other) as u64;
    }

    pub fn eq(self: &Self, other: &Self) bool
        ensures |r| r == self.equiv(other)
        panics if false
    {
        return (*self) as u64 == (*other) as u64;
    }

    pub fn ne(self: &Self, other: &Self) bool
        ensures |r| r == !self.equiv(other)
        panics if false
    {
        return (*self) as u64 != (*other) as u64;
    }

    lemma equiv_refl(a: &Self) {}

    lemma equiv_sym(a: &Self, b: &Self) {}

    lemma equiv_trans(a: &Self, b: &Self, c: &Self) {}
}

extend<const N: usize> Mask<N> as BitAnd {
    type Output = Mask<N>;
    @intrinsic("simd.and")
    pub fn bit_and(self: &Self, other: &Self) Mask<N>;
}

extend<const N: usize> Mask<N> as BitOr {
    type Output = Mask<N>;
    @intrinsic("simd.or")
    pub fn bit_or(self: &Self, other: &Self) Mask<N>;
}

extend<const N: usize> Mask<N> as BitXor {
    type Output = Mask<N>;
    @intrinsic("simd.xor")
    pub fn bit_xor(self: &Self, other: &Self) Mask<N>;
}

extend<const N: usize> Mask<N> as BitNot {
    type Output = Mask<N>;
    @intrinsic("simd.not")
    pub fn bit_not(self: &Self) Mask<N>;
}

/// Compiler SIMD operation table tags used by `@simd_impl` lowerings inside `std`.
///
/// Variant names and order must match the compiler operation table.
pub enum Op {
    /// SIMD lowering operation `Add`.
    Add,
    /// SIMD lowering operation `Sub`.
    Sub,
    /// SIMD lowering operation `Mul`.
    Mul,
    /// SIMD lowering operation `Div`.
    Div,
    /// SIMD lowering operation `Rem`.
    Rem,
    /// SIMD lowering operation `And`.
    And,
    /// SIMD lowering operation `Or`.
    Or,
    /// SIMD lowering operation `Xor`.
    Xor,
    /// SIMD lowering operation `Shl`.
    Shl,
    /// SIMD lowering operation `Shr`.
    Shr,
    /// SIMD lowering operation `Neg`.
    Neg,
    /// SIMD lowering operation `Not`.
    Not,
    /// SIMD lowering operation `Cast`.
    Cast,
    /// SIMD lowering operation `Iota`.
    Iota,
    /// SIMD lowering operation `CmpEq`.
    CmpEq,
    /// SIMD lowering operation `CmpNe`.
    CmpNe,
    /// SIMD lowering operation `CmpLt`.
    CmpLt,
    /// SIMD lowering operation `CmpLe`.
    CmpLe,
    /// SIMD lowering operation `CmpGt`.
    CmpGt,
    /// SIMD lowering operation `CmpGe`.
    CmpGe,
    /// SIMD lowering operation `Choose`.
    Choose,
    /// SIMD lowering operation `WrappingAdd`.
    WrappingAdd,
    /// SIMD lowering operation `WrappingSub`.
    WrappingSub,
    /// SIMD lowering operation `WrappingMul`.
    WrappingMul,
    /// SIMD lowering operation `WrappingNeg`.
    WrappingNeg,
    /// SIMD lowering operation `WrappingShl`.
    WrappingShl,
    /// SIMD lowering operation `WrappingShr`.
    WrappingShr,
    /// SIMD lowering operation `OverflowAdd`.
    OverflowAdd,
    /// SIMD lowering operation `OverflowSub`.
    OverflowSub,
    /// SIMD lowering operation `OverflowMul`.
    OverflowMul,
    /// SIMD lowering operation `SaturatingAdd`.
    SaturatingAdd,
    /// SIMD lowering operation `SaturatingSub`.
    SaturatingSub,
    /// SIMD lowering operation `Min`.
    Min,
    /// SIMD lowering operation `Max`.
    Max,
    /// SIMD lowering operation `Abs`.
    Abs,
    /// SIMD lowering operation `WrappingAbs`.
    WrappingAbs,
    /// SIMD lowering operation `AbsDiff`.
    AbsDiff,
    /// SIMD lowering operation `LeadingZeros`.
    LeadingZeros,
    /// SIMD lowering operation `TrailingZeros`.
    TrailingZeros,
    /// SIMD lowering operation `CountOnes`.
    CountOnes,
    /// SIMD lowering operation `RotateLeft`.
    RotateLeft,
    /// SIMD lowering operation `RotateRight`.
    RotateRight,
    /// SIMD lowering operation `ReverseBits`.
    ReverseBits,
    /// SIMD lowering operation `SwapBytes`.
    SwapBytes,
    /// SIMD lowering operation `Copysign`.
    Copysign,
    /// SIMD lowering operation `Minimum`.
    Minimum,
    /// SIMD lowering operation `Maximum`.
    Maximum,
    /// SIMD lowering operation `Sqrt`.
    Sqrt,
    /// SIMD lowering operation `Ceil`.
    Ceil,
    /// SIMD lowering operation `Floor`.
    Floor,
    /// SIMD lowering operation `Trunc`.
    Trunc,
    /// SIMD lowering operation `RoundEven`.
    RoundEven,
    /// SIMD lowering operation `Fma`.
    Fma,
    /// SIMD lowering operation `IsNan`.
    IsNan,
    /// SIMD lowering operation `IsInfinite`.
    IsInfinite,
    /// SIMD lowering operation `IsFinite`.
    IsFinite,
    /// SIMD lowering operation `IsNormal`.
    IsNormal,
    /// SIMD lowering operation `IsSubnormal`.
    IsSubnormal,
    /// SIMD lowering operation `IsSignNegative`.
    IsSignNegative,
    /// SIMD lowering operation `CastChanged`.
    CastChanged,
    /// SIMD lowering operation `Narrow`.
    Narrow,
    /// SIMD lowering operation `NarrowSaturating`.
    NarrowSaturating,
    /// SIMD lowering operation `Bitcast`.
    Bitcast,
    /// SIMD lowering operation `LowHalf`.
    LowHalf,
    /// SIMD lowering operation `HighHalf`.
    HighHalf,
    /// SIMD lowering operation `Concat`.
    Concat,
    /// SIMD lowering operation `Load`.
    Load,
    /// SIMD lowering operation `Store`.
    Store,
    /// SIMD lowering operation `LoadRaw`.
    LoadRaw,
    /// SIMD lowering operation `StoreRaw`.
    StoreRaw,
    /// SIMD lowering operation `Swizzle`.
    Swizzle,
    /// SIMD lowering operation `Shuffle`.
    Shuffle,
    /// SIMD lowering operation `SwizzleOrZero`.
    SwizzleOrZero,
    /// SIMD lowering operation `SwizzleOob`.
    SwizzleOob,
    /// SIMD lowering operation `Compress`.
    Compress,
    /// SIMD lowering operation `Expand`.
    Expand,
    /// SIMD lowering operation `ReduceAdd`.
    ReduceAdd,
    /// SIMD lowering operation `ReduceMul`.
    ReduceMul,
    /// SIMD lowering operation `ReduceAddOrdered`.
    ReduceAddOrdered,
    /// SIMD lowering operation `ReduceMulOrdered`.
    ReduceMulOrdered,
    /// SIMD lowering operation `ReduceAddTree`.
    ReduceAddTree,
    /// SIMD lowering operation `ReduceMulTree`.
    ReduceMulTree,
    /// SIMD lowering operation `ReduceAddOverflows`.
    ReduceAddOverflows,
    /// SIMD lowering operation `ReduceMulOverflows`.
    ReduceMulOverflows,
    /// SIMD lowering operation `ReduceMin`.
    ReduceMin,
    /// SIMD lowering operation `ReduceMax`.
    ReduceMax,
    /// SIMD lowering operation `ReduceMinNum`.
    ReduceMinNum,
    /// SIMD lowering operation `ReduceMaxNum`.
    ReduceMaxNum,
    /// SIMD lowering operation `ReduceMinimum`.
    ReduceMinimum,
    /// SIMD lowering operation `ReduceMaximum`.
    ReduceMaximum,
    /// SIMD lowering operation `ReduceAnd`.
    ReduceAnd,
    /// SIMD lowering operation `ReduceOr`.
    ReduceOr,
    /// SIMD lowering operation `ReduceXor`.
    ReduceXor,
    /// SIMD lowering operation `ArgMin`.
    ArgMin,
    /// SIMD lowering operation `ArgMax`.
    ArgMax,
    /// SIMD lowering operation `ArgMinNum`.
    ArgMinNum,
    /// SIMD lowering operation `ArgMaxNum`.
    ArgMaxNum,
    /// SIMD lowering operation `Dot`.
    Dot,
    /// SIMD lowering operation `LoadOr`.
    LoadOr,
    /// SIMD lowering operation `LoadMasked`.
    LoadMasked,
    /// SIMD lowering operation `StoreMasked`.
    StoreMasked,
    /// SIMD lowering operation `Gather`.
    Gather,
    /// SIMD lowering operation `Scatter`.
    Scatter,
    /// SIMD lowering operation `CompressStore`.
    CompressStore,
    /// SIMD lowering operation `GatherUnchecked`.
    GatherUnchecked,
    /// SIMD lowering operation `GatherPtr`.
    GatherPtr,
    /// SIMD lowering operation `ScatterPtr`.
    ScatterPtr,
    /// SIMD lowering operation `LoadMaskedPtr`.
    LoadMaskedPtr,
    /// SIMD lowering operation `StoreMaskedPtr`.
    StoreMaskedPtr,
    /// SIMD lowering operation `CmpEqLanes`.
    CmpEqLanes,
    /// SIMD lowering operation `CmpNeLanes`.
    CmpNeLanes,
    /// SIMD lowering operation `CmpLtLanes`.
    CmpLtLanes,
    /// SIMD lowering operation `CmpLeLanes`.
    CmpLeLanes,
    /// SIMD lowering operation `CmpGtLanes`.
    CmpGtLanes,
    /// SIMD lowering operation `CmpGeLanes`.
    CmpGeLanes,
    /// SIMD lowering operation `ChooseLanes`.
    ChooseLanes,
    /// SIMD lowering operation `LanesToMask`.
    LanesToMask,
    /// SIMD lowering operation `MaskToLanes`.
    MaskToLanes,
    /// SIMD lowering operation `AnyLanes`.
    AnyLanes,
    /// SIMD lowering operation `AllLanes`.
    AllLanes,
    /// SIMD lowering operation `ShlScalar`.
    ShlScalar,
    /// SIMD lowering operation `ShrScalar`.
    ShrScalar,
    /// SIMD lowering operation `Swizzle2OrZero`.
    Swizzle2OrZero,
    /// SIMD lowering operation `Swizzle2Oob`.
    Swizzle2Oob,
    /// SIMD lowering operation `WidenAddLo`.
    WidenAddLo,
    /// SIMD lowering operation `WidenAddHi`.
    WidenAddHi,
    /// SIMD lowering operation `WidenMulLo`.
    WidenMulLo,
    /// SIMD lowering operation `WidenMulHi`.
    WidenMulHi,
    /// SIMD lowering operation `PairwiseAddWiden`.
    PairwiseAddWiden,
    /// SIMD lowering operation `PairwiseDot`.
    PairwiseDot,
    /// SIMD lowering operation `Dot4Add`.
    Dot4Add,
    /// SIMD lowering operation `ApproxMin`.
    ApproxMin,
    /// SIMD lowering operation `ApproxMax`.
    ApproxMax,
    /// SIMD lowering operation `ApproxMulAdd`.
    ApproxMulAdd,
    /// SIMD lowering operation `ApproxMulSub`.
    ApproxMulSub,
    /// SIMD lowering operation `ApproxRcp`.
    ApproxRcp,
    /// SIMD lowering operation `ApproxRcpNr`.
    ApproxRcpNr,
    /// SIMD lowering operation `ApproxRsqrt`.
    ApproxRsqrt,
    /// SIMD lowering operation `ApproxRsqrtNr`.
    ApproxRsqrtNr,
    /// SIMD lowering operation `ApproxTrunc`.
    ApproxTrunc,
    /// SIMD lowering operation `ApproxReduceMin`.
    ApproxReduceMin,
    /// SIMD lowering operation `ApproxReduceMax`.
    ApproxReduceMax,
    /// SIMD lowering operation `ApproxReduceAdd`.
    ApproxReduceAdd,
    /// SIMD lowering operation `ApproxReduceMul`.
    ApproxReduceMul,
    /// SIMD lowering operation `ApproxSwizzle`.
    ApproxSwizzle,
}
