// Unsigned integer (`u8`..`usize`) checked, overflowing, bit, and radix methods.
import std::spec::seq as *;

extend u8 {
    /// Returns `true` if `self` has exactly one set bit (`false` for `0`).
    pub const fn is_power_of_two(self: u8) bool
        ensures |r| r == (self != 0 && (self & self - 1) == 0)
    {
        return self != 0 && (self & self - 1) == 0;
    }
    /// Returns the larger of `self` and `other`.
    pub const fn max(self: u8, other: u8) u8 {
        if self > other {
            return self;
        }
        return other;
    }
    /// Clamps `self` into `[min, max]`.
    ///
    /// Panics: if `min > max`.
    pub const fn clamp(self: u8, min: u8, max: u8) u8 {
        if self < min {
            return min;
        }
        if self > max {
            return max;
        }
        return self;
    }
    /// Returns `(wrapping_add(rhs), overflowed)`.
    pub const fn overflowing_add(self: u8, rhs: u8) (u8, bool)
        ensures |r| r.0 == self.wrapping_add(rhs) && r.1 == self as int + rhs as int > u8::MAX as int
        ensures |r| !r.1 ==> r.0 as int == self as int + rhs as int
    {
        let r = self.wrapping_add(rhs);
        return (r, r < self);
    }
    /// Returns `(wrapping_sub(rhs), borrowed)`.
    pub const fn overflowing_sub(self: u8, rhs: u8) (u8, bool)
        ensures |r| r.0 == self.wrapping_sub(rhs) && r.1 == self < rhs
        ensures |r| !r.1 ==> r.0 as int == self as int - rhs as int
    {
        return (self.wrapping_sub(rhs), rhs > self);
    }
    /// Returns `(wrapping_mul(rhs), overflowed)`.
    pub const fn overflowing_mul(self: u8, rhs: u8) (u8, bool)
        ensures |r| r.0 == self.wrapping_mul(rhs) && r.1 == self as int * rhs as int > u8::MAX as int
        ensures |r| !r.1 ==> r.0 as int == self as int * rhs as int
    {
        let p = unsafe sc_wmul64(self, rhs);
        return (p as u8, p > u8::MAX as u64);
    }
    /// Returns `Some(self + rhs)`, or `None` on overflow.
    pub const fn checked_add(self: u8, rhs: u8) Option<u8>
        ensures |r| switch r {
            None => self as int + rhs as int > u8::MAX as int,
            Some(v) => v as int == self as int + rhs as int,
        }
    {
        let (r, o) = self.overflowing_add(rhs);
        if o {
            return None;
        }
        return Some(r);
    }
    /// Returns `Some(self - rhs)`, or `None` on underflow.
    pub const fn checked_sub(self: u8, rhs: u8) Option<u8>
        ensures |r| switch r {
            None => self < rhs,
            Some(v) => v as int == self as int - rhs as int,
        }
    {
        let (r, o) = self.overflowing_sub(rhs);
        if o {
            return None;
        }
        return Some(r);
    }
    /// Returns `Some(self * rhs)`, or `None` on overflow.
    pub const fn checked_mul(self: u8, rhs: u8) Option<u8>
        ensures |r| switch r {
            None => self as int * rhs as int > u8::MAX as int,
            Some(v) => v as int == self as int * rhs as int,
        }
    {
        let (r, o) = self.overflowing_mul(rhs);
        if o {
            return None;
        }
        return Some(r);
    }
    /// Returns `Some(self / rhs)`, or `None` if `rhs == 0`.
    pub const fn checked_div(self: u8, rhs: u8) Option<u8>
        ensures |r| switch r {
            None => rhs == 0,
            Some(v) => rhs != 0 && v == self / rhs,
        }
    {
        if rhs == 0 {
            return None;
        }
        return Some(self / rhs);
    }
    /// Returns `Some(self % rhs)`, or `None` if `rhs == 0`.
    pub const fn checked_rem(self: u8, rhs: u8) Option<u8>
        ensures |r| switch r {
            None => rhs == 0,
            Some(v) => rhs != 0 && v == self % rhs,
        }
    {
        if rhs == 0 {
            return None;
        }
        return Some(self % rhs);
    }
    /// Returns `Some(0)` if `self == 0`, else `None`.
    pub const fn checked_neg(self: u8) Option<u8>
        ensures |r| switch r {
            None => self != 0,
            Some(v) => self == 0 && v == 0,
        }
    {
        if self != 0 {
            return None;
        }
        return Some(0);
    }
    /// Returns `Some(self << n)`, or `None` if `n >= BITS`.
    pub const fn checked_shl(self: u8, n: u32) Option<u8>
        ensures |r| switch r {
            None => n >= 8,
            Some(v) => n < 8 && v == self.wrapping_shl(n),
        }
    {
        if n >= 8 {
            return None;
        }
        return Some(self.wrapping_shl(n));
    }
    /// Returns `Some(self >> n)`, or `None` if `n >= BITS`.
    pub const fn checked_shr(self: u8, n: u32) Option<u8>
        ensures |r| switch r {
            None => n >= 8,
            Some(v) => n < 8 && v == self.wrapping_shr(n),
        }
    {
        if n >= 8 {
            return None;
        }
        return Some(self.wrapping_shr(n));
    }
    /// Counts clear (`0`) bits.
    pub const fn count_zeros(self: u8) usize {
        return (~self).count_ones();
    }
    /// Counts leading one bits (`u8::BITS` for `MAX`).
    pub const fn leading_ones(self: u8) usize {
        return (~self).leading_zeros();
    }
    /// Counts trailing one bits (`u8::BITS` for `MAX`).
    pub const fn trailing_ones(self: u8) usize {
        return (~self).trailing_zeros();
    }
    /// Reverses the byte order of `self`.
    pub const fn swap_bytes(self: u8) u8 {
        return self;
    }
    /// Reverses the bit order of `self`.
    pub const fn reverse_bits(self: u8) u8 {
        let mut x = self >> 4 | self << 4;
        x = x >> 2 & 0x33 | (x & 0x33) << 2;
        return x >> 1 & 0x55 | (x & 0x55) << 1;
    }
    /// Converts `self` from native endianness to big-endian byte order.
    pub const fn to_be(self: u8) u8 {
        if ENDIAN == Endian::Big {
            return self;
        } else {
            return self.swap_bytes();
        }
    }
    /// Converts `self` from native endianness to little-endian byte order.
    pub const fn to_le(self: u8) u8 {
        if ENDIAN == Endian::Little {
            return self;
        } else {
            return self.swap_bytes();
        }
    }
    /// Converts big-endian value `x` to native endianness.
    pub const fn from_be(x: u8) u8 {
        return x.to_be();
    }
    /// Converts little-endian value `x` to native endianness.
    pub const fn from_le(x: u8) u8 {
        return x.to_le();
    }
    /// Returns the bytes of `self` in big-endian order.
    pub const fn to_be_bytes(self: u8) [u8; 1] {
        return [self];
    }
    /// Returns the bytes of `self` in little-endian order.
    pub const fn to_le_bytes(self: u8) [u8; 1] {
        return [self];
    }
    /// Returns the bytes of `self` in target native byte order.
    pub const fn to_ne_bytes(self: u8) [u8; 1] {
        if ENDIAN == Endian::Big {
            return self.to_be_bytes();
        } else {
            return self.to_le_bytes();
        }
    }
    /// Constructs a value from big-endian bytes `b`.
    pub const fn from_be_bytes(b: [u8; 1]) u8 {
        return b[0];
    }
    /// Constructs a value from little-endian bytes `b`.
    pub const fn from_le_bytes(b: [u8; 1]) u8 {
        return b[0];
    }
    /// Constructs a value from native-endian bytes `b`.
    pub const fn from_ne_bytes(b: [u8; 1]) u8 {
        if ENDIAN == Endian::Big {
            return u8::from_be_bytes(b);
        } else {
            return u8::from_le_bytes(b);
        }
    }
    /// Returns the smallest power of two `>= self` (`1` for `0`); traps or wraps on overflow per build profile.
    pub const fn next_power_of_two(self: u8) u8
        panics if self > 128
        ensures |r| self <= 128 ==> r.is_power_of_two() && r >= self && (self <= 1 ==> r == 1) && (self > 1 ==> r as int < 2 * self as int)
    {
        if self <= 1 {
            return 1;
        }
        let x = self - 1;
        let lz = x.leading_zeros() as u32;
        let e = 8 - 1 - lz;
        shr_eq_one_pow2(x, e);
        pow_int_2_widths();
        let m = 255u8 >> lz as u8;
        if lz > 0 {
            all_ones_shr_u8_ok(lz);
            assert pow_int(2, (8 - lz) as int) == 2 * pow_int(2, e as int) by {};
            return m + 1;
        }
        assert pow_int(2, e as int) == 128 as int by {};
        return m + 1;
    }
    /// Returns the smallest power of two `>= self` (`1` for `0`), or `None` on overflow.
    pub const fn checked_next_power_of_two(self: u8) Option<u8>
        panics if false
        ensures |r| switch r {
            None => self > 128,
            Some(v) => self <= 128 && v.is_power_of_two() && v >= self && (self <= 1 ==> v == 1) && (self > 1 ==> v as int < 2 * self as int),
        }
    {
        if self <= 1 {
            return Some(1);
        }
        let x = self - 1;
        let lz = x.leading_zeros() as u32;
        let e = 8 - 1 - lz;
        shr_eq_one_pow2(x, e);
        pow_int_2_widths();
        let m = 255u8 >> lz as u8;
        if lz == 0 {
            assert pow_int(2, e as int) == 128 as int by {};
            return m.checked_add(1);
        }
        all_ones_shr_u8_ok(lz);
        assert pow_int(2, (8 - lz) as int) == 2 * pow_int(2, e as int) by {};
        return m.checked_add(1);
    }
    /// Raises `self` to `exp` (`0^0 == 1`); traps or wraps on overflow per build profile.
    pub const fn pow(self: u8, exp: u32) u8 {
        if exp == 0 {
            return 1;
        }
        let mut base = self;
        let mut acc: u8 = 1;
        let mut e = exp;
        while e > 1 {
            if (e & 1) == 1 {
                acc = acc * base;
            }
            e = e >> 1;
            base = base * base;
        }
        return acc * base;
    }
    /// Returns the floor integer square root of `self`.
    pub const fn isqrt(self: u8) u8
        panics if false
        ensures |r| r as int * r as int <= self as int && (r as int + 1) * (r as int + 1) > self as int
    {
        let r = (self as u32).isqrt();
        isqrt_lt_bound(r as int, self as int, 256);
        return r as u8;
    }
    /// Returns `floor(log2(self))`.
    ///
    /// Panics: if `self == 0`.
    pub const fn ilog2(self: u8) u32
        panics if self == 0
        ensures |r| r < 8 && pow_int(2, r as int) <= self as int && self as int < pow_int(2, r as int + 1)
    {
        if self == 0 {
            panic("argument of integer logarithm must be positive");
        }
        let r = 8 - 1 - self.leading_zeros() as u32;
        shr_eq_one_pow2(self, r);
        return r;
    }
    /// Returns `floor(log10(self))`.
    ///
    /// Panics: if `self == 0`.
    pub const fn ilog10(self: u8) u32
        panics if self == 0
        ensures |r| pow_int(10, r as int) <= self as int && self as int < pow_int(10, r as int + 1)
    {
        if self == 0 {
            panic("argument of integer logarithm must be positive");
        }
        return ilog10_u64(self);
    }
    /// Returns `floor(log_base(self))`.
    ///
    /// Panics: if `base < 2` or `self == 0`.
    pub const fn ilog(self: u8, base: u8) u32
        panics if base < 2 || self == 0
        ensures |r| pow_int(base as int, r as int) <= self as int && self as int < pow_int(base as int, r as int + 1)
    {
        if base < 2 {
            panic("base of integer logarithm must be at least 2");
        }
        if self == 0 {
            panic("argument of integer logarithm must be positive");
        }
        return ilog_u64(self, base);
    }
    /// Returns exact `|self - other|`.
    pub const fn abs_diff(self: u8, other: u8) u8 {
        if self < other {
            return other - self;
        }
        return self - other;
    }
    /// Computes `(self + rhs) / 2` rounded down without overflow.
    pub const fn midpoint(self: u8, rhs: u8) u8 {
        return (self & rhs) + ((self ^ rhs) >> 1);
    }
    /// Computes `ceil(self / rhs)`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn div_ceil(self: u8, rhs: u8) u8
        panics if rhs == 0
        ensures |r| r as int == (self as int + rhs as int - 1) / rhs as int
    {
        let q = self / rhs;
        div_ceil_eq(self as int, rhs as int);
        if self % rhs > 0 {
            return q + 1;
        }
        return q;
    }
    /// Returns the smallest multiple of `rhs` `>= self`; traps or wraps on overflow per build profile.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn next_multiple_of(self: u8, rhs: u8) u8
        panics if rhs == 0 || self % rhs != 0 && self as int + (rhs - self % rhs) as int > u8::MAX as int
        ensures |r| rhs != 0 && (self % rhs == 0 || self as int + (rhs - self % rhs) as int <= u8::MAX as int) ==> r >= self && r % rhs == 0 && r as int - self as int < rhs as int
    {
        let r = self % rhs;
        if r == 0 {
            return self;
        }
        let d = rhs - r;
        let res = self + d;
        if self <= u8::MAX - d {
            mul_mod_zero((self / rhs) as int + 1, rhs as int);
            assert res as int == ((self / rhs) as int + 1) * rhs as int by {};
        }
        return res;
    }
    /// Returns the smallest multiple of `rhs` `>= self`, or `None` if `rhs == 0` or on overflow.
    pub const fn checked_next_multiple_of(self: u8, rhs: u8) Option<u8>
        panics if false
        ensures |r| switch r {
            None => rhs == 0 || self % rhs != 0 && self as int + (rhs - self % rhs) as int > u8::MAX as int,
            Some(v) => rhs != 0 && v >= self && v % rhs == 0 && v as int - self as int < rhs as int,
        }
    {
        if rhs == 0 {
            return None;
        }
        let r = self % rhs;
        if r == 0 {
            return Some(self);
        }
        let res = self.checked_add(rhs - r);
        switch res {
            Some(v) => {
                mul_mod_zero((self / rhs) as int + 1, rhs as int);
                assert v as int == ((self / rhs) as int + 1) * rhs as int by {};
            },
            None => {},
        }
        return res;
    }
    /// Returns `true` if `self` is a multiple of `rhs` (for `rhs == 0`, true only when `self == 0`).
    pub const fn is_multiple_of(self: u8, rhs: u8) bool
        ensures |r| r == if rhs == 0 {
            self == 0
        } else {
            self % rhs == 0
        }
    {
        if rhs == 0 {
            return self == 0;
        }
        return self % rhs == 0;
    }
    /// Euclidean unsigned division `self / rhs`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn div_euclid(self: u8, rhs: u8) u8 {
        return self / rhs;
    }
    /// Euclidean unsigned remainder `self % rhs`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn rem_euclid(self: u8, rhs: u8) u8 {
        return self % rhs;
    }
    /// Reinterprets the bit pattern as two's-complement `i8`.
    pub const fn cast_signed(self: u8) i8 {
        return self as i8;
    }
    /// Unsigned division `self / rhs`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn wrapping_div(self: u8, rhs: u8) u8 {
        return self / rhs;
    }
    /// Unsigned remainder `self % rhs`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn wrapping_rem(self: u8, rhs: u8) u8 {
        return self % rhs;
    }
    /// Euclidean unsigned division `self / rhs`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn wrapping_div_euclid(self: u8, rhs: u8) u8 {
        return self / rhs;
    }
    /// Euclidean unsigned remainder `self % rhs`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn wrapping_rem_euclid(self: u8, rhs: u8) u8 {
        return self % rhs;
    }
    /// Raises `self` to `exp` modulo `2^BITS`.
    pub const fn wrapping_pow(self: u8, exp: u32) u8 {
        if exp == 0 {
            return 1;
        }
        let mut base = self;
        let mut acc: u8 = 1;
        let mut e = exp;
        while e > 1 {
            if (e & 1) == 1 {
                acc = acc.wrapping_mul(base);
            }
            e = e >> 1;
            base = base.wrapping_mul(base);
        }
        return acc.wrapping_mul(base);
    }
    /// Adds signed offset `rhs` modulo `2^BITS`.
    pub const fn wrapping_add_signed(self: u8, rhs: i8) u8 {
        return self.wrapping_add(rhs as u8);
    }
    /// Returns `(wrapping_neg(), self != 0)`.
    pub const fn overflowing_neg(self: u8) (u8, bool)
        ensures |r| r.0 == self.wrapping_neg() && r.1 == (self != 0)
        ensures |r| !r.1 ==> r.0 == 0
    {
        return (self.wrapping_neg(), self != 0);
    }
    /// Returns `(wrapping_shl(n), n >= BITS)`.
    pub const fn overflowing_shl(self: u8, n: u32) (u8, bool)
        ensures |r| r.0 == self.wrapping_shl(n) && r.1 == n >= 8
    {
        return (self.wrapping_shl(n), n >= 8);
    }
    /// Returns `(wrapping_shr(n), n >= BITS)`.
    pub const fn overflowing_shr(self: u8, n: u32) (u8, bool)
        ensures |r| r.0 == self.wrapping_shr(n) && r.1 == n >= 8
    {
        return (self.wrapping_shr(n), n >= 8);
    }
    /// Returns `(self / rhs, false)`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn overflowing_div(self: u8, rhs: u8) (u8, bool)
        panics if rhs == 0
        ensures |r| r.0 == self / rhs && !r.1
    {
        return (self / rhs, false);
    }
    /// Returns `(self % rhs, false)`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn overflowing_rem(self: u8, rhs: u8) (u8, bool)
        panics if rhs == 0
        ensures |r| r.0 == self % rhs && !r.1
    {
        return (self % rhs, false);
    }
    /// Returns `(self / rhs, false)`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn overflowing_div_euclid(self: u8, rhs: u8) (u8, bool)
        panics if rhs == 0
        ensures |r| r.0 == self / rhs && !r.1
    {
        return (self / rhs, false);
    }
    /// Returns `(self % rhs, false)`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn overflowing_rem_euclid(self: u8, rhs: u8) (u8, bool)
        panics if rhs == 0
        ensures |r| r.0 == self % rhs && !r.1
    {
        return (self % rhs, false);
    }
    /// Returns `(wrapping_pow(exp), overflowed)`.
    pub const fn overflowing_pow(self: u8, exp: u32) (u8, bool)
        ensures |r| r.1 == pow_int(self as int, exp as int) > u8::MAX as int
        ensures |r| !r.1 ==> r.0 as int == pow_int(self as int, exp as int)
    {
        if exp == 0 {
            assert pow_int(self as int, 0) == 1 by {};
            return (1, false);
        }
        let mut base = self;
        let mut acc: u8 = 1;
        let mut e = exp;
        let mut o = false;
        while e > 1
            invariant e >= 1
            invariant !o ==> self != 0 ==> acc >= 1 && base >= 1
            invariant !o ==> self == 0 ==> base == 0
            invariant !o ==> acc as int * pow_int(base as int, e as int) == pow_int(self as int, exp as int)
            invariant o ==> pow_int(self as int, exp as int) > u8::MAX as int
            decreases e
        {
            let was_o = o;
            let old_acc = acc;
            let old_base = base;
            let old_e = e;
            if (e & 1) == 1 {
                let (r, ro) = acc.overflowing_mul(base);
                acc = r;
                o = o || ro;
            }
            e = e >> 1;
            let (sq, so) = base.overflowing_mul(base);
            base = sq;
            o = o || so;
            if !was_o {
                assert (old_e & 1) as int == old_e as int % 2 && e as int == old_e as int / 2 by {};
                if o {
                    pow_int_upow_ovf(old_acc as int, old_base as int, old_e as int, u8::MAX as int);
                } else {
                    pow_int_sq_step(old_acc as int, old_base as int, old_e as int);
                    if self != 0 {
                        assert old_acc >= 1 && old_base >= 1 by {};
                        assert old_base as int * old_base as int >= 1 by {};
                        assert old_acc as int * old_base as int >= 1 by {};
                    }
                }
            }
        }
        let (r, ro) = acc.overflowing_mul(base);
        assert pow_int(base as int, 0) == 1 && pow_int(base as int, 1) == base as int by {};
        assert acc as int * pow_int(base as int, 1) == acc as int * base as int by {};
        return (r, o || ro);
    }
    /// Returns `(wrapping_add_signed(rhs), out_of_range)`.
    pub const fn overflowing_add_signed(self: u8, rhs: i8) (u8, bool)
        ensures |r| r.0 == self.wrapping_add(rhs as u8)
        ensures |r| r.1 == (self as int + rhs as int < 0 || self as int + rhs as int > u8::MAX as int)
        ensures |r| !r.1 ==> r.0 as int == self as int + rhs as int
    {
        let (r, o) = self.overflowing_add(rhs as u8);
        return (r, o != rhs < 0);
    }
    /// Returns `Some(self^exp)`, or `None` on overflow.
    pub const fn checked_pow(self: u8, exp: u32) Option<u8>
        ensures |r| switch r {
            None => pow_int(self as int, exp as int) > u8::MAX as int,
            Some(v) => v as int == pow_int(self as int, exp as int),
        }
    {
        let (r, o) = self.overflowing_pow(exp);
        if o {
            return None;
        }
        return Some(r);
    }
    /// Returns `floor(log2(self))`, or `None` if `self == 0`.
    pub const fn checked_ilog2(self: u8) Option<u32>
        panics if false
        ensures |r| switch r {
            None => self == 0,
            Some(v) => self > 0 && v < 8 && pow_int(2, v as int) <= self as int && self as int < pow_int(
                2,
                v as int + 1,
            ),
        }
    {
        if self == 0 {
            return None;
        }
        return Some(self.ilog2());
    }
    /// Returns `floor(log10(self))`, or `None` if `self == 0`.
    pub const fn checked_ilog10(self: u8) Option<u32>
        panics if false
        ensures |r| switch r {
            None => self == 0,
            Some(v) => self > 0 && pow_int(10, v as int) <= self as int && self as int < pow_int(10, v as int + 1),
        }
    {
        if self == 0 {
            return None;
        }
        return Some(ilog10_u64(self));
    }
    /// Returns `floor(log_base(self))`, or `None` if `base < 2` or `self == 0`.
    pub const fn checked_ilog(self: u8, base: u8) Option<u32>
        panics if false
        ensures |r| switch r {
            None => base < 2 || self == 0,
            Some(v) => base >= 2 && self > 0 && pow_int(base as int, v as int) <= self as int && self as int < pow_int(
                base as int,
                v as int + 1,
            ),
        }
    {
        if base < 2 || self == 0 {
            return None;
        }
        return Some(ilog_u64(self, base));
    }
    /// Returns `Some(self / rhs)`, or `None` if `rhs == 0`.
    pub const fn checked_div_euclid(self: u8, rhs: u8) Option<u8>
        ensures |r| switch r {
            None => rhs == 0,
            Some(v) => rhs != 0 && v == self / rhs,
        }
    {
        return self.checked_div(rhs);
    }
    /// Returns `Some(self % rhs)`, or `None` if `rhs == 0`.
    pub const fn checked_rem_euclid(self: u8, rhs: u8) Option<u8>
        ensures |r| switch r {
            None => rhs == 0,
            Some(v) => rhs != 0 && v == self % rhs,
        }
    {
        return self.checked_rem(rhs);
    }
    /// Adds signed offset `rhs`, returning `None` if the sum falls outside `[0, MAX]`.
    pub const fn checked_add_signed(self: u8, rhs: i8) Option<u8>
        ensures |r| switch r {
            None => self as int + rhs as int < 0 || self as int + rhs as int > u8::MAX as int,
            Some(v) => v as int == self as int + rhs as int,
        }
    {
        let (r, o) = self.overflowing_add_signed(rhs);
        if o {
            return None;
        }
        return Some(r);
    }
    /// Unsigned division `self / rhs`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn saturating_div(self: u8, rhs: u8) u8
        panics if rhs == 0
        ensures |r| r == self / rhs
    {
        return self / rhs;
    }
    /// Raises `self` to `exp`, clamped to `MAX`.
    pub const fn saturating_pow(self: u8, exp: u32) u8
        ensures |r| pow_int(self as int, exp as int) > u8::MAX as int ==> r == u8::MAX
        ensures |r| pow_int(self as int, exp as int) <= u8::MAX as int ==> r as int == pow_int(self as int, exp as int)
    {
        let (r, o) = self.overflowing_pow(exp);
        if o {
            return u8::MAX;
        }
        return r;
    }
    /// Adds signed offset `rhs`, clamped to `[0, MAX]`.
    pub const fn saturating_add_signed(self: u8, rhs: i8) u8
        ensures |r| self as int + rhs as int < 0 ==> r == 0
        ensures |r| self as int + rhs as int > u8::MAX as int ==> r == u8::MAX
        ensures |r| 0 <= self as int + rhs as int && self as int + rhs as int <= u8::MAX as int ==> r as int == self as int + rhs as int
    {
        let (r, o) = self.overflowing_add(rhs as u8);
        if o == rhs < 0 {
            return r;
        }
        if o {
            return u8::MAX;
        }
        return 0;
    }
    /// Returns `true` for an ASCII byte (`0x00..=0x7F`).
    pub const fn is_ascii(self: u8) bool {
        return self < 0x80;
    }
    /// Returns `true` for ASCII letters (`A..=Z` or `a..=z`).
    pub const fn is_ascii_alphabetic(self: u8) bool {
        return self.is_ascii_uppercase() || self.is_ascii_lowercase();
    }
    /// Returns `true` for uppercase ASCII letters (`A..=Z`).
    pub const fn is_ascii_uppercase(self: u8) bool {
        return self >= b'A' && self <= b'Z';
    }
    /// Returns `true` for lowercase ASCII letters (`a..=z`).
    pub const fn is_ascii_lowercase(self: u8) bool {
        return self >= b'a' && self <= b'z';
    }
    /// Returns `true` for ASCII digits or letters (`0..=9`, `A..=Z`, `a..=z`).
    pub const fn is_ascii_alphanumeric(self: u8) bool {
        return self.is_ascii_digit() || self.is_ascii_alphabetic();
    }
    /// Returns `true` for ASCII decimal digits (`0..=9`).
    pub const fn is_ascii_digit(self: u8) bool {
        return self >= b'0' && self <= b'9';
    }
    /// Returns `true` for ASCII hexadecimal digits (`0..=9`, `A..=F`, `a..=f`).
    pub const fn is_ascii_hexdigit(self: u8) bool {
        return self.is_ascii_digit() || self >= b'A' && self <= b'F' || self >= b'a' && self <= b'f';
    }
    /// Returns `true` for ASCII graphic punctuation characters.
    pub const fn is_ascii_punctuation(self: u8) bool {
        return self.is_ascii_graphic() && !self.is_ascii_alphanumeric();
    }
    /// Returns `true` for visible ASCII bytes (`0x21..=0x7E`).
    pub const fn is_ascii_graphic(self: u8) bool {
        return self >= 0x21 && self <= 0x7E;
    }
    /// Returns `true` for ASCII whitespace (space, `\t`, `\n`, `\x0C`, `\r`).
    pub const fn is_ascii_whitespace(self: u8) bool {
        return self == b' ' || self == b'\t' || self == b'\n' || self == 0x0C || self == b'\r';
    }
    /// Returns `true` for ASCII control bytes (`0x00..=0x1F` or `0x7F`).
    pub const fn is_ascii_control(self: u8) bool {
        return self < 0x20 || self == 0x7F;
    }
    /// Maps ASCII `a..=z` to `A..=Z`, leaving all other bytes unchanged.
    pub const fn to_ascii_uppercase(self: u8) u8 {
        return self ^ self.is_ascii_lowercase() as u8 << 5;
    }
    /// Maps ASCII `A..=Z` to `a..=z`, leaving all other bytes unchanged.
    pub const fn to_ascii_lowercase(self: u8) u8 {
        return self ^ self.is_ascii_uppercase() as u8 << 5;
    }
    /// Returns `true` if `self` and `other` match after ASCII lowercasing.
    pub const fn eq_ignore_ascii_case(self: u8, other: u8) bool {
        return self.to_ascii_lowercase() == other.to_ascii_lowercase();
    }
}

extend u16 {
    /// Returns `true` if `self` has exactly one set bit (`false` for `0`).
    pub const fn is_power_of_two(self: u16) bool
        ensures |r| r == (self != 0 && (self & self - 1) == 0)
    {
        return self != 0 && (self & self - 1) == 0;
    }
    /// Returns the larger of `self` and `other`.
    pub const fn max(self: u16, other: u16) u16 {
        if self > other {
            return self;
        }
        return other;
    }
    /// Clamps `self` into `[min, max]`.
    ///
    /// Panics: if `min > max`.
    pub const fn clamp(self: u16, min: u16, max: u16) u16 {
        if self < min {
            return min;
        }
        if self > max {
            return max;
        }
        return self;
    }
    /// Returns `(wrapping_add(rhs), overflowed)`.
    pub const fn overflowing_add(self: u16, rhs: u16) (u16, bool)
        ensures |r| r.0 == self.wrapping_add(rhs) && r.1 == self as int + rhs as int > u16::MAX as int
        ensures |r| !r.1 ==> r.0 as int == self as int + rhs as int
    {
        let r = self.wrapping_add(rhs);
        return (r, r < self);
    }
    /// Returns `(wrapping_sub(rhs), borrowed)`.
    pub const fn overflowing_sub(self: u16, rhs: u16) (u16, bool)
        ensures |r| r.0 == self.wrapping_sub(rhs) && r.1 == self < rhs
        ensures |r| !r.1 ==> r.0 as int == self as int - rhs as int
    {
        return (self.wrapping_sub(rhs), rhs > self);
    }
    /// Returns `(wrapping_mul(rhs), overflowed)`.
    pub const fn overflowing_mul(self: u16, rhs: u16) (u16, bool)
        ensures |r| r.0 == self.wrapping_mul(rhs) && r.1 == self as int * rhs as int > u16::MAX as int
        ensures |r| !r.1 ==> r.0 as int == self as int * rhs as int
    {
        let p = unsafe sc_wmul64(self, rhs);
        return (p as u16, p > u16::MAX as u64);
    }
    /// Returns `Some(self + rhs)`, or `None` on overflow.
    pub const fn checked_add(self: u16, rhs: u16) Option<u16>
        ensures |r| switch r {
            None => self as int + rhs as int > u16::MAX as int,
            Some(v) => v as int == self as int + rhs as int,
        }
    {
        let (r, o) = self.overflowing_add(rhs);
        if o {
            return None;
        }
        return Some(r);
    }
    /// Returns `Some(self - rhs)`, or `None` on underflow.
    pub const fn checked_sub(self: u16, rhs: u16) Option<u16>
        ensures |r| switch r {
            None => self < rhs,
            Some(v) => v as int == self as int - rhs as int,
        }
    {
        let (r, o) = self.overflowing_sub(rhs);
        if o {
            return None;
        }
        return Some(r);
    }
    /// Returns `Some(self * rhs)`, or `None` on overflow.
    pub const fn checked_mul(self: u16, rhs: u16) Option<u16>
        ensures |r| switch r {
            None => self as int * rhs as int > u16::MAX as int,
            Some(v) => v as int == self as int * rhs as int,
        }
    {
        let (r, o) = self.overflowing_mul(rhs);
        if o {
            return None;
        }
        return Some(r);
    }
    /// Returns `Some(self / rhs)`, or `None` if `rhs == 0`.
    pub const fn checked_div(self: u16, rhs: u16) Option<u16>
        ensures |r| switch r {
            None => rhs == 0,
            Some(v) => rhs != 0 && v == self / rhs,
        }
    {
        if rhs == 0 {
            return None;
        }
        return Some(self / rhs);
    }
    /// Returns `Some(self % rhs)`, or `None` if `rhs == 0`.
    pub const fn checked_rem(self: u16, rhs: u16) Option<u16>
        ensures |r| switch r {
            None => rhs == 0,
            Some(v) => rhs != 0 && v == self % rhs,
        }
    {
        if rhs == 0 {
            return None;
        }
        return Some(self % rhs);
    }
    /// Returns `Some(0)` if `self == 0`, else `None`.
    pub const fn checked_neg(self: u16) Option<u16>
        ensures |r| switch r {
            None => self != 0,
            Some(v) => self == 0 && v == 0,
        }
    {
        if self != 0 {
            return None;
        }
        return Some(0);
    }
    /// Returns `Some(self << n)`, or `None` if `n >= BITS`.
    pub const fn checked_shl(self: u16, n: u32) Option<u16>
        ensures |r| switch r {
            None => n >= 16,
            Some(v) => n < 16 && v == self.wrapping_shl(n),
        }
    {
        if n >= 16 {
            return None;
        }
        return Some(self.wrapping_shl(n));
    }
    /// Returns `Some(self >> n)`, or `None` if `n >= BITS`.
    pub const fn checked_shr(self: u16, n: u32) Option<u16>
        ensures |r| switch r {
            None => n >= 16,
            Some(v) => n < 16 && v == self.wrapping_shr(n),
        }
    {
        if n >= 16 {
            return None;
        }
        return Some(self.wrapping_shr(n));
    }
    /// Counts clear (`0`) bits.
    pub const fn count_zeros(self: u16) usize {
        return (~self).count_ones();
    }
    /// Counts leading one bits (`u16::BITS` for `MAX`).
    pub const fn leading_ones(self: u16) usize {
        return (~self).leading_zeros();
    }
    /// Counts trailing one bits (`u16::BITS` for `MAX`).
    pub const fn trailing_ones(self: u16) usize {
        return (~self).trailing_zeros();
    }
    /// Reverses the byte order of `self`.
    pub const fn swap_bytes(self: u16) u16 {
        return self << 8 | self >> 8;
    }
    /// Reverses the bit order of `self`.
    pub const fn reverse_bits(self: u16) u16 {
        let mut x = self.swap_bytes();
        x = x >> 4 & 0x0F0F | (x & 0x0F0F) << 4;
        x = x >> 2 & 0x3333 | (x & 0x3333) << 2;
        return x >> 1 & 0x5555 | (x & 0x5555) << 1;
    }
    /// Converts `self` from native endianness to big-endian byte order.
    pub const fn to_be(self: u16) u16 {
        if ENDIAN == Endian::Big {
            return self;
        } else {
            return self.swap_bytes();
        }
    }
    /// Converts `self` from native endianness to little-endian byte order.
    pub const fn to_le(self: u16) u16 {
        if ENDIAN == Endian::Little {
            return self;
        } else {
            return self.swap_bytes();
        }
    }
    /// Converts big-endian value `x` to native endianness.
    pub const fn from_be(x: u16) u16 {
        return x.to_be();
    }
    /// Converts little-endian value `x` to native endianness.
    pub const fn from_le(x: u16) u16 {
        return x.to_le();
    }
    /// Returns the bytes of `self` in big-endian order.
    pub const fn to_be_bytes(self: u16) [u8; 2] {
        return [(self >> 8) as u8, self as u8];
    }
    /// Returns the bytes of `self` in little-endian order.
    pub const fn to_le_bytes(self: u16) [u8; 2] {
        return [self as u8, (self >> 8) as u8];
    }
    /// Returns the bytes of `self` in target native byte order.
    pub const fn to_ne_bytes(self: u16) [u8; 2] {
        if ENDIAN == Endian::Big {
            return self.to_be_bytes();
        } else {
            return self.to_le_bytes();
        }
    }
    /// Constructs a value from big-endian bytes `b`.
    pub const fn from_be_bytes(b: [u8; 2]) u16 {
        return b[0] as u16 << 8 | b[1] as u16;
    }
    /// Constructs a value from little-endian bytes `b`.
    pub const fn from_le_bytes(b: [u8; 2]) u16 {
        return b[0] as u16 | b[1] as u16 << 8;
    }
    /// Constructs a value from native-endian bytes `b`.
    pub const fn from_ne_bytes(b: [u8; 2]) u16 {
        if ENDIAN == Endian::Big {
            return u16::from_be_bytes(b);
        } else {
            return u16::from_le_bytes(b);
        }
    }
    /// Returns the smallest power of two `>= self` (`1` for `0`); traps or wraps on overflow per build profile.
    pub const fn next_power_of_two(self: u16) u16
        panics if self > 32768
        ensures |r| self <= 32768 ==> r.is_power_of_two() && r >= self && (self <= 1 ==> r == 1) && (self > 1 ==> r as int < 2 * self as int)
    {
        if self <= 1 {
            return 1;
        }
        let x = self - 1;
        let lz = x.leading_zeros() as u32;
        let e = 16 - 1 - lz;
        shr_eq_one_pow2(x, e);
        pow_int_2_widths();
        let m = 65535u16 >> lz as u16;
        if lz > 0 {
            all_ones_shr_u16_ok(lz);
            assert pow_int(2, (16 - lz) as int) == 2 * pow_int(2, e as int) by {};
            return m + 1;
        }
        assert pow_int(2, e as int) == 32768 as int by {};
        return m + 1;
    }
    /// Returns the smallest power of two `>= self` (`1` for `0`), or `None` on overflow.
    pub const fn checked_next_power_of_two(self: u16) Option<u16>
        panics if false
        ensures |r| switch r {
            None => self > 32768,
            Some(v) => self <= 32768 && v.is_power_of_two() && v >= self && (self <= 1 ==> v == 1) && (self > 1 ==> v as int < 2 * self as int),
        }
    {
        if self <= 1 {
            return Some(1);
        }
        let x = self - 1;
        let lz = x.leading_zeros() as u32;
        let e = 16 - 1 - lz;
        shr_eq_one_pow2(x, e);
        pow_int_2_widths();
        let m = 65535u16 >> lz as u16;
        if lz == 0 {
            assert pow_int(2, e as int) == 32768 as int by {};
            return m.checked_add(1);
        }
        all_ones_shr_u16_ok(lz);
        assert pow_int(2, (16 - lz) as int) == 2 * pow_int(2, e as int) by {};
        return m.checked_add(1);
    }
    /// Raises `self` to `exp` (`0^0 == 1`); traps or wraps on overflow per build profile.
    pub const fn pow(self: u16, exp: u32) u16 {
        if exp == 0 {
            return 1;
        }
        let mut base = self;
        let mut acc: u16 = 1;
        let mut e = exp;
        while e > 1 {
            if (e & 1) == 1 {
                acc = acc * base;
            }
            e = e >> 1;
            base = base * base;
        }
        return acc * base;
    }
    /// Returns the floor integer square root of `self`.
    pub const fn isqrt(self: u16) u16
        panics if false
        ensures |r| r as int * r as int <= self as int && (r as int + 1) * (r as int + 1) > self as int
    {
        let r = (self as u32).isqrt();
        isqrt_lt_bound(r as int, self as int, 65536);
        return r as u16;
    }
    /// Returns `floor(log2(self))`.
    ///
    /// Panics: if `self == 0`.
    pub const fn ilog2(self: u16) u32
        panics if self == 0
        ensures |r| r < 16 && pow_int(2, r as int) <= self as int && self as int < pow_int(2, r as int + 1)
    {
        if self == 0 {
            panic("argument of integer logarithm must be positive");
        }
        let r = 16 - 1 - self.leading_zeros() as u32;
        shr_eq_one_pow2(self, r);
        return r;
    }
    /// Returns `floor(log10(self))`.
    ///
    /// Panics: if `self == 0`.
    pub const fn ilog10(self: u16) u32
        panics if self == 0
        ensures |r| pow_int(10, r as int) <= self as int && self as int < pow_int(10, r as int + 1)
    {
        if self == 0 {
            panic("argument of integer logarithm must be positive");
        }
        return ilog10_u64(self);
    }
    /// Returns `floor(log_base(self))`.
    ///
    /// Panics: if `base < 2` or `self == 0`.
    pub const fn ilog(self: u16, base: u16) u32
        panics if base < 2 || self == 0
        ensures |r| pow_int(base as int, r as int) <= self as int && self as int < pow_int(base as int, r as int + 1)
    {
        if base < 2 {
            panic("base of integer logarithm must be at least 2");
        }
        if self == 0 {
            panic("argument of integer logarithm must be positive");
        }
        return ilog_u64(self, base);
    }
    /// Returns exact `|self - other|`.
    pub const fn abs_diff(self: u16, other: u16) u16 {
        if self < other {
            return other - self;
        }
        return self - other;
    }
    /// Computes `(self + rhs) / 2` rounded down without overflow.
    pub const fn midpoint(self: u16, rhs: u16) u16 {
        return (self & rhs) + ((self ^ rhs) >> 1);
    }
    /// Computes `ceil(self / rhs)`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn div_ceil(self: u16, rhs: u16) u16
        panics if rhs == 0
        ensures |r| r as int == (self as int + rhs as int - 1) / rhs as int
    {
        let q = self / rhs;
        if self % rhs > 0 {
            return q + 1;
        }
        return q;
    }
    /// Returns the smallest multiple of `rhs` `>= self`; traps or wraps on overflow per build profile.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn next_multiple_of(self: u16, rhs: u16) u16
        panics if rhs == 0 || self % rhs != 0 && self as int + (rhs - self % rhs) as int > u16::MAX as int
        ensures |r| rhs != 0 && (self % rhs == 0 || self as int + (rhs - self % rhs) as int <= u16::MAX as int) ==> r >= self && r % rhs == 0 && r as int - self as int < rhs as int
    {
        let r = self % rhs;
        if r == 0 {
            return self;
        }
        let d = rhs - r;
        let res = self + d;
        if self <= u16::MAX - d {
            mul_mod_zero((self / rhs) as int + 1, rhs as int);
            assert res as int == ((self / rhs) as int + 1) * rhs as int by {};
        }
        return res;
    }
    /// Returns the smallest multiple of `rhs` `>= self`, or `None` if `rhs == 0` or on overflow.
    pub const fn checked_next_multiple_of(self: u16, rhs: u16) Option<u16>
        panics if false
        ensures |r| switch r {
            None => rhs == 0 || self % rhs != 0 && self as int + (rhs - self % rhs) as int > u16::MAX as int,
            Some(v) => rhs != 0 && v >= self && v % rhs == 0 && v as int - self as int < rhs as int,
        }
    {
        if rhs == 0 {
            return None;
        }
        let r = self % rhs;
        if r == 0 {
            return Some(self);
        }
        let res = self.checked_add(rhs - r);
        switch res {
            Some(v) => {
                mul_mod_zero((self / rhs) as int + 1, rhs as int);
                assert v as int == ((self / rhs) as int + 1) * rhs as int by {};
            },
            None => {},
        }
        return res;
    }
    /// Returns `true` if `self` is a multiple of `rhs` (for `rhs == 0`, true only when `self == 0`).
    pub const fn is_multiple_of(self: u16, rhs: u16) bool
        ensures |r| r == if rhs == 0 {
            self == 0
        } else {
            self % rhs == 0
        }
    {
        if rhs == 0 {
            return self == 0;
        }
        return self % rhs == 0;
    }
    /// Euclidean unsigned division `self / rhs`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn div_euclid(self: u16, rhs: u16) u16 {
        return self / rhs;
    }
    /// Euclidean unsigned remainder `self % rhs`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn rem_euclid(self: u16, rhs: u16) u16 {
        return self % rhs;
    }
    /// Reinterprets the bit pattern as two's-complement `i16`.
    pub const fn cast_signed(self: u16) i16 {
        return self as i16;
    }
    /// Unsigned division `self / rhs`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn wrapping_div(self: u16, rhs: u16) u16 {
        return self / rhs;
    }
    /// Unsigned remainder `self % rhs`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn wrapping_rem(self: u16, rhs: u16) u16 {
        return self % rhs;
    }
    /// Euclidean unsigned division `self / rhs`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn wrapping_div_euclid(self: u16, rhs: u16) u16 {
        return self / rhs;
    }
    /// Euclidean unsigned remainder `self % rhs`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn wrapping_rem_euclid(self: u16, rhs: u16) u16 {
        return self % rhs;
    }
    /// Raises `self` to `exp` modulo `2^BITS`.
    pub const fn wrapping_pow(self: u16, exp: u32) u16 {
        if exp == 0 {
            return 1;
        }
        let mut base = self;
        let mut acc: u16 = 1;
        let mut e = exp;
        while e > 1 {
            if (e & 1) == 1 {
                acc = acc.wrapping_mul(base);
            }
            e = e >> 1;
            base = base.wrapping_mul(base);
        }
        return acc.wrapping_mul(base);
    }
    /// Adds signed offset `rhs` modulo `2^BITS`.
    pub const fn wrapping_add_signed(self: u16, rhs: i16) u16 {
        return self.wrapping_add(rhs as u16);
    }
    /// Returns `(wrapping_neg(), self != 0)`.
    pub const fn overflowing_neg(self: u16) (u16, bool)
        ensures |r| r.0 == self.wrapping_neg() && r.1 == (self != 0)
        ensures |r| !r.1 ==> r.0 == 0
    {
        return (self.wrapping_neg(), self != 0);
    }
    /// Returns `(wrapping_shl(n), n >= BITS)`.
    pub const fn overflowing_shl(self: u16, n: u32) (u16, bool)
        ensures |r| r.0 == self.wrapping_shl(n) && r.1 == n >= 16
    {
        return (self.wrapping_shl(n), n >= 16);
    }
    /// Returns `(wrapping_shr(n), n >= BITS)`.
    pub const fn overflowing_shr(self: u16, n: u32) (u16, bool)
        ensures |r| r.0 == self.wrapping_shr(n) && r.1 == n >= 16
    {
        return (self.wrapping_shr(n), n >= 16);
    }
    /// Returns `(self / rhs, false)`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn overflowing_div(self: u16, rhs: u16) (u16, bool)
        panics if rhs == 0
        ensures |r| r.0 == self / rhs && !r.1
    {
        return (self / rhs, false);
    }
    /// Returns `(self % rhs, false)`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn overflowing_rem(self: u16, rhs: u16) (u16, bool)
        panics if rhs == 0
        ensures |r| r.0 == self % rhs && !r.1
    {
        return (self % rhs, false);
    }
    /// Returns `(self / rhs, false)`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn overflowing_div_euclid(self: u16, rhs: u16) (u16, bool)
        panics if rhs == 0
        ensures |r| r.0 == self / rhs && !r.1
    {
        return (self / rhs, false);
    }
    /// Returns `(self % rhs, false)`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn overflowing_rem_euclid(self: u16, rhs: u16) (u16, bool)
        panics if rhs == 0
        ensures |r| r.0 == self % rhs && !r.1
    {
        return (self % rhs, false);
    }
    /// Returns `(wrapping_pow(exp), overflowed)`.
    pub const fn overflowing_pow(self: u16, exp: u32) (u16, bool)
        ensures |r| r.1 == pow_int(self as int, exp as int) > u16::MAX as int
        ensures |r| !r.1 ==> r.0 as int == pow_int(self as int, exp as int)
    {
        if exp == 0 {
            assert pow_int(self as int, 0) == 1 by {};
            return (1, false);
        }
        let mut base = self;
        let mut acc: u16 = 1;
        let mut e = exp;
        let mut o = false;
        while e > 1
            invariant e >= 1
            invariant !o ==> self != 0 ==> acc >= 1 && base >= 1
            invariant !o ==> self == 0 ==> base == 0
            invariant !o ==> acc as int * pow_int(base as int, e as int) == pow_int(self as int, exp as int)
            invariant o ==> pow_int(self as int, exp as int) > u16::MAX as int
            decreases e
        {
            let was_o = o;
            let old_acc = acc;
            let old_base = base;
            let old_e = e;
            if (e & 1) == 1 {
                let (r, ro) = acc.overflowing_mul(base);
                acc = r;
                o = o || ro;
            }
            e = e >> 1;
            let (sq, so) = base.overflowing_mul(base);
            base = sq;
            o = o || so;
            if !was_o {
                assert (old_e & 1) as int == old_e as int % 2 && e as int == old_e as int / 2 by {};
                if o {
                    pow_int_upow_ovf(old_acc as int, old_base as int, old_e as int, u16::MAX as int);
                } else {
                    pow_int_sq_step(old_acc as int, old_base as int, old_e as int);
                    if self != 0 {
                        assert old_acc >= 1 && old_base >= 1 by {};
                        assert old_base as int * old_base as int >= 1 by {};
                        assert old_acc as int * old_base as int >= 1 by {};
                    }
                }
            }
        }
        let (r, ro) = acc.overflowing_mul(base);
        assert pow_int(base as int, 0) == 1 && pow_int(base as int, 1) == base as int by {};
        assert acc as int * pow_int(base as int, 1) == acc as int * base as int by {};
        return (r, o || ro);
    }
    /// Returns `(wrapping_add_signed(rhs), out_of_range)`.
    pub const fn overflowing_add_signed(self: u16, rhs: i16) (u16, bool)
        ensures |r| r.0 == self.wrapping_add(rhs as u16)
        ensures |r| r.1 == (self as int + rhs as int < 0 || self as int + rhs as int > u16::MAX as int)
        ensures |r| !r.1 ==> r.0 as int == self as int + rhs as int
    {
        let (r, o) = self.overflowing_add(rhs as u16);
        return (r, o != rhs < 0);
    }
    /// Returns `Some(self^exp)`, or `None` on overflow.
    pub const fn checked_pow(self: u16, exp: u32) Option<u16>
        ensures |r| switch r {
            None => pow_int(self as int, exp as int) > u16::MAX as int,
            Some(v) => v as int == pow_int(self as int, exp as int),
        }
    {
        let (r, o) = self.overflowing_pow(exp);
        if o {
            return None;
        }
        return Some(r);
    }
    /// Returns `floor(log2(self))`, or `None` if `self == 0`.
    pub const fn checked_ilog2(self: u16) Option<u32>
        panics if false
        ensures |r| switch r {
            None => self == 0,
            Some(v) => self > 0 && v < 16 && pow_int(2, v as int) <= self as int && self as int < pow_int(
                2,
                v as int + 1,
            ),
        }
    {
        if self == 0 {
            return None;
        }
        return Some(self.ilog2());
    }
    /// Returns `floor(log10(self))`, or `None` if `self == 0`.
    pub const fn checked_ilog10(self: u16) Option<u32>
        panics if false
        ensures |r| switch r {
            None => self == 0,
            Some(v) => self > 0 && pow_int(10, v as int) <= self as int && self as int < pow_int(10, v as int + 1),
        }
    {
        if self == 0 {
            return None;
        }
        return Some(ilog10_u64(self));
    }
    /// Returns `floor(log_base(self))`, or `None` if `base < 2` or `self == 0`.
    pub const fn checked_ilog(self: u16, base: u16) Option<u32>
        panics if false
        ensures |r| switch r {
            None => base < 2 || self == 0,
            Some(v) => base >= 2 && self > 0 && pow_int(base as int, v as int) <= self as int && self as int < pow_int(
                base as int,
                v as int + 1,
            ),
        }
    {
        if base < 2 || self == 0 {
            return None;
        }
        return Some(ilog_u64(self, base));
    }
    /// Returns `Some(self / rhs)`, or `None` if `rhs == 0`.
    pub const fn checked_div_euclid(self: u16, rhs: u16) Option<u16>
        ensures |r| switch r {
            None => rhs == 0,
            Some(v) => rhs != 0 && v == self / rhs,
        }
    {
        return self.checked_div(rhs);
    }
    /// Returns `Some(self % rhs)`, or `None` if `rhs == 0`.
    pub const fn checked_rem_euclid(self: u16, rhs: u16) Option<u16>
        ensures |r| switch r {
            None => rhs == 0,
            Some(v) => rhs != 0 && v == self % rhs,
        }
    {
        return self.checked_rem(rhs);
    }
    /// Adds signed offset `rhs`, returning `None` if the sum falls outside `[0, MAX]`.
    pub const fn checked_add_signed(self: u16, rhs: i16) Option<u16>
        ensures |r| switch r {
            None => self as int + rhs as int < 0 || self as int + rhs as int > u16::MAX as int,
            Some(v) => v as int == self as int + rhs as int,
        }
    {
        let (r, o) = self.overflowing_add_signed(rhs);
        if o {
            return None;
        }
        return Some(r);
    }
    /// Unsigned division `self / rhs`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn saturating_div(self: u16, rhs: u16) u16
        panics if rhs == 0
        ensures |r| r == self / rhs
    {
        return self / rhs;
    }
    /// Raises `self` to `exp`, clamped to `MAX`.
    pub const fn saturating_pow(self: u16, exp: u32) u16
        ensures |r| pow_int(self as int, exp as int) > u16::MAX as int ==> r == u16::MAX
        ensures |r| pow_int(self as int, exp as int) <= u16::MAX as int ==> r as int == pow_int(self as int, exp as int)
    {
        let (r, o) = self.overflowing_pow(exp);
        if o {
            return u16::MAX;
        }
        return r;
    }
    /// Adds signed offset `rhs`, clamped to `[0, MAX]`.
    pub const fn saturating_add_signed(self: u16, rhs: i16) u16
        ensures |r| self as int + rhs as int < 0 ==> r == 0
        ensures |r| self as int + rhs as int > u16::MAX as int ==> r == u16::MAX
        ensures |r| 0 <= self as int + rhs as int && self as int + rhs as int <= u16::MAX as int ==> r as int == self as int + rhs as int
    {
        let (r, o) = self.overflowing_add(rhs as u16);
        if o == rhs < 0 {
            return r;
        }
        if o {
            return u16::MAX;
        }
        return 0;
    }
}

extend u32 {
    /// Returns `true` if `self` has exactly one set bit (`false` for `0`).
    pub const fn is_power_of_two(self: u32) bool
        ensures |r| r == (self != 0 && (self & self - 1) == 0)
    {
        return self != 0 && (self & self - 1) == 0;
    }
    /// Returns the larger of `self` and `other`.
    pub const fn max(self: u32, other: u32) u32 {
        if self > other {
            return self;
        }
        return other;
    }
    /// Clamps `self` into `[min, max]`.
    ///
    /// Panics: if `min > max`.
    pub const fn clamp(self: u32, min: u32, max: u32) u32 {
        if self < min {
            return min;
        }
        if self > max {
            return max;
        }
        return self;
    }
    /// Returns `(wrapping_add(rhs), overflowed)`.
    pub const fn overflowing_add(self: u32, rhs: u32) (u32, bool)
        ensures |r| r.0 == self.wrapping_add(rhs) && r.1 == self as int + rhs as int > u32::MAX as int
        ensures |r| !r.1 ==> r.0 as int == self as int + rhs as int
    {
        let r = self.wrapping_add(rhs);
        return (r, r < self);
    }
    /// Returns `(wrapping_sub(rhs), borrowed)`.
    pub const fn overflowing_sub(self: u32, rhs: u32) (u32, bool)
        ensures |r| r.0 == self.wrapping_sub(rhs) && r.1 == self < rhs
        ensures |r| !r.1 ==> r.0 as int == self as int - rhs as int
    {
        return (self.wrapping_sub(rhs), rhs > self);
    }
    /// Returns `(wrapping_mul(rhs), overflowed)`.
    pub const fn overflowing_mul(self: u32, rhs: u32) (u32, bool)
        ensures |r| r.0 == self.wrapping_mul(rhs) && r.1 == self as int * rhs as int > u32::MAX as int
        ensures |r| !r.1 ==> r.0 as int == self as int * rhs as int
    {
        let p = unsafe sc_wmul64(self, rhs);
        return (p as u32, p > u32::MAX as u64);
    }
    /// Returns `Some(self + rhs)`, or `None` on overflow.
    pub const fn checked_add(self: u32, rhs: u32) Option<u32>
        ensures |r| switch r {
            None => self as int + rhs as int > u32::MAX as int,
            Some(v) => v as int == self as int + rhs as int,
        }
    {
        let (r, o) = self.overflowing_add(rhs);
        if o {
            return None;
        }
        return Some(r);
    }
    /// Returns `Some(self - rhs)`, or `None` on underflow.
    pub const fn checked_sub(self: u32, rhs: u32) Option<u32>
        ensures |r| switch r {
            None => self < rhs,
            Some(v) => v as int == self as int - rhs as int,
        }
    {
        let (r, o) = self.overflowing_sub(rhs);
        if o {
            return None;
        }
        return Some(r);
    }
    /// Returns `Some(self * rhs)`, or `None` on overflow.
    pub const fn checked_mul(self: u32, rhs: u32) Option<u32>
        ensures |r| switch r {
            None => self as int * rhs as int > u32::MAX as int,
            Some(v) => v as int == self as int * rhs as int,
        }
    {
        let (r, o) = self.overflowing_mul(rhs);
        if o {
            return None;
        }
        return Some(r);
    }
    /// Returns `Some(self / rhs)`, or `None` if `rhs == 0`.
    pub const fn checked_div(self: u32, rhs: u32) Option<u32>
        ensures |r| switch r {
            None => rhs == 0,
            Some(v) => rhs != 0 && v == self / rhs,
        }
    {
        if rhs == 0 {
            return None;
        }
        return Some(self / rhs);
    }
    /// Returns `Some(self % rhs)`, or `None` if `rhs == 0`.
    pub const fn checked_rem(self: u32, rhs: u32) Option<u32>
        ensures |r| switch r {
            None => rhs == 0,
            Some(v) => rhs != 0 && v == self % rhs,
        }
    {
        if rhs == 0 {
            return None;
        }
        return Some(self % rhs);
    }
    /// Returns `Some(0)` if `self == 0`, else `None`.
    pub const fn checked_neg(self: u32) Option<u32>
        ensures |r| switch r {
            None => self != 0,
            Some(v) => self == 0 && v == 0,
        }
    {
        if self != 0 {
            return None;
        }
        return Some(0);
    }
    /// Returns `Some(self << n)`, or `None` if `n >= BITS`.
    pub const fn checked_shl(self: u32, n: u32) Option<u32>
        ensures |r| switch r {
            None => n >= 32,
            Some(v) => n < 32 && v == self.wrapping_shl(n),
        }
    {
        if n >= 32 {
            return None;
        }
        return Some(self.wrapping_shl(n));
    }
    /// Returns `Some(self >> n)`, or `None` if `n >= BITS`.
    pub const fn checked_shr(self: u32, n: u32) Option<u32>
        ensures |r| switch r {
            None => n >= 32,
            Some(v) => n < 32 && v == self.wrapping_shr(n),
        }
    {
        if n >= 32 {
            return None;
        }
        return Some(self.wrapping_shr(n));
    }
    /// Counts clear (`0`) bits.
    pub const fn count_zeros(self: u32) usize {
        return (~self).count_ones();
    }
    /// Counts leading one bits (`u32::BITS` for `MAX`).
    pub const fn leading_ones(self: u32) usize {
        return (~self).leading_zeros();
    }
    /// Counts trailing one bits (`u32::BITS` for `MAX`).
    pub const fn trailing_ones(self: u32) usize {
        return (~self).trailing_zeros();
    }
    /// Reverses the byte order of `self`.
    pub const fn swap_bytes(self: u32) u32 {
        let x = self << 16 | self >> 16;
        return (x & 0x00FF_00FF) << 8 | x >> 8 & 0x00FF_00FF;
    }
    /// Reverses the bit order of `self`.
    pub const fn reverse_bits(self: u32) u32 {
        let mut x = self.swap_bytes();
        x = x >> 4 & 0x0F0F_0F0F | (x & 0x0F0F_0F0F) << 4;
        x = x >> 2 & 0x3333_3333 | (x & 0x3333_3333) << 2;
        return x >> 1 & 0x5555_5555 | (x & 0x5555_5555) << 1;
    }
    /// Converts `self` from native endianness to big-endian byte order.
    pub const fn to_be(self: u32) u32 {
        if ENDIAN == Endian::Big {
            return self;
        } else {
            return self.swap_bytes();
        }
    }
    /// Converts `self` from native endianness to little-endian byte order.
    pub const fn to_le(self: u32) u32 {
        if ENDIAN == Endian::Little {
            return self;
        } else {
            return self.swap_bytes();
        }
    }
    /// Converts big-endian value `x` to native endianness.
    pub const fn from_be(x: u32) u32 {
        return x.to_be();
    }
    /// Converts little-endian value `x` to native endianness.
    pub const fn from_le(x: u32) u32 {
        return x.to_le();
    }
    /// Returns the bytes of `self` in big-endian order.
    pub const fn to_be_bytes(self: u32) [u8; 4] {
        return [(self >> 24) as u8, (self >> 16) as u8, (self >> 8) as u8, self as u8];
    }
    /// Returns the bytes of `self` in little-endian order.
    pub const fn to_le_bytes(self: u32) [u8; 4] {
        return [self as u8, (self >> 8) as u8, (self >> 16) as u8, (self >> 24) as u8];
    }
    /// Returns the bytes of `self` in target native byte order.
    pub const fn to_ne_bytes(self: u32) [u8; 4] {
        if ENDIAN == Endian::Big {
            return self.to_be_bytes();
        } else {
            return self.to_le_bytes();
        }
    }
    /// Constructs a value from big-endian bytes `b`.
    pub const fn from_be_bytes(b: [u8; 4]) u32 {
        return b[0] as u32 << 24 | b[1] as u32 << 16 | b[2] as u32 << 8 | b[3] as u32;
    }
    /// Constructs a value from little-endian bytes `b`.
    pub const fn from_le_bytes(b: [u8; 4]) u32 {
        return b[0] as u32 | b[1] as u32 << 8 | b[2] as u32 << 16 | b[3] as u32 << 24;
    }
    /// Constructs a value from native-endian bytes `b`.
    pub const fn from_ne_bytes(b: [u8; 4]) u32 {
        if ENDIAN == Endian::Big {
            return u32::from_be_bytes(b);
        } else {
            return u32::from_le_bytes(b);
        }
    }
    /// Returns the smallest power of two `>= self` (`1` for `0`); traps or wraps on overflow per build profile.
    pub const fn next_power_of_two(self: u32) u32
        panics if self > 2147483648
        ensures |r| self <= 2147483648 ==> r.is_power_of_two() && r >= self && (self <= 1 ==> r == 1) && (self > 1 ==> r as int < 2 * self as int)
    {
        if self <= 1 {
            return 1;
        }
        let x = self - 1;
        let lz = x.leading_zeros() as u32;
        let e = 32 - 1 - lz;
        shr_eq_one_pow2(x, e);
        pow_int_2_widths();
        let m = ~0u32 >> lz;
        if lz > 0 {
            all_ones_shr_u32_ok(lz);
            assert pow_int(2, (32 - lz) as int) == 2 * pow_int(2, e as int) by {};
            return m + 1;
        }
        assert pow_int(2, e as int) == 2147483648 as int by {};
        return m + 1;
    }
    /// Returns the smallest power of two `>= self` (`1` for `0`), or `None` on overflow.
    pub const fn checked_next_power_of_two(self: u32) Option<u32>
        panics if false
        ensures |r| switch r {
            None => self > 2147483648,
            Some(v) => self <= 2147483648 && v.is_power_of_two() && v >= self && (self <= 1 ==> v == 1) && (self > 1 ==> v as int < 2 * self as int),
        }
    {
        if self <= 1 {
            return Some(1);
        }
        let x = self - 1;
        let lz = x.leading_zeros() as u32;
        let e = 32 - 1 - lz;
        shr_eq_one_pow2(x, e);
        pow_int_2_widths();
        let m = 4294967295u32 >> lz;
        if lz == 0 {
            assert pow_int(2, e as int) == 2147483648 as int by {};
            return m.checked_add(1);
        }
        all_ones_shr_u32_ok(lz);
        assert pow_int(2, (32 - lz) as int) == 2 * pow_int(2, e as int) by {};
        return m.checked_add(1);
    }
    /// Raises `self` to `exp` (`0^0 == 1`); traps or wraps on overflow per build profile.
    pub const fn pow(self: u32, exp: u32) u32 {
        if exp == 0 {
            return 1;
        }
        let mut base = self;
        let mut acc: u32 = 1;
        let mut e = exp;
        while e > 1 {
            if (e & 1) == 1 {
                acc = acc * base;
            }
            e = e >> 1;
            base = base * base;
        }
        return acc * base;
    }
    /// Returns the floor integer square root of `self`.
    pub const fn isqrt(self: u32) u32
        panics if false
        ensures |r| r as int * r as int <= self as int && (r as int + 1) * (r as int + 1) > self as int
    {
        ghost let s = isqrt_search(self as int, 0, 65536);
        ghost let su = s as u64;
        u32_sqrt_bounds(self, su);
        let y = (self as f64).sqrt();
        ftoi_bracket_u32(y, su);
        return unsafe y.to_int_unchecked::<u32>();
    }
    /// Returns `floor(log2(self))`.
    ///
    /// Panics: if `self == 0`.
    pub const fn ilog2(self: u32) u32
        panics if self == 0
        ensures |r| r < 32 && pow_int(2, r as int) <= self as int && self as int < pow_int(2, r as int + 1)
    {
        if self == 0 {
            panic("argument of integer logarithm must be positive");
        }
        let r = 32 - 1 - self.leading_zeros() as u32;
        shr_eq_one_pow2(self, r);
        return r;
    }
    /// Returns `floor(log10(self))`.
    ///
    /// Panics: if `self == 0`.
    pub const fn ilog10(self: u32) u32
        panics if self == 0
        ensures |r| pow_int(10, r as int) <= self as int && self as int < pow_int(10, r as int + 1)
    {
        if self == 0 {
            panic("argument of integer logarithm must be positive");
        }
        return ilog10_u64(self);
    }
    /// Returns `floor(log_base(self))`.
    ///
    /// Panics: if `base < 2` or `self == 0`.
    pub const fn ilog(self: u32, base: u32) u32
        panics if base < 2 || self == 0
        ensures |r| pow_int(base as int, r as int) <= self as int && self as int < pow_int(base as int, r as int + 1)
    {
        if base < 2 {
            panic("base of integer logarithm must be at least 2");
        }
        if self == 0 {
            panic("argument of integer logarithm must be positive");
        }
        return ilog_u64(self, base);
    }
    /// Returns exact `|self - other|`.
    pub const fn abs_diff(self: u32, other: u32) u32 {
        if self < other {
            return other - self;
        }
        return self - other;
    }
    /// Computes `(self + rhs) / 2` rounded down without overflow.
    pub const fn midpoint(self: u32, rhs: u32) u32 {
        return (self & rhs) + ((self ^ rhs) >> 1);
    }
    /// Computes `ceil(self / rhs)`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn div_ceil(self: u32, rhs: u32) u32
        panics if rhs == 0
        ensures |r| r as int == (self as int + rhs as int - 1) / rhs as int
    {
        let q = self / rhs;
        if self % rhs > 0 {
            return q + 1;
        }
        return q;
    }
    /// Returns the smallest multiple of `rhs` `>= self`; traps or wraps on overflow per build profile.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn next_multiple_of(self: u32, rhs: u32) u32
        panics if rhs == 0 || self % rhs != 0 && self as int + (rhs - self % rhs) as int > u32::MAX as int
        ensures |r| rhs != 0 && (self % rhs == 0 || self as int + (rhs - self % rhs) as int <= u32::MAX as int) ==> r >= self && r % rhs == 0 && r as int - self as int < rhs as int
    {
        let r = self % rhs;
        if r == 0 {
            return self;
        }
        let d = rhs - r;
        let res = self + d;
        if self <= u32::MAX - d {
            mul_mod_zero((self / rhs) as int + 1, rhs as int);
            assert res as int == ((self / rhs) as int + 1) * rhs as int by {};
        }
        return res;
    }
    /// Returns the smallest multiple of `rhs` `>= self`, or `None` if `rhs == 0` or on overflow.
    pub const fn checked_next_multiple_of(self: u32, rhs: u32) Option<u32>
        panics if false
        ensures |r| switch r {
            None => rhs == 0 || self % rhs != 0 && self as int + (rhs - self % rhs) as int > u32::MAX as int,
            Some(v) => rhs != 0 && v >= self && v % rhs == 0 && v as int - self as int < rhs as int,
        }
    {
        if rhs == 0 {
            return None;
        }
        let r = self % rhs;
        if r == 0 {
            return Some(self);
        }
        let res = self.checked_add(rhs - r);
        switch res {
            Some(v) => {
                mul_mod_zero((self / rhs) as int + 1, rhs as int);
                assert v as int == ((self / rhs) as int + 1) * rhs as int by {};
            },
            None => {},
        }
        return res;
    }
    /// Returns `true` if `self` is a multiple of `rhs` (for `rhs == 0`, true only when `self == 0`).
    pub const fn is_multiple_of(self: u32, rhs: u32) bool
        ensures |r| r == if rhs == 0 {
            self == 0
        } else {
            self % rhs == 0
        }
    {
        if rhs == 0 {
            return self == 0;
        }
        return self % rhs == 0;
    }
    /// Euclidean unsigned division `self / rhs`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn div_euclid(self: u32, rhs: u32) u32 {
        return self / rhs;
    }
    /// Euclidean unsigned remainder `self % rhs`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn rem_euclid(self: u32, rhs: u32) u32 {
        return self % rhs;
    }
    /// Reinterprets the bit pattern as two's-complement `i32`.
    pub const fn cast_signed(self: u32) i32 {
        return self as i32;
    }
    /// Unsigned division `self / rhs`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn wrapping_div(self: u32, rhs: u32) u32 {
        return self / rhs;
    }
    /// Unsigned remainder `self % rhs`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn wrapping_rem(self: u32, rhs: u32) u32 {
        return self % rhs;
    }
    /// Euclidean unsigned division `self / rhs`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn wrapping_div_euclid(self: u32, rhs: u32) u32 {
        return self / rhs;
    }
    /// Euclidean unsigned remainder `self % rhs`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn wrapping_rem_euclid(self: u32, rhs: u32) u32 {
        return self % rhs;
    }
    /// Raises `self` to `exp` modulo `2^BITS`.
    pub const fn wrapping_pow(self: u32, exp: u32) u32 {
        if exp == 0 {
            return 1;
        }
        let mut base = self;
        let mut acc: u32 = 1;
        let mut e = exp;
        while e > 1 {
            if (e & 1) == 1 {
                acc = acc.wrapping_mul(base);
            }
            e = e >> 1;
            base = base.wrapping_mul(base);
        }
        return acc.wrapping_mul(base);
    }
    /// Adds signed offset `rhs` modulo `2^BITS`.
    pub const fn wrapping_add_signed(self: u32, rhs: i32) u32 {
        return self.wrapping_add(rhs as u32);
    }
    /// Returns `(wrapping_neg(), self != 0)`.
    pub const fn overflowing_neg(self: u32) (u32, bool)
        ensures |r| r.0 == self.wrapping_neg() && r.1 == (self != 0)
        ensures |r| !r.1 ==> r.0 == 0
    {
        return (self.wrapping_neg(), self != 0);
    }
    /// Returns `(wrapping_shl(n), n >= BITS)`.
    pub const fn overflowing_shl(self: u32, n: u32) (u32, bool)
        ensures |r| r.0 == self.wrapping_shl(n) && r.1 == n >= 32
    {
        return (self.wrapping_shl(n), n >= 32);
    }
    /// Returns `(wrapping_shr(n), n >= BITS)`.
    pub const fn overflowing_shr(self: u32, n: u32) (u32, bool)
        ensures |r| r.0 == self.wrapping_shr(n) && r.1 == n >= 32
    {
        return (self.wrapping_shr(n), n >= 32);
    }
    /// Returns `(self / rhs, false)`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn overflowing_div(self: u32, rhs: u32) (u32, bool)
        panics if rhs == 0
        ensures |r| r.0 == self / rhs && !r.1
    {
        return (self / rhs, false);
    }
    /// Returns `(self % rhs, false)`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn overflowing_rem(self: u32, rhs: u32) (u32, bool)
        panics if rhs == 0
        ensures |r| r.0 == self % rhs && !r.1
    {
        return (self % rhs, false);
    }
    /// Returns `(self / rhs, false)`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn overflowing_div_euclid(self: u32, rhs: u32) (u32, bool)
        panics if rhs == 0
        ensures |r| r.0 == self / rhs && !r.1
    {
        return (self / rhs, false);
    }
    /// Returns `(self % rhs, false)`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn overflowing_rem_euclid(self: u32, rhs: u32) (u32, bool)
        panics if rhs == 0
        ensures |r| r.0 == self % rhs && !r.1
    {
        return (self % rhs, false);
    }
    /// Returns `(wrapping_pow(exp), overflowed)`.
    pub const fn overflowing_pow(self: u32, exp: u32) (u32, bool)
        ensures |r| r.1 == pow_int(self as int, exp as int) > u32::MAX as int
        ensures |r| !r.1 ==> r.0 as int == pow_int(self as int, exp as int)
    {
        if exp == 0 {
            assert pow_int(self as int, 0) == 1 by {};
            return (1, false);
        }
        let mut base = self;
        let mut acc: u32 = 1;
        let mut e = exp;
        let mut o = false;
        while e > 1
            invariant e >= 1
            invariant !o ==> self != 0 ==> acc >= 1 && base >= 1
            invariant !o ==> self == 0 ==> base == 0
            invariant !o ==> acc as int * pow_int(base as int, e as int) == pow_int(self as int, exp as int)
            invariant o ==> pow_int(self as int, exp as int) > u32::MAX as int
            decreases e
        {
            let was_o = o;
            let old_acc = acc;
            let old_base = base;
            let old_e = e;
            if (e & 1) == 1 {
                let (r, ro) = acc.overflowing_mul(base);
                acc = r;
                o = o || ro;
            }
            e = e >> 1;
            let (sq, so) = base.overflowing_mul(base);
            base = sq;
            o = o || so;
            if !was_o {
                assert (old_e & 1) as int == old_e as int % 2 && e as int == old_e as int / 2 by {};
                if o {
                    pow_int_upow_ovf(old_acc as int, old_base as int, old_e as int, u32::MAX as int);
                } else {
                    pow_int_sq_step(old_acc as int, old_base as int, old_e as int);
                    if self != 0 {
                        assert old_acc >= 1 && old_base >= 1 by {};
                        assert old_base as int * old_base as int >= 1 by {};
                        assert old_acc as int * old_base as int >= 1 by {};
                    }
                }
            }
        }
        let (r, ro) = acc.overflowing_mul(base);
        assert pow_int(base as int, 0) == 1 && pow_int(base as int, 1) == base as int by {};
        assert acc as int * pow_int(base as int, 1) == acc as int * base as int by {};
        return (r, o || ro);
    }
    /// Returns `(wrapping_add_signed(rhs), out_of_range)`.
    pub const fn overflowing_add_signed(self: u32, rhs: i32) (u32, bool)
        ensures |r| r.0 == self.wrapping_add(rhs as u32)
        ensures |r| r.1 == (self as int + rhs as int < 0 || self as int + rhs as int > u32::MAX as int)
        ensures |r| !r.1 ==> r.0 as int == self as int + rhs as int
    {
        let (r, o) = self.overflowing_add(rhs as u32);
        return (r, o != rhs < 0);
    }
    /// Returns `Some(self^exp)`, or `None` on overflow.
    pub const fn checked_pow(self: u32, exp: u32) Option<u32>
        ensures |r| switch r {
            None => pow_int(self as int, exp as int) > u32::MAX as int,
            Some(v) => v as int == pow_int(self as int, exp as int),
        }
    {
        let (r, o) = self.overflowing_pow(exp);
        if o {
            return None;
        }
        return Some(r);
    }
    /// Returns `floor(log2(self))`, or `None` if `self == 0`.
    pub const fn checked_ilog2(self: u32) Option<u32>
        panics if false
        ensures |r| switch r {
            None => self == 0,
            Some(v) => self > 0 && v < 32 && pow_int(2, v as int) <= self as int && self as int < pow_int(
                2,
                v as int + 1,
            ),
        }
    {
        if self == 0 {
            return None;
        }
        return Some(self.ilog2());
    }
    /// Returns `floor(log10(self))`, or `None` if `self == 0`.
    pub const fn checked_ilog10(self: u32) Option<u32>
        panics if false
        ensures |r| switch r {
            None => self == 0,
            Some(v) => self > 0 && pow_int(10, v as int) <= self as int && self as int < pow_int(10, v as int + 1),
        }
    {
        if self == 0 {
            return None;
        }
        return Some(ilog10_u64(self));
    }
    /// Returns `floor(log_base(self))`, or `None` if `base < 2` or `self == 0`.
    pub const fn checked_ilog(self: u32, base: u32) Option<u32>
        panics if false
        ensures |r| switch r {
            None => base < 2 || self == 0,
            Some(v) => base >= 2 && self > 0 && pow_int(base as int, v as int) <= self as int && self as int < pow_int(
                base as int,
                v as int + 1,
            ),
        }
    {
        if base < 2 || self == 0 {
            return None;
        }
        return Some(ilog_u64(self, base));
    }
    /// Returns `Some(self / rhs)`, or `None` if `rhs == 0`.
    pub const fn checked_div_euclid(self: u32, rhs: u32) Option<u32>
        ensures |r| switch r {
            None => rhs == 0,
            Some(v) => rhs != 0 && v == self / rhs,
        }
    {
        return self.checked_div(rhs);
    }
    /// Returns `Some(self % rhs)`, or `None` if `rhs == 0`.
    pub const fn checked_rem_euclid(self: u32, rhs: u32) Option<u32>
        ensures |r| switch r {
            None => rhs == 0,
            Some(v) => rhs != 0 && v == self % rhs,
        }
    {
        return self.checked_rem(rhs);
    }
    /// Adds signed offset `rhs`, returning `None` if the sum falls outside `[0, MAX]`.
    pub const fn checked_add_signed(self: u32, rhs: i32) Option<u32>
        ensures |r| switch r {
            None => self as int + rhs as int < 0 || self as int + rhs as int > u32::MAX as int,
            Some(v) => v as int == self as int + rhs as int,
        }
    {
        let (r, o) = self.overflowing_add_signed(rhs);
        if o {
            return None;
        }
        return Some(r);
    }
    /// Unsigned division `self / rhs`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn saturating_div(self: u32, rhs: u32) u32
        panics if rhs == 0
        ensures |r| r == self / rhs
    {
        return self / rhs;
    }
    /// Raises `self` to `exp`, clamped to `MAX`.
    pub const fn saturating_pow(self: u32, exp: u32) u32
        ensures |r| pow_int(self as int, exp as int) > u32::MAX as int ==> r == u32::MAX
        ensures |r| pow_int(self as int, exp as int) <= u32::MAX as int ==> r as int == pow_int(self as int, exp as int)
    {
        let (r, o) = self.overflowing_pow(exp);
        if o {
            return u32::MAX;
        }
        return r;
    }
    /// Adds signed offset `rhs`, clamped to `[0, MAX]`.
    pub const fn saturating_add_signed(self: u32, rhs: i32) u32
        ensures |r| self as int + rhs as int < 0 ==> r == 0
        ensures |r| self as int + rhs as int > u32::MAX as int ==> r == u32::MAX
        ensures |r| 0 <= self as int + rhs as int && self as int + rhs as int <= u32::MAX as int ==> r as int == self as int + rhs as int
    {
        let (r, o) = self.overflowing_add(rhs as u32);
        if o == rhs < 0 {
            return r;
        }
        if o {
            return u32::MAX;
        }
        return 0;
    }
}

extend u64 {
    /// Returns `true` if `self` has exactly one set bit (`false` for `0`).
    pub const fn is_power_of_two(self: u64) bool
        ensures |r| r == (self != 0 && (self & self - 1) == 0)
    {
        return self != 0 && (self & self - 1) == 0;
    }
    /// Returns the larger of `self` and `other`.
    pub const fn max(self: u64, other: u64) u64 {
        if self > other {
            return self;
        }
        return other;
    }
    /// Clamps `self` into `[min, max]`.
    ///
    /// Panics: if `min > max`.
    pub const fn clamp(self: u64, min: u64, max: u64) u64 {
        if self < min {
            return min;
        }
        if self > max {
            return max;
        }
        return self;
    }
    /// Returns `(wrapping_add(rhs), overflowed)`.
    pub const fn overflowing_add(self: u64, rhs: u64) (u64, bool)
        ensures |r| r.0 == self.wrapping_add(rhs) && r.1 == self as int + rhs as int > u64::MAX as int
        ensures |r| !r.1 ==> r.0 as int == self as int + rhs as int
    {
        let r = self.wrapping_add(rhs);
        return (r, r < self);
    }
    /// Returns `(wrapping_sub(rhs), borrowed)`.
    pub const fn overflowing_sub(self: u64, rhs: u64) (u64, bool)
        ensures |r| r.0 == self.wrapping_sub(rhs) && r.1 == self < rhs
        ensures |r| !r.1 ==> r.0 as int == self as int - rhs as int
    {
        return (self.wrapping_sub(rhs), rhs > self);
    }
    /// Returns `(wrapping_mul(rhs), overflowed)`.
    pub const fn overflowing_mul(self: u64, rhs: u64) (u64, bool)
        ensures |r| r.0 == self.wrapping_mul(rhs) && r.1 == self as int * rhs as int > u64::MAX as int
        ensures |r| !r.1 ==> r.0 as int == self as int * rhs as int
    {
        return (self.wrapping_mul(rhs), unsafe sc_mulo_u64(self, rhs));
    }
    /// Returns `Some(self + rhs)`, or `None` on overflow.
    pub const fn checked_add(self: u64, rhs: u64) Option<u64>
        ensures |r| switch r {
            None => self as int + rhs as int > u64::MAX as int,
            Some(v) => v as int == self as int + rhs as int,
        }
    {
        let (r, o) = self.overflowing_add(rhs);
        if o {
            return None;
        }
        return Some(r);
    }
    /// Returns `Some(self - rhs)`, or `None` on underflow.
    pub const fn checked_sub(self: u64, rhs: u64) Option<u64>
        ensures |r| switch r {
            None => self < rhs,
            Some(v) => v as int == self as int - rhs as int,
        }
    {
        let (r, o) = self.overflowing_sub(rhs);
        if o {
            return None;
        }
        return Some(r);
    }
    /// Returns `Some(self * rhs)`, or `None` on overflow.
    pub const fn checked_mul(self: u64, rhs: u64) Option<u64>
        ensures |r| switch r {
            None => self as int * rhs as int > u64::MAX as int,
            Some(v) => v as int == self as int * rhs as int,
        }
    {
        let (r, o) = self.overflowing_mul(rhs);
        if o {
            return None;
        }
        return Some(r);
    }
    /// Returns `Some(self / rhs)`, or `None` if `rhs == 0`.
    pub const fn checked_div(self: u64, rhs: u64) Option<u64>
        ensures |r| switch r {
            None => rhs == 0,
            Some(v) => rhs != 0 && v == self / rhs,
        }
    {
        if rhs == 0 {
            return None;
        }
        return Some(self / rhs);
    }
    /// Returns `Some(self % rhs)`, or `None` if `rhs == 0`.
    pub const fn checked_rem(self: u64, rhs: u64) Option<u64>
        ensures |r| switch r {
            None => rhs == 0,
            Some(v) => rhs != 0 && v == self % rhs,
        }
    {
        if rhs == 0 {
            return None;
        }
        return Some(self % rhs);
    }
    /// Returns `Some(0)` if `self == 0`, else `None`.
    pub const fn checked_neg(self: u64) Option<u64>
        ensures |r| switch r {
            None => self != 0,
            Some(v) => self == 0 && v == 0,
        }
    {
        if self != 0 {
            return None;
        }
        return Some(0);
    }
    /// Returns `Some(self << n)`, or `None` if `n >= BITS`.
    pub const fn checked_shl(self: u64, n: u32) Option<u64>
        ensures |r| switch r {
            None => n >= 64,
            Some(v) => n < 64 && v == self.wrapping_shl(n),
        }
    {
        if n >= 64 {
            return None;
        }
        return Some(self.wrapping_shl(n));
    }
    /// Returns `Some(self >> n)`, or `None` if `n >= BITS`.
    pub const fn checked_shr(self: u64, n: u32) Option<u64>
        ensures |r| switch r {
            None => n >= 64,
            Some(v) => n < 64 && v == self.wrapping_shr(n),
        }
    {
        if n >= 64 {
            return None;
        }
        return Some(self.wrapping_shr(n));
    }
    /// Counts clear (`0`) bits.
    pub const fn count_zeros(self: u64) usize {
        return (~self).count_ones();
    }
    /// Counts leading one bits (`u64::BITS` for `MAX`).
    pub const fn leading_ones(self: u64) usize {
        return (~self).leading_zeros();
    }
    /// Counts trailing one bits (`u64::BITS` for `MAX`).
    pub const fn trailing_ones(self: u64) usize {
        return (~self).trailing_zeros();
    }
    /// Reverses the byte order of `self`.
    pub const fn swap_bytes(self: u64) u64 {
        let mut x = self << 32 | self >> 32;
        x = (x & 0x0000_FFFF_0000_FFFF) << 16 | x >> 16 & 0x0000_FFFF_0000_FFFF;
        return (x & 0x00FF_00FF_00FF_00FF) << 8 | x >> 8 & 0x00FF_00FF_00FF_00FF;
    }
    /// Reverses the bit order of `self`.
    pub const fn reverse_bits(self: u64) u64 {
        let mut x = self.swap_bytes();
        x = x >> 4 & 0x0F0F_0F0F_0F0F_0F0F | (x & 0x0F0F_0F0F_0F0F_0F0F) << 4;
        x = x >> 2 & 0x3333_3333_3333_3333 | (x & 0x3333_3333_3333_3333) << 2;
        return x >> 1 & 0x5555_5555_5555_5555 | (x & 0x5555_5555_5555_5555) << 1;
    }
    /// Converts `self` from native endianness to big-endian byte order.
    pub const fn to_be(self: u64) u64 {
        if ENDIAN == Endian::Big {
            return self;
        } else {
            return self.swap_bytes();
        }
    }
    /// Converts `self` from native endianness to little-endian byte order.
    pub const fn to_le(self: u64) u64 {
        if ENDIAN == Endian::Little {
            return self;
        } else {
            return self.swap_bytes();
        }
    }
    /// Converts big-endian value `x` to native endianness.
    pub const fn from_be(x: u64) u64 {
        return x.to_be();
    }
    /// Converts little-endian value `x` to native endianness.
    pub const fn from_le(x: u64) u64 {
        return x.to_le();
    }
    /// Returns the bytes of `self` in big-endian order.
    pub const fn to_be_bytes(self: u64) [u8; 8] {
        return [
            (self >> 56) as u8,
            (self >> 48) as u8,
            (self >> 40) as u8,
            (self >> 32) as u8,
            (self >> 24) as u8,
            (self >> 16) as u8,
            (self >> 8) as u8,
            self as u8,
        ];
    }
    /// Returns the bytes of `self` in little-endian order.
    pub const fn to_le_bytes(self: u64) [u8; 8] {
        return [
            self as u8,
            (self >> 8) as u8,
            (self >> 16) as u8,
            (self >> 24) as u8,
            (self >> 32) as u8,
            (self >> 40) as u8,
            (self >> 48) as u8,
            (self >> 56) as u8,
        ];
    }
    /// Returns the bytes of `self` in target native byte order.
    pub const fn to_ne_bytes(self: u64) [u8; 8] {
        if ENDIAN == Endian::Big {
            return self.to_be_bytes();
        } else {
            return self.to_le_bytes();
        }
    }
    /// Constructs a value from big-endian bytes `b`.
    pub const fn from_be_bytes(b: [u8; 8]) u64 {
        return b[0] as u64 << 56 | b[1] as u64 << 48 | b[2] as u64 << 40 | b[3] as u64 << 32 | b[4] as u64 << 24 | b[5] as u64 << 16 | b[6] as u64 << 8 | b[7] as u64;
    }
    /// Constructs a value from little-endian bytes `b`.
    pub const fn from_le_bytes(b: [u8; 8]) u64 {
        return b[0] as u64 | b[1] as u64 << 8 | b[2] as u64 << 16 | b[3] as u64 << 24 | b[4] as u64 << 32 | b[5] as u64 << 40 | b[6] as u64 << 48 | b[7] as u64 << 56;
    }
    /// Constructs a value from native-endian bytes `b`.
    pub const fn from_ne_bytes(b: [u8; 8]) u64 {
        if ENDIAN == Endian::Big {
            return u64::from_be_bytes(b);
        } else {
            return u64::from_le_bytes(b);
        }
    }
    /// Returns the smallest power of two `>= self` (`1` for `0`); traps or wraps on overflow per build profile.
    pub const fn next_power_of_two(self: u64) u64
        panics if self > 9223372036854775808
        ensures |r| self <= 9223372036854775808 ==> r.is_power_of_two() && r >= self && (self <= 1 ==> r == 1) && (self > 1 ==> r as int < 2 * self as int)
    {
        if self <= 1 {
            return 1;
        }
        let x = self - 1;
        let lz = x.leading_zeros() as u32;
        let e = 64 - 1 - lz;
        shr_eq_one_pow2(x, e);
        pow_int_2_widths();
        let m = ~0u64 >> lz as u64;
        if lz > 0 {
            all_ones_shr_u64_ok(lz);
            assert pow_int(2, (64 - lz) as int) == 2 * pow_int(2, e as int) by {};
            return m + 1;
        }
        assert pow_int(2, e as int) == 9223372036854775808 as int by {};
        return m + 1;
    }
    /// Returns the smallest power of two `>= self` (`1` for `0`), or `None` on overflow.
    pub const fn checked_next_power_of_two(self: u64) Option<u64>
        panics if false
        ensures |r| switch r {
            None => self > 9223372036854775808,
            Some(v) => self <= 9223372036854775808 && v.is_power_of_two() && v >= self && (self <= 1 ==> v == 1) && (self > 1 ==> v as int < 2 * self as int),
        }
    {
        if self <= 1 {
            return Some(1);
        }
        let x = self - 1;
        let lz = x.leading_zeros() as u32;
        let e = 64 - 1 - lz;
        shr_eq_one_pow2(x, e);
        pow_int_2_widths();
        let m = ~0u64 >> lz as u64;
        if lz == 0 {
            assert pow_int(2, e as int) == 9223372036854775808 as int by {};
            return None;
        }
        all_ones_shr_u64_ok(lz);
        assert pow_int(2, (64 - lz) as int) == 2 * pow_int(2, e as int) by {};
        return Some(m + 1);
    }
    /// Raises `self` to `exp` (`0^0 == 1`); traps or wraps on overflow per build profile.
    pub const fn pow(self: u64, exp: u32) u64 {
        if exp == 0 {
            return 1;
        }
        let mut base = self;
        let mut acc: u64 = 1;
        let mut e = exp;
        while e > 1 {
            if (e & 1) == 1 {
                acc = acc * base;
            }
            e = e >> 1;
            base = base * base;
        }
        return acc * base;
    }
    /// Returns the floor integer square root of `self`.
    pub const fn isqrt(self: u64) u64
        panics if false
        ensures |r| r as int * r as int <= self as int && (r as int + 1) * (r as int + 1) > self as int
    {
        ghost let s = isqrt_search(self as int, 0, 4294967296);
        ghost let su = s as u64;
        u64_sqrt_bounds(self, su);
        let y = (self as f64).sqrt();
        ftoi_bracket_le_u64(y, su);
        let r = unsafe y.to_int_unchecked::<u64>();
        if r > u32::MAX as u64 || r * r > self {
            assert r == su + 1 by {
                if r == su {
                    u64_sq_exact(su);
                }
            };
            let d = r - 1;
            assert d as int == s by {};
            assert d as int * d as int == s * s && (d as int + 1) * (d as int + 1) == (s + 1) * (s + 1) by {};
            return d;
        }
        u64_isqrt_exact(self, su, r);
        assert r as int == s by {};
        return r;
    }
    /// Returns `floor(log2(self))`.
    ///
    /// Panics: if `self == 0`.
    pub const fn ilog2(self: u64) u32
        panics if self == 0
        ensures |r| r < 64 && pow_int(2, r as int) <= self as int && self as int < pow_int(2, r as int + 1)
    {
        if self == 0 {
            panic("argument of integer logarithm must be positive");
        }
        let r = 64 - 1 - self.leading_zeros() as u32;
        shr_eq_one_pow2(self, r);
        return r;
    }
    /// Returns `floor(log10(self))`.
    ///
    /// Panics: if `self == 0`.
    pub const fn ilog10(self: u64) u32
        panics if self == 0
        ensures |r| pow_int(10, r as int) <= self as int && self as int < pow_int(10, r as int + 1)
    {
        if self == 0 {
            panic("argument of integer logarithm must be positive");
        }
        return ilog10_u64(self);
    }
    /// Returns `floor(log_base(self))`.
    ///
    /// Panics: if `base < 2` or `self == 0`.
    pub const fn ilog(self: u64, base: u64) u32
        panics if base < 2 || self == 0
        ensures |r| pow_int(base as int, r as int) <= self as int && self as int < pow_int(base as int, r as int + 1)
    {
        if base < 2 {
            panic("base of integer logarithm must be at least 2");
        }
        if self == 0 {
            panic("argument of integer logarithm must be positive");
        }
        return ilog_u64(self, base);
    }
    /// Returns exact `|self - other|`.
    pub const fn abs_diff(self: u64, other: u64) u64 {
        if self < other {
            return other - self;
        }
        return self - other;
    }
    /// Computes `(self + rhs) / 2` rounded down without overflow.
    pub const fn midpoint(self: u64, rhs: u64) u64 {
        return (self & rhs) + ((self ^ rhs) >> 1);
    }
    /// Computes `ceil(self / rhs)`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn div_ceil(self: u64, rhs: u64) u64
        panics if rhs == 0
        ensures |r| r as int == (self as int + rhs as int - 1) / rhs as int
    {
        let q = self / rhs;
        if self % rhs > 0 {
            return q + 1;
        }
        return q;
    }
    /// Returns the smallest multiple of `rhs` `>= self`; traps or wraps on overflow per build profile.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn next_multiple_of(self: u64, rhs: u64) u64
        panics if rhs == 0 || self % rhs != 0 && self as int + (rhs - self % rhs) as int > u64::MAX as int
        ensures |r| rhs != 0 && (self % rhs == 0 || self as int + (rhs - self % rhs) as int <= u64::MAX as int) ==> r >= self && r % rhs == 0 && r as int - self as int < rhs as int
    {
        let r = self % rhs;
        if r == 0 {
            return self;
        }
        let d = rhs - r;
        let res = self + d;
        if self <= u64::MAX - d {
            mul_mod_zero((self / rhs) as int + 1, rhs as int);
            assert res as int == ((self / rhs) as int + 1) * rhs as int by {};
        }
        return res;
    }
    /// Returns the smallest multiple of `rhs` `>= self`, or `None` if `rhs == 0` or on overflow.
    pub const fn checked_next_multiple_of(self: u64, rhs: u64) Option<u64>
        panics if false
        ensures |r| switch r {
            None => rhs == 0 || self % rhs != 0 && self as int + (rhs - self % rhs) as int > u64::MAX as int,
            Some(v) => rhs != 0 && v >= self && v % rhs == 0 && v as int - self as int < rhs as int,
        }
    {
        if rhs == 0 {
            return None;
        }
        let r = self % rhs;
        if r == 0 {
            return Some(self);
        }
        let res = self.checked_add(rhs - r);
        switch res {
            Some(v) => {
                mul_mod_zero((self / rhs) as int + 1, rhs as int);
                assert v as int == ((self / rhs) as int + 1) * rhs as int by {};
            },
            None => {},
        }
        return res;
    }
    /// Returns `true` if `self` is a multiple of `rhs` (for `rhs == 0`, true only when `self == 0`).
    pub const fn is_multiple_of(self: u64, rhs: u64) bool
        ensures |r| r == if rhs == 0 {
            self == 0
        } else {
            self % rhs == 0
        }
    {
        if rhs == 0 {
            return self == 0;
        }
        return self % rhs == 0;
    }
    /// Euclidean unsigned division `self / rhs`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn div_euclid(self: u64, rhs: u64) u64 {
        return self / rhs;
    }
    /// Euclidean unsigned remainder `self % rhs`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn rem_euclid(self: u64, rhs: u64) u64 {
        return self % rhs;
    }
    /// Reinterprets the bit pattern as two's-complement `i64`.
    pub const fn cast_signed(self: u64) i64 {
        return self as i64;
    }
    /// Unsigned division `self / rhs`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn wrapping_div(self: u64, rhs: u64) u64 {
        return self / rhs;
    }
    /// Unsigned remainder `self % rhs`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn wrapping_rem(self: u64, rhs: u64) u64 {
        return self % rhs;
    }
    /// Euclidean unsigned division `self / rhs`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn wrapping_div_euclid(self: u64, rhs: u64) u64 {
        return self / rhs;
    }
    /// Euclidean unsigned remainder `self % rhs`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn wrapping_rem_euclid(self: u64, rhs: u64) u64 {
        return self % rhs;
    }
    /// Raises `self` to `exp` modulo `2^BITS`.
    pub const fn wrapping_pow(self: u64, exp: u32) u64 {
        if exp == 0 {
            return 1;
        }
        let mut base = self;
        let mut acc: u64 = 1;
        let mut e = exp;
        while e > 1 {
            if (e & 1) == 1 {
                acc = acc.wrapping_mul(base);
            }
            e = e >> 1;
            base = base.wrapping_mul(base);
        }
        return acc.wrapping_mul(base);
    }
    /// Adds signed offset `rhs` modulo `2^BITS`.
    pub const fn wrapping_add_signed(self: u64, rhs: i64) u64 {
        return self.wrapping_add(rhs as u64);
    }
    /// Returns `(wrapping_neg(), self != 0)`.
    pub const fn overflowing_neg(self: u64) (u64, bool)
        ensures |r| r.0 == self.wrapping_neg() && r.1 == (self != 0)
        ensures |r| !r.1 ==> r.0 == 0
    {
        return (self.wrapping_neg(), self != 0);
    }
    /// Returns `(wrapping_shl(n), n >= BITS)`.
    pub const fn overflowing_shl(self: u64, n: u32) (u64, bool)
        ensures |r| r.0 == self.wrapping_shl(n) && r.1 == n >= 64
    {
        return (self.wrapping_shl(n), n >= 64);
    }
    /// Returns `(wrapping_shr(n), n >= BITS)`.
    pub const fn overflowing_shr(self: u64, n: u32) (u64, bool)
        ensures |r| r.0 == self.wrapping_shr(n) && r.1 == n >= 64
    {
        return (self.wrapping_shr(n), n >= 64);
    }
    /// Returns `(self / rhs, false)`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn overflowing_div(self: u64, rhs: u64) (u64, bool)
        panics if rhs == 0
        ensures |r| r.0 == self / rhs && !r.1
    {
        return (self / rhs, false);
    }
    /// Returns `(self % rhs, false)`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn overflowing_rem(self: u64, rhs: u64) (u64, bool)
        panics if rhs == 0
        ensures |r| r.0 == self % rhs && !r.1
    {
        return (self % rhs, false);
    }
    /// Returns `(self / rhs, false)`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn overflowing_div_euclid(self: u64, rhs: u64) (u64, bool)
        panics if rhs == 0
        ensures |r| r.0 == self / rhs && !r.1
    {
        return (self / rhs, false);
    }
    /// Returns `(self % rhs, false)`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn overflowing_rem_euclid(self: u64, rhs: u64) (u64, bool)
        panics if rhs == 0
        ensures |r| r.0 == self % rhs && !r.1
    {
        return (self % rhs, false);
    }
    /// Returns `(wrapping_pow(exp), overflowed)`.
    pub const fn overflowing_pow(self: u64, exp: u32) (u64, bool)
        ensures |r| r.1 == pow_int(self as int, exp as int) > u64::MAX as int
        ensures |r| !r.1 ==> r.0 as int == pow_int(self as int, exp as int)
    {
        if exp == 0 {
            assert pow_int(self as int, 0) == 1 by {};
            return (1, false);
        }
        let mut base = self;
        let mut acc: u64 = 1;
        let mut e = exp;
        let mut o = false;
        while e > 1
            invariant e >= 1
            invariant !o ==> self != 0 ==> acc >= 1 && base >= 1
            invariant !o ==> self == 0 ==> base == 0
            invariant !o ==> acc as int * pow_int(base as int, e as int) == pow_int(self as int, exp as int)
            invariant o ==> pow_int(self as int, exp as int) > u64::MAX as int
            decreases e
        {
            let was_o = o;
            let old_acc = acc;
            let old_base = base;
            let old_e = e;
            if (e & 1) == 1 {
                let (r, ro) = acc.overflowing_mul(base);
                acc = r;
                o = o || ro;
            }
            e = e >> 1;
            let (sq, so) = base.overflowing_mul(base);
            base = sq;
            o = o || so;
            if !was_o {
                assert (old_e & 1) as int == old_e as int % 2 && e as int == old_e as int / 2 by {};
                if o {
                    pow_int_upow_ovf(old_acc as int, old_base as int, old_e as int, u64::MAX as int);
                } else {
                    pow_int_sq_step(old_acc as int, old_base as int, old_e as int);
                    if self != 0 {
                        assert old_acc >= 1 && old_base >= 1 by {};
                        assert old_base as int * old_base as int >= 1 by {};
                        assert old_acc as int * old_base as int >= 1 by {};
                    }
                }
            }
        }
        let (r, ro) = acc.overflowing_mul(base);
        assert pow_int(base as int, 0) == 1 && pow_int(base as int, 1) == base as int by {};
        assert acc as int * pow_int(base as int, 1) == acc as int * base as int by {};
        return (r, o || ro);
    }
    /// Returns `(wrapping_add_signed(rhs), out_of_range)`.
    pub const fn overflowing_add_signed(self: u64, rhs: i64) (u64, bool)
        ensures |r| r.0 == self.wrapping_add(rhs as u64)
        ensures |r| r.1 == (self as int + rhs as int < 0 || self as int + rhs as int > u64::MAX as int)
        ensures |r| !r.1 ==> r.0 as int == self as int + rhs as int
    {
        let (r, o) = self.overflowing_add(rhs as u64);
        return (r, o != rhs < 0);
    }
    /// Returns `Some(self^exp)`, or `None` on overflow.
    pub const fn checked_pow(self: u64, exp: u32) Option<u64>
        ensures |r| switch r {
            None => pow_int(self as int, exp as int) > u64::MAX as int,
            Some(v) => v as int == pow_int(self as int, exp as int),
        }
    {
        let (r, o) = self.overflowing_pow(exp);
        if o {
            return None;
        }
        return Some(r);
    }
    /// Returns `floor(log2(self))`, or `None` if `self == 0`.
    pub const fn checked_ilog2(self: u64) Option<u32>
        panics if false
        ensures |r| switch r {
            None => self == 0,
            Some(v) => self > 0 && v < 64 && pow_int(2, v as int) <= self as int && self as int < pow_int(
                2,
                v as int + 1,
            ),
        }
    {
        if self == 0 {
            return None;
        }
        return Some(self.ilog2());
    }
    /// Returns `floor(log10(self))`, or `None` if `self == 0`.
    pub const fn checked_ilog10(self: u64) Option<u32>
        panics if false
        ensures |r| switch r {
            None => self == 0,
            Some(v) => self > 0 && pow_int(10, v as int) <= self as int && self as int < pow_int(10, v as int + 1),
        }
    {
        if self == 0 {
            return None;
        }
        return Some(ilog10_u64(self));
    }
    /// Returns `floor(log_base(self))`, or `None` if `base < 2` or `self == 0`.
    pub const fn checked_ilog(self: u64, base: u64) Option<u32>
        panics if false
        ensures |r| switch r {
            None => base < 2 || self == 0,
            Some(v) => base >= 2 && self > 0 && pow_int(base as int, v as int) <= self as int && self as int < pow_int(
                base as int,
                v as int + 1,
            ),
        }
    {
        if base < 2 || self == 0 {
            return None;
        }
        return Some(ilog_u64(self, base));
    }
    /// Returns `Some(self / rhs)`, or `None` if `rhs == 0`.
    pub const fn checked_div_euclid(self: u64, rhs: u64) Option<u64>
        ensures |r| switch r {
            None => rhs == 0,
            Some(v) => rhs != 0 && v == self / rhs,
        }
    {
        return self.checked_div(rhs);
    }
    /// Returns `Some(self % rhs)`, or `None` if `rhs == 0`.
    pub const fn checked_rem_euclid(self: u64, rhs: u64) Option<u64>
        ensures |r| switch r {
            None => rhs == 0,
            Some(v) => rhs != 0 && v == self % rhs,
        }
    {
        return self.checked_rem(rhs);
    }
    /// Adds signed offset `rhs`, returning `None` if the sum falls outside `[0, MAX]`.
    pub const fn checked_add_signed(self: u64, rhs: i64) Option<u64>
        ensures |r| switch r {
            None => self as int + rhs as int < 0 || self as int + rhs as int > u64::MAX as int,
            Some(v) => v as int == self as int + rhs as int,
        }
    {
        let (r, o) = self.overflowing_add_signed(rhs);
        if o {
            return None;
        }
        return Some(r);
    }
    /// Unsigned division `self / rhs`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn saturating_div(self: u64, rhs: u64) u64
        panics if rhs == 0
        ensures |r| r == self / rhs
    {
        return self / rhs;
    }
    /// Raises `self` to `exp`, clamped to `MAX`.
    pub const fn saturating_pow(self: u64, exp: u32) u64
        ensures |r| pow_int(self as int, exp as int) > u64::MAX as int ==> r == u64::MAX
        ensures |r| pow_int(self as int, exp as int) <= u64::MAX as int ==> r as int == pow_int(self as int, exp as int)
    {
        let (r, o) = self.overflowing_pow(exp);
        if o {
            return u64::MAX;
        }
        return r;
    }
    /// Adds signed offset `rhs`, clamped to `[0, MAX]`.
    pub const fn saturating_add_signed(self: u64, rhs: i64) u64
        ensures |r| self as int + rhs as int < 0 ==> r == 0
        ensures |r| self as int + rhs as int > u64::MAX as int ==> r == u64::MAX
        ensures |r| 0 <= self as int + rhs as int && self as int + rhs as int <= u64::MAX as int ==> r as int == self as int + rhs as int
    {
        let (r, o) = self.overflowing_add(rhs as u64);
        if o == rhs < 0 {
            return r;
        }
        if o {
            return u64::MAX;
        }
        return 0;
    }
}

extend usize {
    /// Returns `true` if `self` has exactly one set bit (`false` for `0`).
    pub const fn is_power_of_two(self: usize) bool
        ensures |r| r == (self != 0 && (self & self - 1) == 0)
    {
        return self != 0 && (self & self - 1) == 0;
    }
    /// Returns the larger of `self` and `other`.
    pub const fn max(self: usize, other: usize) usize
        ensures |r| r == if self > other {
            self
        } else {
            other
        }
    {
        if self > other {
            return self;
        }
        return other;
    }
    /// Clamps `self` into `[min, max]`.
    ///
    /// Panics: if `min > max`.
    pub const fn clamp(self: usize, min: usize, max: usize) usize {
        if self < min {
            return min;
        }
        if self > max {
            return max;
        }
        return self;
    }
    /// Returns `(wrapping_add(rhs), overflowed)`.
    pub const fn overflowing_add(self: usize, rhs: usize) (usize, bool)
        ensures |r| r.0 == self.wrapping_add(rhs) && r.1 == self as int + rhs as int > usize::MAX as int
        ensures |r| !r.1 ==> r.0 as int == self as int + rhs as int
    {
        let r = self.wrapping_add(rhs);
        return (r, r < self);
    }
    /// Returns `(wrapping_sub(rhs), borrowed)`.
    pub const fn overflowing_sub(self: usize, rhs: usize) (usize, bool)
        ensures |r| r.0 == self.wrapping_sub(rhs) && r.1 == self < rhs
        ensures |r| !r.1 ==> r.0 as int == self as int - rhs as int
    {
        return (self.wrapping_sub(rhs), rhs > self);
    }
    /// Returns `(wrapping_mul(rhs), overflowed)`.
    pub const fn overflowing_mul(self: usize, rhs: usize) (usize, bool)
        ensures |r| r.0 == self.wrapping_mul(rhs) && r.1 == self as int * rhs as int > usize::MAX as int
        ensures |r| !r.1 ==> r.0 as int == self as int * rhs as int
    {
        let p = unsafe sc_wmul64(self as u64, rhs as u64);
        let ov = unsafe sc_mulo_u64(self as u64, rhs as u64) || p > (~0usize) as u64;
        if !ov {
            assert p as int == self as int * rhs as int by {};
        }
        return (p as usize, ov);
    }
    /// Returns `Some(self + rhs)`, or `None` on overflow.
    pub const fn checked_add(self: usize, rhs: usize) Option<usize>
        ensures |r| switch r {
            None => self as int + rhs as int > usize::MAX as int,
            Some(v) => v as int == self as int + rhs as int,
        }
    {
        let (r, o) = self.overflowing_add(rhs);
        if o {
            return None;
        }
        return Some(r);
    }
    /// Returns `Some(self - rhs)`, or `None` on underflow.
    pub const fn checked_sub(self: usize, rhs: usize) Option<usize>
        ensures |r| switch r {
            None => self < rhs,
            Some(v) => v as int == self as int - rhs as int,
        }
    {
        let (r, o) = self.overflowing_sub(rhs);
        if o {
            return None;
        }
        return Some(r);
    }
    /// Returns `Some(self * rhs)`, or `None` on overflow.
    pub const fn checked_mul(self: usize, rhs: usize) Option<usize>
        ensures |r| switch r {
            None => self as int * rhs as int > usize::MAX as int,
            Some(v) => v as int == self as int * rhs as int,
        }
    {
        let (r, o) = self.overflowing_mul(rhs);
        if o {
            return None;
        }
        return Some(r);
    }
    /// Returns `Some(self / rhs)`, or `None` if `rhs == 0`.
    pub const fn checked_div(self: usize, rhs: usize) Option<usize>
        ensures |r| switch r {
            None => rhs == 0,
            Some(v) => rhs != 0 && v == self / rhs,
        }
    {
        if rhs == 0 {
            return None;
        }
        return Some(self / rhs);
    }
    /// Returns `Some(self % rhs)`, or `None` if `rhs == 0`.
    pub const fn checked_rem(self: usize, rhs: usize) Option<usize>
        ensures |r| switch r {
            None => rhs == 0,
            Some(v) => rhs != 0 && v == self % rhs,
        }
    {
        if rhs == 0 {
            return None;
        }
        return Some(self % rhs);
    }
    /// Returns `Some(0)` if `self == 0`, else `None`.
    pub const fn checked_neg(self: usize) Option<usize>
        ensures |r| switch r {
            None => self != 0,
            Some(v) => self == 0 && v == 0,
        }
    {
        if self != 0 {
            return None;
        }
        return Some(0);
    }
    /// Returns `Some(self << n)`, or `None` if `n >= BITS`.
    pub const fn checked_shl(self: usize, n: u32) Option<usize>
        ensures |r| switch r {
            None => n >= usize::BITS,
            Some(v) => n < usize::BITS && v == self.wrapping_shl(n),
        }
    {
        if n >= usize::BITS {
            return None;
        }
        return Some(self.wrapping_shl(n));
    }
    /// Returns `Some(self >> n)`, or `None` if `n >= BITS`.
    pub const fn checked_shr(self: usize, n: u32) Option<usize>
        ensures |r| switch r {
            None => n >= usize::BITS,
            Some(v) => n < usize::BITS && v == self.wrapping_shr(n),
        }
    {
        if n >= usize::BITS {
            return None;
        }
        return Some(self.wrapping_shr(n));
    }
    /// Counts clear (`0`) bits.
    pub const fn count_zeros(self: usize) usize {
        return (~self).count_ones();
    }
    /// Counts leading one bits (`usize::BITS` for `MAX`).
    pub const fn leading_ones(self: usize) usize {
        return (~self).leading_zeros();
    }
    /// Counts trailing one bits (`usize::BITS` for `MAX`).
    pub const fn trailing_ones(self: usize) usize {
        return (~self).trailing_zeros();
    }
    /// Reverses the byte order of `self`.
    pub const fn swap_bytes(self: usize) usize {
        return ((self as u64).swap_bytes() >> 64 - sizeof(usize) as u32 * 8) as usize;
    }
    /// Reverses the bit order of `self`.
    pub const fn reverse_bits(self: usize) usize {
        return ((self as u64).reverse_bits() >> 64 - sizeof(usize) as u32 * 8) as usize;
    }
    /// Converts `self` from native endianness to big-endian byte order.
    pub const fn to_be(self: usize) usize {
        if ENDIAN == Endian::Big {
            return self;
        } else {
            return self.swap_bytes();
        }
    }
    /// Converts `self` from native endianness to little-endian byte order.
    pub const fn to_le(self: usize) usize {
        if ENDIAN == Endian::Little {
            return self;
        } else {
            return self.swap_bytes();
        }
    }
    /// Converts big-endian value `x` to native endianness.
    pub const fn from_be(x: usize) usize {
        return x.to_be();
    }
    /// Converts little-endian value `x` to native endianness.
    pub const fn from_le(x: usize) usize {
        return x.to_le();
    }
    /// Returns the bytes of `self` in big-endian order.
    pub const fn to_be_bytes(self: usize) [u8; sizeof(usize)] {
        if POINTER_WIDTH == 32 {
            return (self as u32).to_be_bytes();
        } else {
            return (self as u64).to_be_bytes();
        }
    }
    /// Returns the bytes of `self` in little-endian order.
    pub const fn to_le_bytes(self: usize) [u8; sizeof(usize)] {
        if POINTER_WIDTH == 32 {
            return (self as u32).to_le_bytes();
        } else {
            return (self as u64).to_le_bytes();
        }
    }
    /// Returns the bytes of `self` in target native byte order.
    pub const fn to_ne_bytes(self: usize) [u8; sizeof(usize)] {
        if POINTER_WIDTH == 32 {
            return (self as u32).to_ne_bytes();
        } else {
            return (self as u64).to_ne_bytes();
        }
    }
    /// Constructs a value from big-endian bytes `b`.
    pub const fn from_be_bytes(b: [u8; sizeof(usize)]) usize {
        if POINTER_WIDTH == 32 {
            return u32::from_be_bytes(b) as usize;
        } else {
            return u64::from_be_bytes(b) as usize;
        }
    }
    /// Constructs a value from little-endian bytes `b`.
    pub const fn from_le_bytes(b: [u8; sizeof(usize)]) usize {
        if POINTER_WIDTH == 32 {
            return u32::from_le_bytes(b) as usize;
        } else {
            return u64::from_le_bytes(b) as usize;
        }
    }
    /// Constructs a value from native-endian bytes `b`.
    pub const fn from_ne_bytes(b: [u8; sizeof(usize)]) usize {
        if POINTER_WIDTH == 32 {
            return u32::from_ne_bytes(b) as usize;
        } else {
            return u64::from_ne_bytes(b) as usize;
        }
    }
    /// Returns the smallest power of two `>= self` (`1` for `0`); traps or wraps on overflow per build profile.
    pub const fn next_power_of_two(self: usize) usize
        panics if self > usize::MAX / 2 + 1
        ensures |r| self <= usize::MAX / 2 + 1 ==> r.is_power_of_two() && r >= self && (self <= 1 ==> r == 1) && (self > 1 ==> r as int < 2 * self as int)
    {
        if self <= 1 {
            return 1;
        }
        let x = self - 1;
        let lz = x.leading_zeros() as u32;
        let e = usize::BITS - 1 - lz;
        shr_eq_one_pow2(x as u64, e);
        pow_int_2_widths();
        let m = ~0usize >> lz as usize;
        if lz > 0 {
            all_ones_shr_usize_ok(lz);
            assert pow_int(2, (usize::BITS - lz) as int) == 2 * pow_int(2, e as int) by {};
            return m + 1;
        }
        assert pow_int(2, e as int) == (usize::MAX / 2 + 1) as int by {};
        return m + 1;
    }
    /// Returns the smallest power of two `>= self` (`1` for `0`), or `None` on overflow.
    pub const fn checked_next_power_of_two(self: usize) Option<usize>
        panics if false
        ensures |r| switch r {
            None => self > usize::MAX / 2 + 1,
            Some(v) => self <= usize::MAX / 2 + 1 && v.is_power_of_two() && v >= self && (self <= 1 ==> v == 1) && (self > 1 ==> v as int < 2 * self as int),
        }
    {
        if self <= 1 {
            return Some(1);
        }
        let x = self - 1;
        let lz = x.leading_zeros() as u32;
        let e = usize::BITS - 1 - lz;
        shr_eq_one_pow2(x as u64, e);
        pow_int_2_widths();
        let m = ~0usize >> lz as usize;
        if lz == 0 {
            assert pow_int(2, e as int) == (usize::MAX / 2 + 1) as int by {};
            return None;
        }
        all_ones_shr_usize_ok(lz);
        assert pow_int(2, (usize::BITS - lz) as int) == 2 * pow_int(2, e as int) by {};
        return Some(m + 1);
    }
    /// Raises `self` to `exp` (`0^0 == 1`); traps or wraps on overflow per build profile.
    pub const fn pow(self: usize, exp: u32) usize {
        if exp == 0 {
            return 1;
        }
        let mut base = self;
        let mut acc: usize = 1;
        let mut e = exp;
        while e > 1 {
            if (e & 1) == 1 {
                acc = acc * base;
            }
            e = e >> 1;
            base = base * base;
        }
        return acc * base;
    }
    /// Returns the floor integer square root of `self`.
    pub const fn isqrt(self: usize) usize
        panics if false
        ensures |r| r as int * r as int <= self as int && (r as int + 1) * (r as int + 1) > self as int
    {
        let r = (self as u64).isqrt();
        isqrt_lt_bound(
            r as int,
            self as int,
            if POINTER_WIDTH == 64 {
                4294967296 as int
            } else {
                65536 as int
            },
        );
        return r as usize;
    }
    /// Returns `floor(log2(self))`.
    ///
    /// Panics: if `self == 0`.
    pub const fn ilog2(self: usize) u32
        panics if self == 0
        ensures |r| r < usize::BITS && pow_int(2, r as int) <= self as int && self as int < pow_int(2, r as int + 1)
    {
        if self == 0 {
            panic("argument of integer logarithm must be positive");
        }
        let r = usize::BITS - 1 - self.leading_zeros() as u32;
        shr_eq_one_pow2(self as u64, r);
        return r;
    }
    /// Returns `floor(log10(self))`.
    ///
    /// Panics: if `self == 0`.
    pub const fn ilog10(self: usize) u32
        panics if self == 0
        ensures |r| pow_int(10, r as int) <= self as int && self as int < pow_int(10, r as int + 1)
    {
        if self == 0 {
            panic("argument of integer logarithm must be positive");
        }
        return ilog10_u64(self as u64);
    }
    /// Returns `floor(log_base(self))`.
    ///
    /// Panics: if `base < 2` or `self == 0`.
    pub const fn ilog(self: usize, base: usize) u32
        panics if base < 2 || self == 0
        ensures |r| pow_int(base as int, r as int) <= self as int && self as int < pow_int(base as int, r as int + 1)
    {
        if base < 2 {
            panic("base of integer logarithm must be at least 2");
        }
        if self == 0 {
            panic("argument of integer logarithm must be positive");
        }
        return ilog_u64(self as u64, base as u64);
    }
    /// Returns exact `|self - other|`.
    pub const fn abs_diff(self: usize, other: usize) usize {
        if self < other {
            return other - self;
        }
        return self - other;
    }
    /// Computes `(self + rhs) / 2` rounded down without overflow.
    pub const fn midpoint(self: usize, rhs: usize) usize {
        return (self & rhs) + ((self ^ rhs) >> 1);
    }
    /// Computes `ceil(self / rhs)`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn div_ceil(self: usize, rhs: usize) usize
        panics if rhs == 0
        ensures |r| r as int == (self as int + rhs as int - 1) / rhs as int
    {
        let q = self / rhs;
        div_ceil_eq(self as int, rhs as int);
        if self % rhs > 0 {
            return q + 1;
        }
        return q;
    }
    /// Returns the smallest multiple of `rhs` `>= self`; traps or wraps on overflow per build profile.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn next_multiple_of(self: usize, rhs: usize) usize
        panics if rhs == 0 || self % rhs != 0 && self as int + (rhs - self % rhs) as int > usize::MAX as int
        ensures |r| rhs != 0 && (self % rhs == 0 || self as int + (rhs - self % rhs) as int <= usize::MAX as int) ==> r >= self && r % rhs == 0 && r as int - self as int < rhs as int
    {
        let r = self % rhs;
        if r == 0 {
            return self;
        }
        let d = rhs - r;
        let res = self + d;
        if self <= usize::MAX - d {
            mul_mod_zero((self / rhs) as int + 1, rhs as int);
            assert res as int == ((self / rhs) as int + 1) * rhs as int by {};
        }
        return res;
    }
    /// Returns the smallest multiple of `rhs` `>= self`, or `None` if `rhs == 0` or on overflow.
    pub const fn checked_next_multiple_of(self: usize, rhs: usize) Option<usize>
        panics if false
        ensures |r| switch r {
            None => rhs == 0 || self % rhs != 0 && self as int + (rhs - self % rhs) as int > usize::MAX as int,
            Some(v) => rhs != 0 && v >= self && v % rhs == 0 && v as int - self as int < rhs as int,
        }
    {
        if rhs == 0 {
            return None;
        }
        let r = self % rhs;
        if r == 0 {
            return Some(self);
        }
        let res = self.checked_add(rhs - r);
        switch res {
            Some(v) => {
                mul_mod_zero((self / rhs) as int + 1, rhs as int);
                assert v as int == ((self / rhs) as int + 1) * rhs as int by {};
            },
            None => {},
        }
        return res;
    }
    /// Returns `true` if `self` is a multiple of `rhs` (for `rhs == 0`, true only when `self == 0`).
    pub const fn is_multiple_of(self: usize, rhs: usize) bool
        ensures |r| r == if rhs == 0 {
            self == 0
        } else {
            self % rhs == 0
        }
    {
        if rhs == 0 {
            return self == 0;
        }
        return self % rhs == 0;
    }
    /// Euclidean unsigned division `self / rhs`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn div_euclid(self: usize, rhs: usize) usize {
        return self / rhs;
    }
    /// Euclidean unsigned remainder `self % rhs`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn rem_euclid(self: usize, rhs: usize) usize {
        return self % rhs;
    }
    /// Reinterprets the bit pattern as two's-complement `isize`.
    pub const fn cast_signed(self: usize) isize {
        return self as isize;
    }
    /// Unsigned division `self / rhs`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn wrapping_div(self: usize, rhs: usize) usize {
        return self / rhs;
    }
    /// Unsigned remainder `self % rhs`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn wrapping_rem(self: usize, rhs: usize) usize {
        return self % rhs;
    }
    /// Euclidean unsigned division `self / rhs`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn wrapping_div_euclid(self: usize, rhs: usize) usize {
        return self / rhs;
    }
    /// Euclidean unsigned remainder `self % rhs`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn wrapping_rem_euclid(self: usize, rhs: usize) usize {
        return self % rhs;
    }
    /// Raises `self` to `exp` modulo `2^BITS`.
    pub const fn wrapping_pow(self: usize, exp: u32) usize {
        if exp == 0 {
            return 1;
        }
        let mut base = self;
        let mut acc: usize = 1;
        let mut e = exp;
        while e > 1 {
            if (e & 1) == 1 {
                acc = acc.wrapping_mul(base);
            }
            e = e >> 1;
            base = base.wrapping_mul(base);
        }
        return acc.wrapping_mul(base);
    }
    /// Adds signed offset `rhs` modulo `2^BITS`.
    pub const fn wrapping_add_signed(self: usize, rhs: isize) usize {
        return self.wrapping_add(rhs as usize);
    }
    /// Returns `(wrapping_neg(), self != 0)`.
    pub const fn overflowing_neg(self: usize) (usize, bool)
        ensures |r| r.0 == self.wrapping_neg() && r.1 == (self != 0)
        ensures |r| !r.1 ==> r.0 == 0
    {
        return (self.wrapping_neg(), self != 0);
    }
    /// Returns `(wrapping_shl(n), n >= BITS)`.
    pub const fn overflowing_shl(self: usize, n: u32) (usize, bool)
        ensures |r| r.0 == self.wrapping_shl(n) && r.1 == n >= usize::BITS
    {
        return (self.wrapping_shl(n), n >= usize::BITS);
    }
    /// Returns `(wrapping_shr(n), n >= BITS)`.
    pub const fn overflowing_shr(self: usize, n: u32) (usize, bool)
        ensures |r| r.0 == self.wrapping_shr(n) && r.1 == n >= usize::BITS
    {
        return (self.wrapping_shr(n), n >= usize::BITS);
    }
    /// Returns `(self / rhs, false)`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn overflowing_div(self: usize, rhs: usize) (usize, bool)
        panics if rhs == 0
        ensures |r| r.0 == self / rhs && !r.1
    {
        return (self / rhs, false);
    }
    /// Returns `(self % rhs, false)`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn overflowing_rem(self: usize, rhs: usize) (usize, bool)
        panics if rhs == 0
        ensures |r| r.0 == self % rhs && !r.1
    {
        return (self % rhs, false);
    }
    /// Returns `(self / rhs, false)`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn overflowing_div_euclid(self: usize, rhs: usize) (usize, bool)
        panics if rhs == 0
        ensures |r| r.0 == self / rhs && !r.1
    {
        return (self / rhs, false);
    }
    /// Returns `(self % rhs, false)`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn overflowing_rem_euclid(self: usize, rhs: usize) (usize, bool)
        panics if rhs == 0
        ensures |r| r.0 == self % rhs && !r.1
    {
        return (self % rhs, false);
    }
    /// Returns `(wrapping_pow(exp), overflowed)`.
    pub const fn overflowing_pow(self: usize, exp: u32) (usize, bool)
        ensures |r| r.1 == pow_int(self as int, exp as int) > usize::MAX as int
        ensures |r| !r.1 ==> r.0 as int == pow_int(self as int, exp as int)
    {
        if exp == 0 {
            assert pow_int(self as int, 0) == 1 by {};
            return (1, false);
        }
        let mut base = self;
        let mut acc: usize = 1;
        let mut e = exp;
        let mut o = false;
        while e > 1
            invariant e >= 1
            invariant !o ==> self != 0 ==> acc >= 1 && base >= 1
            invariant !o ==> self == 0 ==> base == 0
            invariant !o ==> acc as int * pow_int(base as int, e as int) == pow_int(self as int, exp as int)
            invariant o ==> pow_int(self as int, exp as int) > usize::MAX as int
            decreases e
        {
            let was_o = o;
            let old_acc = acc;
            let old_base = base;
            let old_e = e;
            if (e & 1) == 1 {
                let (r, ro) = acc.overflowing_mul(base);
                acc = r;
                o = o || ro;
            }
            e = e >> 1;
            let (sq, so) = base.overflowing_mul(base);
            base = sq;
            o = o || so;
            if !was_o {
                assert (old_e & 1) as int == old_e as int % 2 && e as int == old_e as int / 2 by {};
                if o {
                    pow_int_upow_ovf(old_acc as int, old_base as int, old_e as int, usize::MAX as int);
                } else {
                    pow_int_sq_step(old_acc as int, old_base as int, old_e as int);
                    if self != 0 {
                        assert old_acc >= 1 && old_base >= 1 by {};
                        assert old_base as int * old_base as int >= 1 by {};
                        assert old_acc as int * old_base as int >= 1 by {};
                    }
                }
            }
        }
        let (r, ro) = acc.overflowing_mul(base);
        assert pow_int(base as int, 0) == 1 && pow_int(base as int, 1) == base as int by {};
        assert acc as int * pow_int(base as int, 1) == acc as int * base as int by {};
        return (r, o || ro);
    }
    /// Returns `(wrapping_add_signed(rhs), out_of_range)`.
    pub const fn overflowing_add_signed(self: usize, rhs: isize) (usize, bool)
        ensures |r| r.0 == self.wrapping_add(rhs as usize)
        ensures |r| r.1 == (self as int + rhs as int < 0 || self as int + rhs as int > usize::MAX as int)
        ensures |r| !r.1 ==> r.0 as int == self as int + rhs as int
    {
        let (r, o) = self.overflowing_add(rhs as usize);
        return (r, o != rhs < 0);
    }
    /// Returns `Some(self^exp)`, or `None` on overflow.
    pub const fn checked_pow(self: usize, exp: u32) Option<usize>
        ensures |r| switch r {
            None => pow_int(self as int, exp as int) > usize::MAX as int,
            Some(v) => v as int == pow_int(self as int, exp as int),
        }
    {
        let (r, o) = self.overflowing_pow(exp);
        if o {
            return None;
        }
        return Some(r);
    }
    /// Returns `floor(log2(self))`, or `None` if `self == 0`.
    pub const fn checked_ilog2(self: usize) Option<u32>
        panics if false
        ensures |r| switch r {
            None => self == 0,
            Some(v) => self > 0 && v < usize::BITS && pow_int(2, v as int) <= self as int && self as int < pow_int(
                2,
                v as int + 1,
            ),
        }
    {
        if self == 0 {
            return None;
        }
        return Some(self.ilog2());
    }
    /// Returns `floor(log10(self))`, or `None` if `self == 0`.
    pub const fn checked_ilog10(self: usize) Option<u32>
        panics if false
        ensures |r| switch r {
            None => self == 0,
            Some(v) => self > 0 && pow_int(10, v as int) <= self as int && self as int < pow_int(10, v as int + 1),
        }
    {
        if self == 0 {
            return None;
        }
        return Some(ilog10_u64(self as u64));
    }
    /// Returns `floor(log_base(self))`, or `None` if `base < 2` or `self == 0`.
    pub const fn checked_ilog(self: usize, base: usize) Option<u32>
        panics if false
        ensures |r| switch r {
            None => base < 2 || self == 0,
            Some(v) => base >= 2 && self > 0 && pow_int(base as int, v as int) <= self as int && self as int < pow_int(
                base as int,
                v as int + 1,
            ),
        }
    {
        if base < 2 || self == 0 {
            return None;
        }
        return Some(ilog_u64(self as u64, base as u64));
    }
    /// Returns `Some(self / rhs)`, or `None` if `rhs == 0`.
    pub const fn checked_div_euclid(self: usize, rhs: usize) Option<usize>
        ensures |r| switch r {
            None => rhs == 0,
            Some(v) => rhs != 0 && v == self / rhs,
        }
    {
        return self.checked_div(rhs);
    }
    /// Returns `Some(self % rhs)`, or `None` if `rhs == 0`.
    pub const fn checked_rem_euclid(self: usize, rhs: usize) Option<usize>
        ensures |r| switch r {
            None => rhs == 0,
            Some(v) => rhs != 0 && v == self % rhs,
        }
    {
        return self.checked_rem(rhs);
    }
    /// Adds signed offset `rhs`, returning `None` if the sum falls outside `[0, MAX]`.
    pub const fn checked_add_signed(self: usize, rhs: isize) Option<usize>
        ensures |r| switch r {
            None => self as int + rhs as int < 0 || self as int + rhs as int > usize::MAX as int,
            Some(v) => v as int == self as int + rhs as int,
        }
    {
        let (r, o) = self.overflowing_add_signed(rhs);
        if o {
            return None;
        }
        return Some(r);
    }
    /// Unsigned division `self / rhs`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn saturating_div(self: usize, rhs: usize) usize
        panics if rhs == 0
        ensures |r| r == self / rhs
    {
        return self / rhs;
    }
    /// Raises `self` to `exp`, clamped to `MAX`.
    pub const fn saturating_pow(self: usize, exp: u32) usize
        ensures |r| pow_int(self as int, exp as int) > usize::MAX as int ==> r == usize::MAX
        ensures |r| pow_int(self as int, exp as int) <= usize::MAX as int ==> r as int == pow_int(
            self as int,
            exp as int,
        )
    {
        let (r, o) = self.overflowing_pow(exp);
        if o {
            return usize::MAX;
        }
        return r;
    }
    /// Adds signed offset `rhs`, clamped to `[0, MAX]`.
    pub const fn saturating_add_signed(self: usize, rhs: isize) usize
        ensures |r| self as int + rhs as int < 0 ==> r == 0
        ensures |r| self as int + rhs as int > usize::MAX as int ==> r == usize::MAX
        ensures |r| 0 <= self as int + rhs as int && self as int + rhs as int <= usize::MAX as int ==> r as int == self as int + rhs as int
    {
        let (r, o) = self.overflowing_add(rhs as usize);
        if o == rhs < 0 {
            return r;
        }
        if o {
            return usize::MAX;
        }
        return 0;
    }
}
