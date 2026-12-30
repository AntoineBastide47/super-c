// Signed integer (`i8`..`isize`) checked, overflowing, bit, and radix methods.
import std::spec::seq as *;

extend i8 {
    /// Returns `|self|`; traps or wraps on `MIN` per build profile.
    pub const fn abs(self: i8) i8 {
        if self < 0 {
            return -self;
        }
        return self;
    }
    /// Returns `-1`, `0`, or `1` according to the sign of `self`.
    pub const fn signum(self: i8) i8 {
        if self < 0 {
            return -1;
        }
        if self > 0 {
            return 1;
        }
        return 0;
    }
    /// Returns `true` if `self > 0`.
    pub const fn is_positive(self: i8) bool {
        return self > 0;
    }
    /// Returns `true` if `self < 0`.
    pub const fn is_negative(self: i8) bool {
        return self < 0;
    }
    /// Returns the larger of `self` and `other`.
    pub const fn max(self: i8, other: i8) i8 {
        if self > other {
            return self;
        }
        return other;
    }
    /// Clamps `self` into `[min, max]`.
    ///
    /// Panics: if `min > max`.
    pub const fn clamp(self: i8, min: i8, max: i8) i8 {
        if self < min {
            return min;
        }
        if self > max {
            return max;
        }
        return self;
    }
    /// Returns `(wrapping_add(rhs), overflowed)`.
    pub const fn overflowing_add(self: i8, rhs: i8) (i8, bool)
        ensures |r| r.0 == self.wrapping_add(rhs)
        ensures |r| r.1 == (self as int + rhs as int < i8::MIN as int || self as int + rhs as int > i8::MAX as int)
        ensures |r| !r.1 ==> r.0 as int == self as int + rhs as int
    {
        let r = self.wrapping_add(rhs);
        return (r, ((self ^ r) & (rhs ^ r)) < 0);
    }
    /// Returns `(wrapping_sub(rhs), overflowed)`.
    pub const fn overflowing_sub(self: i8, rhs: i8) (i8, bool)
        ensures |r| r.0 == self.wrapping_sub(rhs)
        ensures |r| r.1 == (self as int - rhs as int < i8::MIN as int || self as int - rhs as int > i8::MAX as int)
        ensures |r| !r.1 ==> r.0 as int == self as int - rhs as int
    {
        let r = self.wrapping_sub(rhs);
        return (r, ((self ^ rhs) & (self ^ r)) < 0);
    }
    /// Returns `(wrapping_mul(rhs), overflowed)`.
    pub const fn overflowing_mul(self: i8, rhs: i8) (i8, bool)
        ensures |r| r.0 == self.wrapping_mul(rhs)
        ensures |r| r.1 == (self as int * rhs as int < i8::MIN as int || self as int * rhs as int > i8::MAX as int)
        ensures |r| !r.1 ==> r.0 as int == self as int * rhs as int
    {
        let p = self as i64 * rhs as i64;
        let r = p as i8;
        return (r, r as i64 != p);
    }
    /// Returns `Some(self + rhs)`, or `None` on overflow.
    pub const fn checked_add(self: i8, rhs: i8) Option<i8>
        ensures |r| switch r {
            None => self as int + rhs as int < i8::MIN as int || self as int + rhs as int > i8::MAX as int,
            Some(v) => v as int == self as int + rhs as int,
        }
    {
        let (r, o) = self.overflowing_add(rhs);
        if o {
            return None;
        }
        return Some(r);
    }
    /// Returns `Some(self - rhs)`, or `None` on overflow.
    pub const fn checked_sub(self: i8, rhs: i8) Option<i8>
        ensures |r| switch r {
            None => self as int - rhs as int < i8::MIN as int || self as int - rhs as int > i8::MAX as int,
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
    pub const fn checked_mul(self: i8, rhs: i8) Option<i8>
        ensures |r| switch r {
            None => self as int * rhs as int < i8::MIN as int || self as int * rhs as int > i8::MAX as int,
            Some(v) => v as int == self as int * rhs as int,
        }
    {
        let (r, o) = self.overflowing_mul(rhs);
        if o {
            return None;
        }
        return Some(r);
    }
    /// Returns `Some(self / rhs)`, or `None` for zero divisor or `MIN / -1`.
    pub const fn checked_div(self: i8, rhs: i8) Option<i8>
        ensures |r| switch r {
            None => rhs == 0 || self == i8::MIN && rhs == -1,
            Some(v) => rhs != 0 && !(self == i8::MIN && rhs == -1) && v == self / rhs,
        }
    {
        if rhs == 0 || self == i8::MIN && rhs == -1 {
            return None;
        }
        return Some(self / rhs);
    }
    /// Returns `Some(self % rhs)`, or `None` for zero divisor or `MIN % -1`.
    pub const fn checked_rem(self: i8, rhs: i8) Option<i8>
        ensures |r| switch r {
            None => rhs == 0 || self == i8::MIN && rhs == -1,
            Some(v) => rhs != 0 && !(self == i8::MIN && rhs == -1) && v == self % rhs,
        }
    {
        if rhs == 0 || self == i8::MIN && rhs == -1 {
            return None;
        }
        return Some(self % rhs);
    }
    /// Returns `Some(-self)`, or `None` when `self == MIN`.
    pub const fn checked_neg(self: i8) Option<i8>
        ensures |r| switch r {
            None => self == i8::MIN,
            Some(v) => self != i8::MIN && v as int == -(self as int),
        }
    {
        if self == i8::MIN {
            return None;
        }
        return Some(self.wrapping_neg());
    }
    /// Returns `Some(self << n)`, or `None` if `n >= BITS`.
    pub const fn checked_shl(self: i8, n: u32) Option<i8>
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
    pub const fn checked_shr(self: i8, n: u32) Option<i8>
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
    /// Counts clear (`0`) bits in the two's-complement representation.
    pub const fn count_zeros(self: i8) usize {
        return (self as u8).count_zeros();
    }
    /// Counts leading one bits (`i8::BITS` for `-1`).
    pub const fn leading_ones(self: i8) usize {
        return (self as u8).leading_ones();
    }
    /// Counts trailing one bits (`i8::BITS` for `-1`).
    pub const fn trailing_ones(self: i8) usize {
        return (self as u8).trailing_ones();
    }
    /// Reverses the byte order of `self`.
    pub const fn swap_bytes(self: i8) i8 {
        return (self as u8).swap_bytes() as i8;
    }
    /// Reverses the bit order of `self`.
    pub const fn reverse_bits(self: i8) i8 {
        return (self as u8).reverse_bits() as i8;
    }
    /// Converts `self` from native endianness to big-endian byte order.
    pub const fn to_be(self: i8) i8 {
        return (self as u8).to_be() as i8;
    }
    /// Converts `self` from native endianness to little-endian byte order.
    pub const fn to_le(self: i8) i8 {
        return (self as u8).to_le() as i8;
    }
    /// Converts big-endian value `x` to native endianness.
    pub const fn from_be(x: i8) i8 {
        return (x as u8).to_be() as i8;
    }
    /// Converts little-endian value `x` to native endianness.
    pub const fn from_le(x: i8) i8 {
        return (x as u8).to_le() as i8;
    }
    /// Returns the two's-complement bytes of `self` in big-endian order.
    pub const fn to_be_bytes(self: i8) [u8; 1] {
        return (self as u8).to_be_bytes();
    }
    /// Returns the two's-complement bytes of `self` in little-endian order.
    pub const fn to_le_bytes(self: i8) [u8; 1] {
        return (self as u8).to_le_bytes();
    }
    /// Returns the two's-complement bytes of `self` in target native byte order.
    pub const fn to_ne_bytes(self: i8) [u8; 1] {
        return (self as u8).to_ne_bytes();
    }
    /// Constructs a value from big-endian two's-complement bytes `b`.
    pub const fn from_be_bytes(b: [u8; 1]) i8 {
        return u8::from_be_bytes(b) as i8;
    }
    /// Constructs a value from little-endian two's-complement bytes `b`.
    pub const fn from_le_bytes(b: [u8; 1]) i8 {
        return u8::from_le_bytes(b) as i8;
    }
    /// Constructs a value from native-endian two's-complement bytes `b`.
    pub const fn from_ne_bytes(b: [u8; 1]) i8 {
        return u8::from_ne_bytes(b) as i8;
    }
    /// Raises `self` to `exp` (`0^0 == 1`); traps or wraps on overflow per build profile.
    pub const fn pow(self: i8, exp: u32) i8 {
        if exp == 0 {
            return 1;
        }
        let mut base = self;
        let mut acc: i8 = 1;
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
    ///
    /// Panics: if `self < 0`.
    pub const fn isqrt(self: i8) i8
        panics if self < 0
        ensures |r| r >= 0 && r as int * r as int <= self as int && (r as int + 1) * (r as int + 1) > self as int
    {
        if self < 0 {
            panic("argument of integer square root cannot be negative");
        }
        let r = (self as u8).isqrt();
        isqrt_lt_bound(r as int, self as int, 128);
        return r as i8;
    }
    /// Returns `floor(log2(self))`.
    ///
    /// Panics: if `self <= 0`.
    pub const fn ilog2(self: i8) u32
        panics if self <= 0
        ensures |r| r < 8 - 1 && pow_int(2, r as int) <= self as int && self as int < pow_int(2, r as int + 1)
    {
        if self <= 0 {
            panic("argument of integer logarithm must be positive");
        }
        let r = (self as u8).ilog2();
        pow_int_2_widths();
        pow_int_2_gt(r as int, 8 - 1);
        return r;
    }
    /// Returns `floor(log10(self))`.
    ///
    /// Panics: if `self <= 0`.
    pub const fn ilog10(self: i8) u32
        panics if self <= 0
        ensures |r| pow_int(10, r as int) <= self as int && self as int < pow_int(10, r as int + 1)
    {
        if self <= 0 {
            panic("argument of integer logarithm must be positive");
        }
        return ilog10_u64(self as u64);
    }
    /// Returns `floor(log_base(self))`.
    ///
    /// Panics: if `base < 2` or `self <= 0`.
    pub const fn ilog(self: i8, base: i8) u32
        panics if base < 2 || self <= 0
        ensures |r| pow_int(base as int, r as int) <= self as int && self as int < pow_int(base as int, r as int + 1)
    {
        if base < 2 {
            panic("base of integer logarithm must be at least 2");
        }
        if self <= 0 {
            panic("argument of integer logarithm must be positive");
        }
        return ilog_u64(self as u64, base as u64);
    }
    /// Returns exact `|self - other|` as `u8` without overflow.
    pub const fn abs_diff(self: i8, other: i8) u8 {
        if self < other {
            return (other as u8).wrapping_sub(self as u8);
        }
        return (self as u8).wrapping_sub(other as u8);
    }
    /// Returns exact `|self|` as `u8`, including for `MIN`.
    pub const fn unsigned_abs(self: i8) u8 {
        return self.wrapping_abs() as u8;
    }
    /// Computes `(self + rhs) / 2` rounded toward zero without overflow.
    pub const fn midpoint(self: i8, rhs: i8) i8 {
        let floor = (self & rhs) + ((self ^ rhs) >> 1);
        if floor < 0 && ((self ^ rhs) & 1) == 1 {
            return floor + 1;
        }
        return floor;
    }
    /// Euclidean quotient with remainder in `[0, |rhs|)`.
    ///
    /// Panics: if `rhs == 0` or on `MIN / -1`.
    pub const fn div_euclid(self: i8, rhs: i8) i8
        panics if rhs == 0 || self == i8::MIN && rhs == -1
        ensures |q| q as int == (self / rhs) as int + if self % rhs < 0 {
            if rhs > 0 {
                -1
            } else {
                1
            }
        } else {
            0
        }
        ensures |q| self as int - q as int * rhs as int >= 0
        ensures |q| self as int - q as int * rhs as int < if rhs > 0 {
            rhs as int
        } else {
            -(rhs as int)
        }
    {
        let q = self / rhs;
        if self % rhs < 0 {
            if rhs > 0 {
                return q - 1;
            }
            return q + 1;
        }
        return q;
    }
    /// Non-negative Euclidean remainder in `[0, |rhs|)`.
    ///
    /// Panics: if `rhs == 0` or on `MIN % -1`.
    pub const fn rem_euclid(self: i8, rhs: i8) i8
        panics if rhs == 0 || self == i8::MIN && rhs == -1
        ensures |r| r as int == (self % rhs) as int + if self % rhs < 0 {
            if rhs > 0 {
                rhs as int
            } else {
                -(rhs as int)
            }
        } else {
            0
        }
        ensures |r| r >= 0 && r as int < if rhs > 0 {
            rhs as int
        } else {
            -(rhs as int)
        }
    {
        let r = self % rhs;
        if r < 0 {
            return r.wrapping_add(rhs.wrapping_abs());
        }
        return r;
    }
    /// Reinterprets the two's-complement bit pattern as `u8`.
    pub const fn cast_unsigned(self: i8) u8 {
        return self as u8;
    }
    /// Truncating division with `MIN / -1` wrapping to `MIN`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn wrapping_div(self: i8, rhs: i8) i8 {
        if self == -128 && rhs == -1 {
            return -128;
        }
        return self / rhs;
    }
    /// Truncating remainder with `MIN % -1` wrapping to `0`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn wrapping_rem(self: i8, rhs: i8) i8 {
        if rhs == -1 {
            return 0;
        }
        return self % rhs;
    }
    /// Euclidean division with `MIN / -1` wrapping to `MIN`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn wrapping_div_euclid(self: i8, rhs: i8) i8 {
        if self == -128 && rhs == -1 {
            return -128;
        }
        return self.div_euclid(rhs);
    }
    /// Euclidean remainder with `MIN % -1` wrapping to `0`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn wrapping_rem_euclid(self: i8, rhs: i8) i8 {
        if rhs == -1 {
            return 0;
        }
        return self.rem_euclid(rhs);
    }
    /// Absolute value modulo `2^BITS` (`MIN` wraps to `MIN`).
    pub const fn wrapping_abs(self: i8) i8
        ensures |r| self == i8::MIN ==> r == i8::MIN
        ensures |r| self != i8::MIN ==> r >= 0 && r as int == if self < 0 {
            -(self as int)
        } else {
            self as int
        }
    {
        if self < 0 {
            return self.wrapping_neg();
        }
        return self;
    }
    /// Raises `self` to `exp` modulo `2^BITS`.
    pub const fn wrapping_pow(self: i8, exp: u32) i8 {
        return (self as u8).wrapping_pow(exp) as i8;
    }
    /// Returns `(wrapping_neg(), self == MIN)`.
    pub const fn overflowing_neg(self: i8) (i8, bool)
        ensures |r| r.0 == self.wrapping_neg() && r.1 == (self == i8::MIN)
        ensures |r| !r.1 ==> r.0 as int == -(self as int)
    {
        return (self.wrapping_neg(), self == i8::MIN);
    }
    /// Returns `(wrapping_shl(n), n >= BITS)`.
    pub const fn overflowing_shl(self: i8, n: u32) (i8, bool)
        ensures |r| r.0 == self.wrapping_shl(n) && r.1 == n >= 8
    {
        return (self.wrapping_shl(n), n >= 8);
    }
    /// Returns `(wrapping_shr(n), n >= BITS)`.
    pub const fn overflowing_shr(self: i8, n: u32) (i8, bool)
        ensures |r| r.0 == self.wrapping_shr(n) && r.1 == n >= 8
    {
        return (self.wrapping_shr(n), n >= 8);
    }
    /// Returns `(wrapping_div(rhs), self == MIN && rhs == -1)`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn overflowing_div(self: i8, rhs: i8) (i8, bool)
        panics if rhs == 0
        ensures |r| r.1 == (self == i8::MIN && rhs == -1)
        ensures |r| r.1 ==> r.0 == i8::MIN
        ensures |r| !r.1 ==> r.0 == self / rhs
    {
        if self == i8::MIN && rhs == -1 {
            return (self, true);
        }
        return (self / rhs, false);
    }
    /// Returns `(wrapping_rem(rhs), self == MIN && rhs == -1)`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn overflowing_rem(self: i8, rhs: i8) (i8, bool)
        panics if rhs == 0
        ensures |r| r.1 == (self == i8::MIN && rhs == -1)
        ensures |r| r.1 ==> r.0 == 0
        ensures |r| !r.1 ==> r.0 == self % rhs
    {
        if rhs == -1 {
            return (0, self == i8::MIN);
        }
        return (self % rhs, false);
    }
    /// Returns `(wrapping_div_euclid(rhs), self == MIN && rhs == -1)`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn overflowing_div_euclid(self: i8, rhs: i8) (i8, bool)
        panics if rhs == 0
        ensures |r| r.1 == (self == i8::MIN && rhs == -1)
        ensures |r| r.1 ==> r.0 == i8::MIN
        ensures |r| !r.1 ==> self as int - r.0 as int * rhs as int >= 0
    {
        if self == i8::MIN && rhs == -1 {
            return (self, true);
        }
        return (self.div_euclid(rhs), false);
    }
    /// Returns `(wrapping_rem_euclid(rhs), self == MIN && rhs == -1)`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn overflowing_rem_euclid(self: i8, rhs: i8) (i8, bool)
        panics if rhs == 0
        ensures |r| r.1 == (self == i8::MIN && rhs == -1)
        ensures |r| r.1 ==> r.0 == 0
        ensures |r| !r.1 ==> r.0 >= 0
    {
        if rhs == -1 {
            return (0, self == i8::MIN);
        }
        return (self.rem_euclid(rhs), false);
    }
    /// Returns `(wrapping_abs(), self == MIN)`.
    pub const fn overflowing_abs(self: i8) (i8, bool)
        ensures |r| r.1 == (self == i8::MIN)
        ensures |r| r.1 ==> r.0 == i8::MIN
        ensures |r| !r.1 ==> r.0 >= 0 && r.0 as int == if self < 0 {
            -(self as int)
        } else {
            self as int
        }
    {
        return (self.wrapping_abs(), self == i8::MIN);
    }
    /// Returns `(wrapping_pow(exp), overflowed)`.
    pub const fn overflowing_pow(self: i8, exp: u32) (i8, bool)
        ensures |r| r.1 == (pow_int(self as int, exp as int) < i8::MIN as int || pow_int(self as int, exp as int) > i8::MAX as int)
        ensures |r| !r.1 ==> r.0 as int == pow_int(self as int, exp as int)
    {
        if exp == 0 {
            assert pow_int(self as int, 0) == 1 by {};
            return (1, false);
        }
        let mut base = self;
        let mut acc: i8 = 1;
        let mut e = exp;
        let mut o = false;
        while e > 1
            invariant e >= 1
            invariant !o ==> self != 0 ==> acc != 0 && base != 0
            invariant !o ==> self == 0 ==> base == 0
            invariant !o ==> acc as int * pow_int(base as int, e as int) == pow_int(self as int, exp as int)
            invariant o ==> pow_int(self as int, exp as int) < i8::MIN as int || pow_int(self as int, exp as int) > i8::MAX as int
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
                    not_square_min(old_base as int, 11, i8::MAX as int + 1);
                    pow_int_spow_ovf(old_acc as int, old_base as int, old_e as int, i8::MIN as int, i8::MAX as int);
                } else {
                    pow_int_sq_step(old_acc as int, old_base as int, old_e as int);
                    if self != 0 {
                        assert old_acc != 0 && old_base != 0 by {};
                        mul_nz(old_base as int, old_base as int);
                        mul_nz(old_acc as int, old_base as int);
                    }
                }
            }
        }
        let (r, ro) = acc.overflowing_mul(base);
        assert pow_int(base as int, 0) == 1 && pow_int(base as int, 1) == base as int by {};
        assert acc as int * pow_int(base as int, 1) == acc as int * base as int by {};
        return (r, o || ro);
    }
    /// Returns `Some(|self|)`, or `None` when `self == MIN`.
    pub const fn checked_abs(self: i8) Option<i8>
        ensures |r| switch r {
            None => self == i8::MIN,
            Some(v) => self != i8::MIN && v >= 0 && v as int == if self < 0 {
                -(self as int)
            } else {
                self as int
            },
        }
    {
        if self == i8::MIN {
            return None;
        }
        return Some(self.wrapping_abs());
    }
    /// Returns `Some(self^exp)`, or `None` on overflow.
    pub const fn checked_pow(self: i8, exp: u32) Option<i8>
        ensures |r| switch r {
            None => pow_int(self as int, exp as int) < i8::MIN as int || pow_int(self as int, exp as int) > i8::MAX as int,
            Some(v) => v as int == pow_int(self as int, exp as int),
        }
    {
        let (r, o) = self.overflowing_pow(exp);
        if o {
            return None;
        }
        return Some(r);
    }
    /// Returns the floor integer square root, or `None` if `self < 0`.
    pub const fn checked_isqrt(self: i8) Option<i8>
        panics if false
        ensures |r| switch r {
            None => self < 0,
            Some(v) => self >= 0 && v >= 0 && v as int * v as int <= self as int && (v as int + 1) * (v as int + 1) > self as int,
        }
    {
        if self < 0 {
            return None;
        }
        let r = (self as u8).isqrt();
        isqrt_lt_bound(r as int, self as int, 128);
        return Some(r as i8);
    }
    /// Returns `floor(log2(self))`, or `None` if `self <= 0`.
    pub const fn checked_ilog2(self: i8) Option<u32>
        panics if false
        ensures |r| switch r {
            None => self <= 0,
            Some(v) => self > 0 && v < 8 - 1 && pow_int(2, v as int) <= self as int && self as int < pow_int(
                2,
                v as int + 1,
            ),
        }
    {
        if self <= 0 {
            return None;
        }
        return Some(self.ilog2());
    }
    /// Returns `floor(log10(self))`, or `None` if `self <= 0`.
    pub const fn checked_ilog10(self: i8) Option<u32>
        panics if false
        ensures |r| switch r {
            None => self <= 0,
            Some(v) => self > 0 && pow_int(10, v as int) <= self as int && self as int < pow_int(10, v as int + 1),
        }
    {
        if self <= 0 {
            return None;
        }
        return Some(ilog10_u64(self as u64));
    }
    /// Returns `floor(log_base(self))`, or `None` if `base < 2` or `self <= 0`.
    pub const fn checked_ilog(self: i8, base: i8) Option<u32>
        panics if false
        ensures |r| switch r {
            None => base < 2 || self <= 0,
            Some(v) => base >= 2 && self > 0 && pow_int(base as int, v as int) <= self as int && self as int < pow_int(
                base as int,
                v as int + 1,
            ),
        }
    {
        if base < 2 || self <= 0 {
            return None;
        }
        return Some(ilog_u64(self as u64, base as u64));
    }
    /// Returns Euclidean quotient, or `None` for zero divisor or `MIN / -1`.
    pub const fn checked_div_euclid(self: i8, rhs: i8) Option<i8>
        panics if false
        ensures |r| switch r {
            None => rhs == 0 || self == i8::MIN && rhs == -1,
            Some(q) => rhs != 0 && !(self == i8::MIN && rhs == -1) && self as int - q as int * rhs as int >= 0,
        }
    {
        if rhs == 0 || self == i8::MIN && rhs == -1 {
            return None;
        }
        return Some(self.div_euclid(rhs));
    }
    /// Returns non-negative Euclidean remainder, or `None` for zero divisor or `MIN % -1`.
    pub const fn checked_rem_euclid(self: i8, rhs: i8) Option<i8>
        panics if false
        ensures |r| switch r {
            None => rhs == 0 || self == i8::MIN && rhs == -1,
            Some(v) => rhs != 0 && !(self == i8::MIN && rhs == -1) && v >= 0 && v as int < if rhs > 0 {
                rhs as int
            } else {
                -(rhs as int)
            },
        }
    {
        if rhs == 0 || self == i8::MIN && rhs == -1 {
            return None;
        }
        return Some(self.rem_euclid(rhs));
    }
    /// Negation clamped to `MAX` for `MIN`.
    pub const fn saturating_neg(self: i8) i8
        ensures |r| self == i8::MIN ==> r == i8::MAX
        ensures |r| self != i8::MIN ==> r as int == -(self as int)
    {
        if self == i8::MIN {
            return i8::MAX;
        }
        return -self;
    }
    /// Absolute value clamped to `MAX` for `MIN`.
    pub const fn saturating_abs(self: i8) i8
        ensures |r| self == i8::MIN ==> r == i8::MAX
        ensures |r| self != i8::MIN ==> r >= 0 && r as int == if self < 0 {
            -(self as int)
        } else {
            self as int
        }
    {
        if self == i8::MIN {
            return i8::MAX;
        }
        return self.wrapping_abs();
    }
    /// Truncating division with `MIN / -1` clamped to `MAX`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn saturating_div(self: i8, rhs: i8) i8
        panics if rhs == 0
        ensures |r| self == i8::MIN && rhs == -1 ==> r == i8::MAX
        ensures |r| !(self == i8::MIN && rhs == -1) ==> r == self / rhs
    {
        if self == i8::MIN && rhs == -1 {
            return i8::MAX;
        }
        return self / rhs;
    }
    /// Raises `self` to `exp`, clamped to `[MIN, MAX]`.
    pub const fn saturating_pow(self: i8, exp: u32) i8
        ensures |r| pow_int(self as int, exp as int) < i8::MIN as int ==> r == i8::MIN
        ensures |r| pow_int(self as int, exp as int) > i8::MAX as int ==> r == i8::MAX
        ensures |r| i8::MIN as int <= pow_int(self as int, exp as int) && pow_int(self as int, exp as int) <= i8::MAX as int ==> r as int == pow_int(
            self as int,
            exp as int,
        )
    {
        let (r, o) = self.overflowing_pow(exp);
        if !o {
            return r;
        }
        pow_int_sign(self as int, exp as int);
        assert (exp & 1) as int == exp as int % 2 by {};
        if self < 0 && (exp & 1) == 1 {
            return i8::MIN;
        }
        return i8::MAX;
    }
}

extend i16 {
    /// Returns `|self|`; traps or wraps on `MIN` per build profile.
    pub const fn abs(self: i16) i16 {
        if self < 0 {
            return -self;
        }
        return self;
    }
    /// Returns `-1`, `0`, or `1` according to the sign of `self`.
    pub const fn signum(self: i16) i16 {
        if self < 0 {
            return -1;
        }
        if self > 0 {
            return 1;
        }
        return 0;
    }
    /// Returns `true` if `self > 0`.
    pub const fn is_positive(self: i16) bool {
        return self > 0;
    }
    /// Returns `true` if `self < 0`.
    pub const fn is_negative(self: i16) bool {
        return self < 0;
    }
    /// Returns the larger of `self` and `other`.
    pub const fn max(self: i16, other: i16) i16 {
        if self > other {
            return self;
        }
        return other;
    }
    /// Clamps `self` into `[min, max]`.
    ///
    /// Panics: if `min > max`.
    pub const fn clamp(self: i16, min: i16, max: i16) i16 {
        if self < min {
            return min;
        }
        if self > max {
            return max;
        }
        return self;
    }
    /// Returns `(wrapping_add(rhs), overflowed)`.
    pub const fn overflowing_add(self: i16, rhs: i16) (i16, bool)
        ensures |r| r.0 == self.wrapping_add(rhs)
        ensures |r| r.1 == (self as int + rhs as int < i16::MIN as int || self as int + rhs as int > i16::MAX as int)
        ensures |r| !r.1 ==> r.0 as int == self as int + rhs as int
    {
        let r = self.wrapping_add(rhs);
        return (r, ((self ^ r) & (rhs ^ r)) < 0);
    }
    /// Returns `(wrapping_sub(rhs), overflowed)`.
    pub const fn overflowing_sub(self: i16, rhs: i16) (i16, bool)
        ensures |r| r.0 == self.wrapping_sub(rhs)
        ensures |r| r.1 == (self as int - rhs as int < i16::MIN as int || self as int - rhs as int > i16::MAX as int)
        ensures |r| !r.1 ==> r.0 as int == self as int - rhs as int
    {
        let r = self.wrapping_sub(rhs);
        return (r, ((self ^ rhs) & (self ^ r)) < 0);
    }
    /// Returns `(wrapping_mul(rhs), overflowed)`.
    pub const fn overflowing_mul(self: i16, rhs: i16) (i16, bool)
        ensures |r| r.0 == self.wrapping_mul(rhs)
        ensures |r| r.1 == (self as int * rhs as int < i16::MIN as int || self as int * rhs as int > i16::MAX as int)
        ensures |r| !r.1 ==> r.0 as int == self as int * rhs as int
    {
        let p = self as i64 * rhs as i64;
        let r = p as i16;
        return (r, r as i64 != p);
    }
    /// Returns `Some(self + rhs)`, or `None` on overflow.
    pub const fn checked_add(self: i16, rhs: i16) Option<i16>
        ensures |r| switch r {
            None => self as int + rhs as int < i16::MIN as int || self as int + rhs as int > i16::MAX as int,
            Some(v) => v as int == self as int + rhs as int,
        }
    {
        let (r, o) = self.overflowing_add(rhs);
        if o {
            return None;
        }
        return Some(r);
    }
    /// Returns `Some(self - rhs)`, or `None` on overflow.
    pub const fn checked_sub(self: i16, rhs: i16) Option<i16>
        ensures |r| switch r {
            None => self as int - rhs as int < i16::MIN as int || self as int - rhs as int > i16::MAX as int,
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
    pub const fn checked_mul(self: i16, rhs: i16) Option<i16>
        ensures |r| switch r {
            None => self as int * rhs as int < i16::MIN as int || self as int * rhs as int > i16::MAX as int,
            Some(v) => v as int == self as int * rhs as int,
        }
    {
        let (r, o) = self.overflowing_mul(rhs);
        if o {
            return None;
        }
        return Some(r);
    }
    /// Returns `Some(self / rhs)`, or `None` for zero divisor or `MIN / -1`.
    pub const fn checked_div(self: i16, rhs: i16) Option<i16>
        ensures |r| switch r {
            None => rhs == 0 || self == i16::MIN && rhs == -1,
            Some(v) => rhs != 0 && !(self == i16::MIN && rhs == -1) && v == self / rhs,
        }
    {
        if rhs == 0 || self == i16::MIN && rhs == -1 {
            return None;
        }
        return Some(self / rhs);
    }
    /// Returns `Some(self % rhs)`, or `None` for zero divisor or `MIN % -1`.
    pub const fn checked_rem(self: i16, rhs: i16) Option<i16>
        ensures |r| switch r {
            None => rhs == 0 || self == i16::MIN && rhs == -1,
            Some(v) => rhs != 0 && !(self == i16::MIN && rhs == -1) && v == self % rhs,
        }
    {
        if rhs == 0 || self == i16::MIN && rhs == -1 {
            return None;
        }
        return Some(self % rhs);
    }
    /// Returns `Some(-self)`, or `None` when `self == MIN`.
    pub const fn checked_neg(self: i16) Option<i16>
        ensures |r| switch r {
            None => self == i16::MIN,
            Some(v) => self != i16::MIN && v as int == -(self as int),
        }
    {
        if self == i16::MIN {
            return None;
        }
        return Some(self.wrapping_neg());
    }
    /// Returns `Some(self << n)`, or `None` if `n >= BITS`.
    pub const fn checked_shl(self: i16, n: u32) Option<i16>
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
    pub const fn checked_shr(self: i16, n: u32) Option<i16>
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
    /// Counts clear (`0`) bits in the two's-complement representation.
    pub const fn count_zeros(self: i16) usize {
        return (self as u16).count_zeros();
    }
    /// Counts leading one bits (`i16::BITS` for `-1`).
    pub const fn leading_ones(self: i16) usize {
        return (self as u16).leading_ones();
    }
    /// Counts trailing one bits (`i16::BITS` for `-1`).
    pub const fn trailing_ones(self: i16) usize {
        return (self as u16).trailing_ones();
    }
    /// Reverses the byte order of `self`.
    pub const fn swap_bytes(self: i16) i16 {
        return (self as u16).swap_bytes() as i16;
    }
    /// Reverses the bit order of `self`.
    pub const fn reverse_bits(self: i16) i16 {
        return (self as u16).reverse_bits() as i16;
    }
    /// Converts `self` from native endianness to big-endian byte order.
    pub const fn to_be(self: i16) i16 {
        return (self as u16).to_be() as i16;
    }
    /// Converts `self` from native endianness to little-endian byte order.
    pub const fn to_le(self: i16) i16 {
        return (self as u16).to_le() as i16;
    }
    /// Converts big-endian value `x` to native endianness.
    pub const fn from_be(x: i16) i16 {
        return (x as u16).to_be() as i16;
    }
    /// Converts little-endian value `x` to native endianness.
    pub const fn from_le(x: i16) i16 {
        return (x as u16).to_le() as i16;
    }
    /// Returns the two's-complement bytes of `self` in big-endian order.
    pub const fn to_be_bytes(self: i16) [u8; 2] {
        return (self as u16).to_be_bytes();
    }
    /// Returns the two's-complement bytes of `self` in little-endian order.
    pub const fn to_le_bytes(self: i16) [u8; 2] {
        return (self as u16).to_le_bytes();
    }
    /// Returns the two's-complement bytes of `self` in target native byte order.
    pub const fn to_ne_bytes(self: i16) [u8; 2] {
        return (self as u16).to_ne_bytes();
    }
    /// Constructs a value from big-endian two's-complement bytes `b`.
    pub const fn from_be_bytes(b: [u8; 2]) i16 {
        return u16::from_be_bytes(b) as i16;
    }
    /// Constructs a value from little-endian two's-complement bytes `b`.
    pub const fn from_le_bytes(b: [u8; 2]) i16 {
        return u16::from_le_bytes(b) as i16;
    }
    /// Constructs a value from native-endian two's-complement bytes `b`.
    pub const fn from_ne_bytes(b: [u8; 2]) i16 {
        return u16::from_ne_bytes(b) as i16;
    }
    /// Raises `self` to `exp` (`0^0 == 1`); traps or wraps on overflow per build profile.
    pub const fn pow(self: i16, exp: u32) i16 {
        if exp == 0 {
            return 1;
        }
        let mut base = self;
        let mut acc: i16 = 1;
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
    ///
    /// Panics: if `self < 0`.
    pub const fn isqrt(self: i16) i16
        panics if self < 0
        ensures |r| r >= 0 && r as int * r as int <= self as int && (r as int + 1) * (r as int + 1) > self as int
    {
        if self < 0 {
            panic("argument of integer square root cannot be negative");
        }
        let r = (self as u16).isqrt();
        isqrt_lt_bound(r as int, self as int, 32768);
        return r as i16;
    }
    /// Returns `floor(log2(self))`.
    ///
    /// Panics: if `self <= 0`.
    pub const fn ilog2(self: i16) u32
        panics if self <= 0
        ensures |r| r < 16 - 1 && pow_int(2, r as int) <= self as int && self as int < pow_int(2, r as int + 1)
    {
        if self <= 0 {
            panic("argument of integer logarithm must be positive");
        }
        let r = (self as u16).ilog2();
        pow_int_2_widths();
        pow_int_2_gt(r as int, 16 - 1);
        return r;
    }
    /// Returns `floor(log10(self))`.
    ///
    /// Panics: if `self <= 0`.
    pub const fn ilog10(self: i16) u32
        panics if self <= 0
        ensures |r| pow_int(10, r as int) <= self as int && self as int < pow_int(10, r as int + 1)
    {
        if self <= 0 {
            panic("argument of integer logarithm must be positive");
        }
        return ilog10_u64(self as u64);
    }
    /// Returns `floor(log_base(self))`.
    ///
    /// Panics: if `base < 2` or `self <= 0`.
    pub const fn ilog(self: i16, base: i16) u32
        panics if base < 2 || self <= 0
        ensures |r| pow_int(base as int, r as int) <= self as int && self as int < pow_int(base as int, r as int + 1)
    {
        if base < 2 {
            panic("base of integer logarithm must be at least 2");
        }
        if self <= 0 {
            panic("argument of integer logarithm must be positive");
        }
        return ilog_u64(self as u64, base as u64);
    }
    /// Returns exact `|self - other|` as `u16` without overflow.
    pub const fn abs_diff(self: i16, other: i16) u16 {
        if self < other {
            return (other as u16).wrapping_sub(self as u16);
        }
        return (self as u16).wrapping_sub(other as u16);
    }
    /// Returns exact `|self|` as `u16`, including for `MIN`.
    pub const fn unsigned_abs(self: i16) u16 {
        return self.wrapping_abs() as u16;
    }
    /// Computes `(self + rhs) / 2` rounded toward zero without overflow.
    pub const fn midpoint(self: i16, rhs: i16) i16 {
        let floor = (self & rhs) + ((self ^ rhs) >> 1);
        if floor < 0 && ((self ^ rhs) & 1) == 1 {
            return floor + 1;
        }
        return floor;
    }
    /// Euclidean quotient with remainder in `[0, |rhs|)`.
    ///
    /// Panics: if `rhs == 0` or on `MIN / -1`.
    pub const fn div_euclid(self: i16, rhs: i16) i16
        panics if rhs == 0 || self == i16::MIN && rhs == -1
        ensures |q| q as int == (self / rhs) as int + if self % rhs < 0 {
            if rhs > 0 {
                -1
            } else {
                1
            }
        } else {
            0
        }
        ensures |q| self as int - q as int * rhs as int >= 0
        ensures |q| self as int - q as int * rhs as int < if rhs > 0 {
            rhs as int
        } else {
            -(rhs as int)
        }
    {
        let q = self / rhs;
        if self % rhs < 0 {
            if rhs > 0 {
                return q - 1;
            }
            return q + 1;
        }
        return q;
    }
    /// Non-negative Euclidean remainder in `[0, |rhs|)`.
    ///
    /// Panics: if `rhs == 0` or on `MIN % -1`.
    pub const fn rem_euclid(self: i16, rhs: i16) i16
        panics if rhs == 0 || self == i16::MIN && rhs == -1
        ensures |r| r as int == (self % rhs) as int + if self % rhs < 0 {
            if rhs > 0 {
                rhs as int
            } else {
                -(rhs as int)
            }
        } else {
            0
        }
        ensures |r| r >= 0 && r as int < if rhs > 0 {
            rhs as int
        } else {
            -(rhs as int)
        }
    {
        let r = self % rhs;
        if r < 0 {
            return r.wrapping_add(rhs.wrapping_abs());
        }
        return r;
    }
    /// Reinterprets the two's-complement bit pattern as `u16`.
    pub const fn cast_unsigned(self: i16) u16 {
        return self as u16;
    }
    /// Truncating division with `MIN / -1` wrapping to `MIN`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn wrapping_div(self: i16, rhs: i16) i16 {
        if self == -32768 && rhs == -1 {
            return -32768;
        }
        return self / rhs;
    }
    /// Truncating remainder with `MIN % -1` wrapping to `0`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn wrapping_rem(self: i16, rhs: i16) i16 {
        if rhs == -1 {
            return 0;
        }
        return self % rhs;
    }
    /// Euclidean division with `MIN / -1` wrapping to `MIN`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn wrapping_div_euclid(self: i16, rhs: i16) i16 {
        if self == -32768 && rhs == -1 {
            return -32768;
        }
        return self.div_euclid(rhs);
    }
    /// Euclidean remainder with `MIN % -1` wrapping to `0`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn wrapping_rem_euclid(self: i16, rhs: i16) i16 {
        if rhs == -1 {
            return 0;
        }
        return self.rem_euclid(rhs);
    }
    /// Absolute value modulo `2^BITS` (`MIN` wraps to `MIN`).
    pub const fn wrapping_abs(self: i16) i16
        ensures |r| self == i16::MIN ==> r == i16::MIN
        ensures |r| self != i16::MIN ==> r >= 0 && r as int == if self < 0 {
            -(self as int)
        } else {
            self as int
        }
    {
        if self < 0 {
            return self.wrapping_neg();
        }
        return self;
    }
    /// Raises `self` to `exp` modulo `2^BITS`.
    pub const fn wrapping_pow(self: i16, exp: u32) i16 {
        return (self as u16).wrapping_pow(exp) as i16;
    }
    /// Returns `(wrapping_neg(), self == MIN)`.
    pub const fn overflowing_neg(self: i16) (i16, bool)
        ensures |r| r.0 == self.wrapping_neg() && r.1 == (self == i16::MIN)
        ensures |r| !r.1 ==> r.0 as int == -(self as int)
    {
        return (self.wrapping_neg(), self == i16::MIN);
    }
    /// Returns `(wrapping_shl(n), n >= BITS)`.
    pub const fn overflowing_shl(self: i16, n: u32) (i16, bool)
        ensures |r| r.0 == self.wrapping_shl(n) && r.1 == n >= 16
    {
        return (self.wrapping_shl(n), n >= 16);
    }
    /// Returns `(wrapping_shr(n), n >= BITS)`.
    pub const fn overflowing_shr(self: i16, n: u32) (i16, bool)
        ensures |r| r.0 == self.wrapping_shr(n) && r.1 == n >= 16
    {
        return (self.wrapping_shr(n), n >= 16);
    }
    /// Returns `(wrapping_div(rhs), self == MIN && rhs == -1)`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn overflowing_div(self: i16, rhs: i16) (i16, bool)
        panics if rhs == 0
        ensures |r| r.1 == (self == i16::MIN && rhs == -1)
        ensures |r| r.1 ==> r.0 == i16::MIN
        ensures |r| !r.1 ==> r.0 == self / rhs
    {
        if self == i16::MIN && rhs == -1 {
            return (self, true);
        }
        return (self / rhs, false);
    }
    /// Returns `(wrapping_rem(rhs), self == MIN && rhs == -1)`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn overflowing_rem(self: i16, rhs: i16) (i16, bool)
        panics if rhs == 0
        ensures |r| r.1 == (self == i16::MIN && rhs == -1)
        ensures |r| r.1 ==> r.0 == 0
        ensures |r| !r.1 ==> r.0 == self % rhs
    {
        if rhs == -1 {
            return (0, self == i16::MIN);
        }
        return (self % rhs, false);
    }
    /// Returns `(wrapping_div_euclid(rhs), self == MIN && rhs == -1)`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn overflowing_div_euclid(self: i16, rhs: i16) (i16, bool)
        panics if rhs == 0
        ensures |r| r.1 == (self == i16::MIN && rhs == -1)
        ensures |r| r.1 ==> r.0 == i16::MIN
        ensures |r| !r.1 ==> self as int - r.0 as int * rhs as int >= 0
    {
        if self == i16::MIN && rhs == -1 {
            return (self, true);
        }
        return (self.div_euclid(rhs), false);
    }
    /// Returns `(wrapping_rem_euclid(rhs), self == MIN && rhs == -1)`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn overflowing_rem_euclid(self: i16, rhs: i16) (i16, bool)
        panics if rhs == 0
        ensures |r| r.1 == (self == i16::MIN && rhs == -1)
        ensures |r| r.1 ==> r.0 == 0
        ensures |r| !r.1 ==> r.0 >= 0
    {
        if rhs == -1 {
            return (0, self == i16::MIN);
        }
        return (self.rem_euclid(rhs), false);
    }
    /// Returns `(wrapping_abs(), self == MIN)`.
    pub const fn overflowing_abs(self: i16) (i16, bool)
        ensures |r| r.1 == (self == i16::MIN)
        ensures |r| r.1 ==> r.0 == i16::MIN
        ensures |r| !r.1 ==> r.0 >= 0 && r.0 as int == if self < 0 {
            -(self as int)
        } else {
            self as int
        }
    {
        return (self.wrapping_abs(), self == i16::MIN);
    }
    /// Returns `(wrapping_pow(exp), overflowed)`.
    pub const fn overflowing_pow(self: i16, exp: u32) (i16, bool)
        ensures |r| r.1 == (pow_int(self as int, exp as int) < i16::MIN as int || pow_int(self as int, exp as int) > i16::MAX as int)
        ensures |r| !r.1 ==> r.0 as int == pow_int(self as int, exp as int)
    {
        if exp == 0 {
            assert pow_int(self as int, 0) == 1 by {};
            return (1, false);
        }
        let mut base = self;
        let mut acc: i16 = 1;
        let mut e = exp;
        let mut o = false;
        while e > 1
            invariant e >= 1
            invariant !o ==> self != 0 ==> acc != 0 && base != 0
            invariant !o ==> self == 0 ==> base == 0
            invariant !o ==> acc as int * pow_int(base as int, e as int) == pow_int(self as int, exp as int)
            invariant o ==> pow_int(self as int, exp as int) < i16::MIN as int || pow_int(self as int, exp as int) > i16::MAX as int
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
                    not_square_min(old_base as int, 181, i16::MAX as int + 1);
                    pow_int_spow_ovf(old_acc as int, old_base as int, old_e as int, i16::MIN as int, i16::MAX as int);
                } else {
                    pow_int_sq_step(old_acc as int, old_base as int, old_e as int);
                    if self != 0 {
                        assert old_acc != 0 && old_base != 0 by {};
                        mul_nz(old_base as int, old_base as int);
                        mul_nz(old_acc as int, old_base as int);
                    }
                }
            }
        }
        let (r, ro) = acc.overflowing_mul(base);
        assert pow_int(base as int, 0) == 1 && pow_int(base as int, 1) == base as int by {};
        assert acc as int * pow_int(base as int, 1) == acc as int * base as int by {};
        return (r, o || ro);
    }
    /// Returns `Some(|self|)`, or `None` when `self == MIN`.
    pub const fn checked_abs(self: i16) Option<i16>
        ensures |r| switch r {
            None => self == i16::MIN,
            Some(v) => self != i16::MIN && v >= 0 && v as int == if self < 0 {
                -(self as int)
            } else {
                self as int
            },
        }
    {
        if self == i16::MIN {
            return None;
        }
        return Some(self.wrapping_abs());
    }
    /// Returns `Some(self^exp)`, or `None` on overflow.
    pub const fn checked_pow(self: i16, exp: u32) Option<i16>
        ensures |r| switch r {
            None => pow_int(self as int, exp as int) < i16::MIN as int || pow_int(self as int, exp as int) > i16::MAX as int,
            Some(v) => v as int == pow_int(self as int, exp as int),
        }
    {
        let (r, o) = self.overflowing_pow(exp);
        if o {
            return None;
        }
        return Some(r);
    }
    /// Returns the floor integer square root, or `None` if `self < 0`.
    pub const fn checked_isqrt(self: i16) Option<i16>
        panics if false
        ensures |r| switch r {
            None => self < 0,
            Some(v) => self >= 0 && v >= 0 && v as int * v as int <= self as int && (v as int + 1) * (v as int + 1) > self as int,
        }
    {
        if self < 0 {
            return None;
        }
        let r = (self as u16).isqrt();
        isqrt_lt_bound(r as int, self as int, 32768);
        return Some(r as i16);
    }
    /// Returns `floor(log2(self))`, or `None` if `self <= 0`.
    pub const fn checked_ilog2(self: i16) Option<u32>
        panics if false
        ensures |r| switch r {
            None => self <= 0,
            Some(v) => self > 0 && v < 16 - 1 && pow_int(2, v as int) <= self as int && self as int < pow_int(
                2,
                v as int + 1,
            ),
        }
    {
        if self <= 0 {
            return None;
        }
        return Some(self.ilog2());
    }
    /// Returns `floor(log10(self))`, or `None` if `self <= 0`.
    pub const fn checked_ilog10(self: i16) Option<u32>
        panics if false
        ensures |r| switch r {
            None => self <= 0,
            Some(v) => self > 0 && pow_int(10, v as int) <= self as int && self as int < pow_int(10, v as int + 1),
        }
    {
        if self <= 0 {
            return None;
        }
        return Some(ilog10_u64(self as u64));
    }
    /// Returns `floor(log_base(self))`, or `None` if `base < 2` or `self <= 0`.
    pub const fn checked_ilog(self: i16, base: i16) Option<u32>
        panics if false
        ensures |r| switch r {
            None => base < 2 || self <= 0,
            Some(v) => base >= 2 && self > 0 && pow_int(base as int, v as int) <= self as int && self as int < pow_int(
                base as int,
                v as int + 1,
            ),
        }
    {
        if base < 2 || self <= 0 {
            return None;
        }
        return Some(ilog_u64(self as u64, base as u64));
    }
    /// Returns Euclidean quotient, or `None` for zero divisor or `MIN / -1`.
    pub const fn checked_div_euclid(self: i16, rhs: i16) Option<i16>
        panics if false
        ensures |r| switch r {
            None => rhs == 0 || self == i16::MIN && rhs == -1,
            Some(q) => rhs != 0 && !(self == i16::MIN && rhs == -1) && self as int - q as int * rhs as int >= 0,
        }
    {
        if rhs == 0 || self == i16::MIN && rhs == -1 {
            return None;
        }
        return Some(self.div_euclid(rhs));
    }
    /// Returns non-negative Euclidean remainder, or `None` for zero divisor or `MIN % -1`.
    pub const fn checked_rem_euclid(self: i16, rhs: i16) Option<i16>
        panics if false
        ensures |r| switch r {
            None => rhs == 0 || self == i16::MIN && rhs == -1,
            Some(v) => rhs != 0 && !(self == i16::MIN && rhs == -1) && v >= 0 && v as int < if rhs > 0 {
                rhs as int
            } else {
                -(rhs as int)
            },
        }
    {
        if rhs == 0 || self == i16::MIN && rhs == -1 {
            return None;
        }
        return Some(self.rem_euclid(rhs));
    }
    /// Negation clamped to `MAX` for `MIN`.
    pub const fn saturating_neg(self: i16) i16
        ensures |r| self == i16::MIN ==> r == i16::MAX
        ensures |r| self != i16::MIN ==> r as int == -(self as int)
    {
        if self == i16::MIN {
            return i16::MAX;
        }
        return -self;
    }
    /// Absolute value clamped to `MAX` for `MIN`.
    pub const fn saturating_abs(self: i16) i16
        ensures |r| self == i16::MIN ==> r == i16::MAX
        ensures |r| self != i16::MIN ==> r >= 0 && r as int == if self < 0 {
            -(self as int)
        } else {
            self as int
        }
    {
        if self == i16::MIN {
            return i16::MAX;
        }
        return self.wrapping_abs();
    }
    /// Truncating division with `MIN / -1` clamped to `MAX`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn saturating_div(self: i16, rhs: i16) i16
        panics if rhs == 0
        ensures |r| self == i16::MIN && rhs == -1 ==> r == i16::MAX
        ensures |r| !(self == i16::MIN && rhs == -1) ==> r == self / rhs
    {
        if self == i16::MIN && rhs == -1 {
            return i16::MAX;
        }
        return self / rhs;
    }
    /// Raises `self` to `exp`, clamped to `[MIN, MAX]`.
    pub const fn saturating_pow(self: i16, exp: u32) i16
        ensures |r| pow_int(self as int, exp as int) < i16::MIN as int ==> r == i16::MIN
        ensures |r| pow_int(self as int, exp as int) > i16::MAX as int ==> r == i16::MAX
        ensures |r| i16::MIN as int <= pow_int(self as int, exp as int) && pow_int(self as int, exp as int) <= i16::MAX as int ==> r as int == pow_int(
            self as int,
            exp as int,
        )
    {
        let (r, o) = self.overflowing_pow(exp);
        if !o {
            return r;
        }
        pow_int_sign(self as int, exp as int);
        assert (exp & 1) as int == exp as int % 2 by {};
        if self < 0 && (exp & 1) == 1 {
            return i16::MIN;
        }
        return i16::MAX;
    }
}

extend i32 {
    /// Returns `|self|`; traps or wraps on `MIN` per build profile.
    pub const fn abs(self: i32) i32 {
        if self < 0 {
            return -self;
        }
        return self;
    }
    /// Returns `-1`, `0`, or `1` according to the sign of `self`.
    pub const fn signum(self: i32) i32 {
        if self < 0 {
            return -1;
        }
        if self > 0 {
            return 1;
        }
        return 0;
    }
    /// Returns `true` if `self > 0`.
    pub const fn is_positive(self: i32) bool {
        return self > 0;
    }
    /// Returns `true` if `self < 0`.
    pub const fn is_negative(self: i32) bool {
        return self < 0;
    }
    /// Returns the larger of `self` and `other`.
    pub const fn max(self: i32, other: i32) i32 {
        if self > other {
            return self;
        }
        return other;
    }
    /// Clamps `self` into `[min, max]`.
    ///
    /// Panics: if `min > max`.
    pub const fn clamp(self: i32, min: i32, max: i32) i32 {
        if self < min {
            return min;
        }
        if self > max {
            return max;
        }
        return self;
    }
    /// Returns `(wrapping_add(rhs), overflowed)`.
    pub const fn overflowing_add(self: i32, rhs: i32) (i32, bool)
        ensures |r| r.0 == self.wrapping_add(rhs)
        ensures |r| r.1 == (self as int + rhs as int < i32::MIN as int || self as int + rhs as int > i32::MAX as int)
        ensures |r| !r.1 ==> r.0 as int == self as int + rhs as int
    {
        let r = self.wrapping_add(rhs);
        return (r, ((self ^ r) & (rhs ^ r)) < 0);
    }
    /// Returns `(wrapping_sub(rhs), overflowed)`.
    pub const fn overflowing_sub(self: i32, rhs: i32) (i32, bool)
        ensures |r| r.0 == self.wrapping_sub(rhs)
        ensures |r| r.1 == (self as int - rhs as int < i32::MIN as int || self as int - rhs as int > i32::MAX as int)
        ensures |r| !r.1 ==> r.0 as int == self as int - rhs as int
    {
        let r = self.wrapping_sub(rhs);
        return (r, ((self ^ rhs) & (self ^ r)) < 0);
    }
    /// Returns `(wrapping_mul(rhs), overflowed)`.
    pub const fn overflowing_mul(self: i32, rhs: i32) (i32, bool)
        ensures |r| r.0 == self.wrapping_mul(rhs)
        ensures |r| r.1 == (self as int * rhs as int < i32::MIN as int || self as int * rhs as int > i32::MAX as int)
        ensures |r| !r.1 ==> r.0 as int == self as int * rhs as int
    {
        let p = self as i64 * rhs as i64;
        let r = p as i32;
        return (r, r as i64 != p);
    }
    /// Returns `Some(self + rhs)`, or `None` on overflow.
    pub const fn checked_add(self: i32, rhs: i32) Option<i32>
        ensures |r| switch r {
            None => self as int + rhs as int < i32::MIN as int || self as int + rhs as int > i32::MAX as int,
            Some(v) => v as int == self as int + rhs as int,
        }
    {
        let (r, o) = self.overflowing_add(rhs);
        if o {
            return None;
        }
        return Some(r);
    }
    /// Returns `Some(self - rhs)`, or `None` on overflow.
    pub const fn checked_sub(self: i32, rhs: i32) Option<i32>
        ensures |r| switch r {
            None => self as int - rhs as int < i32::MIN as int || self as int - rhs as int > i32::MAX as int,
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
    pub const fn checked_mul(self: i32, rhs: i32) Option<i32>
        ensures |r| switch r {
            None => self as int * rhs as int < i32::MIN as int || self as int * rhs as int > i32::MAX as int,
            Some(v) => v as int == self as int * rhs as int,
        }
    {
        let (r, o) = self.overflowing_mul(rhs);
        if o {
            return None;
        }
        return Some(r);
    }
    /// Returns `Some(self / rhs)`, or `None` for zero divisor or `MIN / -1`.
    pub const fn checked_div(self: i32, rhs: i32) Option<i32>
        ensures |r| switch r {
            None => rhs == 0 || self == i32::MIN && rhs == -1,
            Some(v) => rhs != 0 && !(self == i32::MIN && rhs == -1) && v == self / rhs,
        }
    {
        if rhs == 0 || self == i32::MIN && rhs == -1 {
            return None;
        }
        return Some(self / rhs);
    }
    /// Returns `Some(self % rhs)`, or `None` for zero divisor or `MIN % -1`.
    pub const fn checked_rem(self: i32, rhs: i32) Option<i32>
        ensures |r| switch r {
            None => rhs == 0 || self == i32::MIN && rhs == -1,
            Some(v) => rhs != 0 && !(self == i32::MIN && rhs == -1) && v == self % rhs,
        }
    {
        if rhs == 0 || self == i32::MIN && rhs == -1 {
            return None;
        }
        return Some(self % rhs);
    }
    /// Returns `Some(-self)`, or `None` when `self == MIN`.
    pub const fn checked_neg(self: i32) Option<i32>
        ensures |r| switch r {
            None => self == i32::MIN,
            Some(v) => self != i32::MIN && v as int == -(self as int),
        }
    {
        if self == i32::MIN {
            return None;
        }
        return Some(self.wrapping_neg());
    }
    /// Returns `Some(self << n)`, or `None` if `n >= BITS`.
    pub const fn checked_shl(self: i32, n: u32) Option<i32>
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
    pub const fn checked_shr(self: i32, n: u32) Option<i32>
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
    /// Counts clear (`0`) bits in the two's-complement representation.
    pub const fn count_zeros(self: i32) usize {
        return (self as u32).count_zeros();
    }
    /// Counts leading one bits (`i32::BITS` for `-1`).
    pub const fn leading_ones(self: i32) usize {
        return (self as u32).leading_ones();
    }
    /// Counts trailing one bits (`i32::BITS` for `-1`).
    pub const fn trailing_ones(self: i32) usize {
        return (self as u32).trailing_ones();
    }
    /// Reverses the byte order of `self`.
    pub const fn swap_bytes(self: i32) i32 {
        return (self as u32).swap_bytes() as i32;
    }
    /// Reverses the bit order of `self`.
    pub const fn reverse_bits(self: i32) i32 {
        return (self as u32).reverse_bits() as i32;
    }
    /// Converts `self` from native endianness to big-endian byte order.
    pub const fn to_be(self: i32) i32 {
        return (self as u32).to_be() as i32;
    }
    /// Converts `self` from native endianness to little-endian byte order.
    pub const fn to_le(self: i32) i32 {
        return (self as u32).to_le() as i32;
    }
    /// Converts big-endian value `x` to native endianness.
    pub const fn from_be(x: i32) i32 {
        return (x as u32).to_be() as i32;
    }
    /// Converts little-endian value `x` to native endianness.
    pub const fn from_le(x: i32) i32 {
        return (x as u32).to_le() as i32;
    }
    /// Returns the two's-complement bytes of `self` in big-endian order.
    pub const fn to_be_bytes(self: i32) [u8; 4] {
        return (self as u32).to_be_bytes();
    }
    /// Returns the two's-complement bytes of `self` in little-endian order.
    pub const fn to_le_bytes(self: i32) [u8; 4] {
        return (self as u32).to_le_bytes();
    }
    /// Returns the two's-complement bytes of `self` in target native byte order.
    pub const fn to_ne_bytes(self: i32) [u8; 4] {
        return (self as u32).to_ne_bytes();
    }
    /// Constructs a value from big-endian two's-complement bytes `b`.
    pub const fn from_be_bytes(b: [u8; 4]) i32 {
        return u32::from_be_bytes(b) as i32;
    }
    /// Constructs a value from little-endian two's-complement bytes `b`.
    pub const fn from_le_bytes(b: [u8; 4]) i32 {
        return u32::from_le_bytes(b) as i32;
    }
    /// Constructs a value from native-endian two's-complement bytes `b`.
    pub const fn from_ne_bytes(b: [u8; 4]) i32 {
        return u32::from_ne_bytes(b) as i32;
    }
    /// Raises `self` to `exp` (`0^0 == 1`); traps or wraps on overflow per build profile.
    pub const fn pow(self: i32, exp: u32) i32 {
        if exp == 0 {
            return 1;
        }
        let mut base = self;
        let mut acc: i32 = 1;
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
    ///
    /// Panics: if `self < 0`.
    pub const fn isqrt(self: i32) i32
        panics if self < 0
        ensures |r| r >= 0 && r as int * r as int <= self as int && (r as int + 1) * (r as int + 1) > self as int
    {
        if self < 0 {
            panic("argument of integer square root cannot be negative");
        }
        let r = (self as u32).isqrt();
        isqrt_lt_bound(r as int, self as int, 65536);
        return r as i32;
    }
    /// Returns `floor(log2(self))`.
    ///
    /// Panics: if `self <= 0`.
    pub const fn ilog2(self: i32) u32
        panics if self <= 0
        ensures |r| r < 32 - 1 && pow_int(2, r as int) <= self as int && self as int < pow_int(2, r as int + 1)
    {
        if self <= 0 {
            panic("argument of integer logarithm must be positive");
        }
        let r = (self as u32).ilog2();
        pow_int_2_widths();
        pow_int_2_gt(r as int, 32 - 1);
        return r;
    }
    /// Returns `floor(log10(self))`.
    ///
    /// Panics: if `self <= 0`.
    pub const fn ilog10(self: i32) u32
        panics if self <= 0
        ensures |r| pow_int(10, r as int) <= self as int && self as int < pow_int(10, r as int + 1)
    {
        if self <= 0 {
            panic("argument of integer logarithm must be positive");
        }
        return ilog10_u64(self as u64);
    }
    /// Returns `floor(log_base(self))`.
    ///
    /// Panics: if `base < 2` or `self <= 0`.
    pub const fn ilog(self: i32, base: i32) u32
        panics if base < 2 || self <= 0
        ensures |r| pow_int(base as int, r as int) <= self as int && self as int < pow_int(base as int, r as int + 1)
    {
        if base < 2 {
            panic("base of integer logarithm must be at least 2");
        }
        if self <= 0 {
            panic("argument of integer logarithm must be positive");
        }
        return ilog_u64(self as u64, base as u64);
    }
    /// Returns exact `|self - other|` as `u32` without overflow.
    pub const fn abs_diff(self: i32, other: i32) u32 {
        if self < other {
            return (other as u32).wrapping_sub(self as u32);
        }
        return (self as u32).wrapping_sub(other as u32);
    }
    /// Returns exact `|self|` as `u32`, including for `MIN`.
    pub const fn unsigned_abs(self: i32) u32 {
        return self.wrapping_abs() as u32;
    }
    /// Computes `(self + rhs) / 2` rounded toward zero without overflow.
    pub const fn midpoint(self: i32, rhs: i32) i32 {
        let floor = (self & rhs) + ((self ^ rhs) >> 1);
        if floor < 0 && ((self ^ rhs) & 1) == 1 {
            return floor + 1;
        }
        return floor;
    }
    /// Euclidean quotient with remainder in `[0, |rhs|)`.
    ///
    /// Panics: if `rhs == 0` or on `MIN / -1`.
    pub const fn div_euclid(self: i32, rhs: i32) i32
        panics if rhs == 0 || self == i32::MIN && rhs == -1
        ensures |q| q as int == (self / rhs) as int + if self % rhs < 0 {
            if rhs > 0 {
                -1
            } else {
                1
            }
        } else {
            0
        }
        ensures |q| self as int - q as int * rhs as int >= 0
        ensures |q| self as int - q as int * rhs as int < if rhs > 0 {
            rhs as int
        } else {
            -(rhs as int)
        }
    {
        let q = self / rhs;
        if self % rhs < 0 {
            if rhs > 0 {
                return q - 1;
            }
            return q + 1;
        }
        return q;
    }
    /// Non-negative Euclidean remainder in `[0, |rhs|)`.
    ///
    /// Panics: if `rhs == 0` or on `MIN % -1`.
    pub const fn rem_euclid(self: i32, rhs: i32) i32
        panics if rhs == 0 || self == i32::MIN && rhs == -1
        ensures |r| r as int == (self % rhs) as int + if self % rhs < 0 {
            if rhs > 0 {
                rhs as int
            } else {
                -(rhs as int)
            }
        } else {
            0
        }
        ensures |r| r >= 0 && r as int < if rhs > 0 {
            rhs as int
        } else {
            -(rhs as int)
        }
    {
        let r = self % rhs;
        if r < 0 {
            return r.wrapping_add(rhs.wrapping_abs());
        }
        return r;
    }
    /// Reinterprets the two's-complement bit pattern as `u32`.
    pub const fn cast_unsigned(self: i32) u32 {
        return self as u32;
    }
    /// Truncating division with `MIN / -1` wrapping to `MIN`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn wrapping_div(self: i32, rhs: i32) i32 {
        if self == -2147483648 && rhs == -1 {
            return -2147483648;
        }
        return self / rhs;
    }
    /// Truncating remainder with `MIN % -1` wrapping to `0`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn wrapping_rem(self: i32, rhs: i32) i32 {
        if rhs == -1 {
            return 0;
        }
        return self % rhs;
    }
    /// Euclidean division with `MIN / -1` wrapping to `MIN`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn wrapping_div_euclid(self: i32, rhs: i32) i32 {
        if self == -2147483648 && rhs == -1 {
            return -2147483648;
        }
        return self.div_euclid(rhs);
    }
    /// Euclidean remainder with `MIN % -1` wrapping to `0`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn wrapping_rem_euclid(self: i32, rhs: i32) i32 {
        if rhs == -1 {
            return 0;
        }
        return self.rem_euclid(rhs);
    }
    /// Absolute value modulo `2^BITS` (`MIN` wraps to `MIN`).
    pub const fn wrapping_abs(self: i32) i32
        ensures |r| self == i32::MIN ==> r == i32::MIN
        ensures |r| self != i32::MIN ==> r >= 0 && r as int == if self < 0 {
            -(self as int)
        } else {
            self as int
        }
    {
        if self < 0 {
            return self.wrapping_neg();
        }
        return self;
    }
    /// Raises `self` to `exp` modulo `2^BITS`.
    pub const fn wrapping_pow(self: i32, exp: u32) i32 {
        return (self as u32).wrapping_pow(exp) as i32;
    }
    /// Returns `(wrapping_neg(), self == MIN)`.
    pub const fn overflowing_neg(self: i32) (i32, bool)
        ensures |r| r.0 == self.wrapping_neg() && r.1 == (self == i32::MIN)
        ensures |r| !r.1 ==> r.0 as int == -(self as int)
    {
        return (self.wrapping_neg(), self == i32::MIN);
    }
    /// Returns `(wrapping_shl(n), n >= BITS)`.
    pub const fn overflowing_shl(self: i32, n: u32) (i32, bool)
        ensures |r| r.0 == self.wrapping_shl(n) && r.1 == n >= 32
    {
        return (self.wrapping_shl(n), n >= 32);
    }
    /// Returns `(wrapping_shr(n), n >= BITS)`.
    pub const fn overflowing_shr(self: i32, n: u32) (i32, bool)
        ensures |r| r.0 == self.wrapping_shr(n) && r.1 == n >= 32
    {
        return (self.wrapping_shr(n), n >= 32);
    }
    /// Returns `(wrapping_div(rhs), self == MIN && rhs == -1)`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn overflowing_div(self: i32, rhs: i32) (i32, bool)
        panics if rhs == 0
        ensures |r| r.1 == (self == i32::MIN && rhs == -1)
        ensures |r| r.1 ==> r.0 == i32::MIN
        ensures |r| !r.1 ==> r.0 == self / rhs
    {
        if self == i32::MIN && rhs == -1 {
            return (self, true);
        }
        return (self / rhs, false);
    }
    /// Returns `(wrapping_rem(rhs), self == MIN && rhs == -1)`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn overflowing_rem(self: i32, rhs: i32) (i32, bool)
        panics if rhs == 0
        ensures |r| r.1 == (self == i32::MIN && rhs == -1)
        ensures |r| r.1 ==> r.0 == 0
        ensures |r| !r.1 ==> r.0 == self % rhs
    {
        if rhs == -1 {
            return (0, self == i32::MIN);
        }
        return (self % rhs, false);
    }
    /// Returns `(wrapping_div_euclid(rhs), self == MIN && rhs == -1)`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn overflowing_div_euclid(self: i32, rhs: i32) (i32, bool)
        panics if rhs == 0
        ensures |r| r.1 == (self == i32::MIN && rhs == -1)
        ensures |r| r.1 ==> r.0 == i32::MIN
        ensures |r| !r.1 ==> self as int - r.0 as int * rhs as int >= 0
    {
        if self == i32::MIN && rhs == -1 {
            return (self, true);
        }
        return (self.div_euclid(rhs), false);
    }
    /// Returns `(wrapping_rem_euclid(rhs), self == MIN && rhs == -1)`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn overflowing_rem_euclid(self: i32, rhs: i32) (i32, bool)
        panics if rhs == 0
        ensures |r| r.1 == (self == i32::MIN && rhs == -1)
        ensures |r| r.1 ==> r.0 == 0
        ensures |r| !r.1 ==> r.0 >= 0
    {
        if rhs == -1 {
            return (0, self == i32::MIN);
        }
        return (self.rem_euclid(rhs), false);
    }
    /// Returns `(wrapping_abs(), self == MIN)`.
    pub const fn overflowing_abs(self: i32) (i32, bool)
        ensures |r| r.1 == (self == i32::MIN)
        ensures |r| r.1 ==> r.0 == i32::MIN
        ensures |r| !r.1 ==> r.0 >= 0 && r.0 as int == if self < 0 {
            -(self as int)
        } else {
            self as int
        }
    {
        return (self.wrapping_abs(), self == i32::MIN);
    }
    /// Returns `(wrapping_pow(exp), overflowed)`.
    pub const fn overflowing_pow(self: i32, exp: u32) (i32, bool)
        ensures |r| r.1 == (pow_int(self as int, exp as int) < i32::MIN as int || pow_int(self as int, exp as int) > i32::MAX as int)
        ensures |r| !r.1 ==> r.0 as int == pow_int(self as int, exp as int)
    {
        if exp == 0 {
            assert pow_int(self as int, 0) == 1 by {};
            return (1, false);
        }
        let mut base = self;
        let mut acc: i32 = 1;
        let mut e = exp;
        let mut o = false;
        while e > 1
            invariant e >= 1
            invariant !o ==> self != 0 ==> acc != 0 && base != 0
            invariant !o ==> self == 0 ==> base == 0
            invariant !o ==> acc as int * pow_int(base as int, e as int) == pow_int(self as int, exp as int)
            invariant o ==> pow_int(self as int, exp as int) < i32::MIN as int || pow_int(self as int, exp as int) > i32::MAX as int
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
                    not_square_min(old_base as int, 46340, i32::MAX as int + 1);
                    pow_int_spow_ovf(old_acc as int, old_base as int, old_e as int, i32::MIN as int, i32::MAX as int);
                } else {
                    pow_int_sq_step(old_acc as int, old_base as int, old_e as int);
                    if self != 0 {
                        assert old_acc != 0 && old_base != 0 by {};
                        mul_nz(old_base as int, old_base as int);
                        mul_nz(old_acc as int, old_base as int);
                    }
                }
            }
        }
        let (r, ro) = acc.overflowing_mul(base);
        assert pow_int(base as int, 0) == 1 && pow_int(base as int, 1) == base as int by {};
        assert acc as int * pow_int(base as int, 1) == acc as int * base as int by {};
        return (r, o || ro);
    }
    /// Returns `Some(|self|)`, or `None` when `self == MIN`.
    pub const fn checked_abs(self: i32) Option<i32>
        ensures |r| switch r {
            None => self == i32::MIN,
            Some(v) => self != i32::MIN && v >= 0 && v as int == if self < 0 {
                -(self as int)
            } else {
                self as int
            },
        }
    {
        if self == i32::MIN {
            return None;
        }
        return Some(self.wrapping_abs());
    }
    /// Returns `Some(self^exp)`, or `None` on overflow.
    pub const fn checked_pow(self: i32, exp: u32) Option<i32>
        ensures |r| switch r {
            None => pow_int(self as int, exp as int) < i32::MIN as int || pow_int(self as int, exp as int) > i32::MAX as int,
            Some(v) => v as int == pow_int(self as int, exp as int),
        }
    {
        let (r, o) = self.overflowing_pow(exp);
        if o {
            return None;
        }
        return Some(r);
    }
    /// Returns the floor integer square root, or `None` if `self < 0`.
    pub const fn checked_isqrt(self: i32) Option<i32>
        panics if false
        ensures |r| switch r {
            None => self < 0,
            Some(v) => self >= 0 && v >= 0 && v as int * v as int <= self as int && (v as int + 1) * (v as int + 1) > self as int,
        }
    {
        if self < 0 {
            return None;
        }
        let r = (self as u32).isqrt();
        isqrt_lt_bound(r as int, self as int, 65536);
        return Some(r as i32);
    }
    /// Returns `floor(log2(self))`, or `None` if `self <= 0`.
    pub const fn checked_ilog2(self: i32) Option<u32>
        panics if false
        ensures |r| switch r {
            None => self <= 0,
            Some(v) => self > 0 && v < 32 - 1 && pow_int(2, v as int) <= self as int && self as int < pow_int(
                2,
                v as int + 1,
            ),
        }
    {
        if self <= 0 {
            return None;
        }
        return Some(self.ilog2());
    }
    /// Returns `floor(log10(self))`, or `None` if `self <= 0`.
    pub const fn checked_ilog10(self: i32) Option<u32>
        panics if false
        ensures |r| switch r {
            None => self <= 0,
            Some(v) => self > 0 && pow_int(10, v as int) <= self as int && self as int < pow_int(10, v as int + 1),
        }
    {
        if self <= 0 {
            return None;
        }
        return Some(ilog10_u64(self as u64));
    }
    /// Returns `floor(log_base(self))`, or `None` if `base < 2` or `self <= 0`.
    pub const fn checked_ilog(self: i32, base: i32) Option<u32>
        panics if false
        ensures |r| switch r {
            None => base < 2 || self <= 0,
            Some(v) => base >= 2 && self > 0 && pow_int(base as int, v as int) <= self as int && self as int < pow_int(
                base as int,
                v as int + 1,
            ),
        }
    {
        if base < 2 || self <= 0 {
            return None;
        }
        return Some(ilog_u64(self as u64, base as u64));
    }
    /// Returns Euclidean quotient, or `None` for zero divisor or `MIN / -1`.
    pub const fn checked_div_euclid(self: i32, rhs: i32) Option<i32>
        panics if false
        ensures |r| switch r {
            None => rhs == 0 || self == i32::MIN && rhs == -1,
            Some(q) => rhs != 0 && !(self == i32::MIN && rhs == -1) && self as int - q as int * rhs as int >= 0,
        }
    {
        if rhs == 0 || self == i32::MIN && rhs == -1 {
            return None;
        }
        return Some(self.div_euclid(rhs));
    }
    /// Returns non-negative Euclidean remainder, or `None` for zero divisor or `MIN % -1`.
    pub const fn checked_rem_euclid(self: i32, rhs: i32) Option<i32>
        panics if false
        ensures |r| switch r {
            None => rhs == 0 || self == i32::MIN && rhs == -1,
            Some(v) => rhs != 0 && !(self == i32::MIN && rhs == -1) && v >= 0 && v as int < if rhs > 0 {
                rhs as int
            } else {
                -(rhs as int)
            },
        }
    {
        if rhs == 0 || self == i32::MIN && rhs == -1 {
            return None;
        }
        return Some(self.rem_euclid(rhs));
    }
    /// Negation clamped to `MAX` for `MIN`.
    pub const fn saturating_neg(self: i32) i32
        ensures |r| self == i32::MIN ==> r == i32::MAX
        ensures |r| self != i32::MIN ==> r as int == -(self as int)
    {
        if self == i32::MIN {
            return i32::MAX;
        }
        return -self;
    }
    /// Absolute value clamped to `MAX` for `MIN`.
    pub const fn saturating_abs(self: i32) i32
        ensures |r| self == i32::MIN ==> r == i32::MAX
        ensures |r| self != i32::MIN ==> r >= 0 && r as int == if self < 0 {
            -(self as int)
        } else {
            self as int
        }
    {
        if self == i32::MIN {
            return i32::MAX;
        }
        return self.wrapping_abs();
    }
    /// Truncating division with `MIN / -1` clamped to `MAX`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn saturating_div(self: i32, rhs: i32) i32
        panics if rhs == 0
        ensures |r| self == i32::MIN && rhs == -1 ==> r == i32::MAX
        ensures |r| !(self == i32::MIN && rhs == -1) ==> r == self / rhs
    {
        if self == i32::MIN && rhs == -1 {
            return i32::MAX;
        }
        return self / rhs;
    }
    /// Raises `self` to `exp`, clamped to `[MIN, MAX]`.
    pub const fn saturating_pow(self: i32, exp: u32) i32
        ensures |r| pow_int(self as int, exp as int) < i32::MIN as int ==> r == i32::MIN
        ensures |r| pow_int(self as int, exp as int) > i32::MAX as int ==> r == i32::MAX
        ensures |r| i32::MIN as int <= pow_int(self as int, exp as int) && pow_int(self as int, exp as int) <= i32::MAX as int ==> r as int == pow_int(
            self as int,
            exp as int,
        )
    {
        let (r, o) = self.overflowing_pow(exp);
        if !o {
            return r;
        }
        pow_int_sign(self as int, exp as int);
        assert (exp & 1) as int == exp as int % 2 by {};
        if self < 0 && (exp & 1) == 1 {
            return i32::MIN;
        }
        return i32::MAX;
    }
}

extend i64 {
    /// Returns `|self|`; traps or wraps on `MIN` per build profile.
    pub const fn abs(self: i64) i64 {
        if self < 0 {
            return -self;
        }
        return self;
    }
    /// Returns `-1`, `0`, or `1` according to the sign of `self`.
    pub const fn signum(self: i64) i64 {
        if self < 0 {
            return -1;
        }
        if self > 0 {
            return 1;
        }
        return 0;
    }
    /// Returns `true` if `self > 0`.
    pub const fn is_positive(self: i64) bool {
        return self > 0;
    }
    /// Returns `true` if `self < 0`.
    pub const fn is_negative(self: i64) bool {
        return self < 0;
    }
    /// Returns the larger of `self` and `other`.
    pub const fn max(self: i64, other: i64) i64 {
        if self > other {
            return self;
        }
        return other;
    }
    /// Clamps `self` into `[min, max]`.
    ///
    /// Panics: if `min > max`.
    pub const fn clamp(self: i64, min: i64, max: i64) i64 {
        if self < min {
            return min;
        }
        if self > max {
            return max;
        }
        return self;
    }
    /// Returns `(wrapping_add(rhs), overflowed)`.
    pub const fn overflowing_add(self: i64, rhs: i64) (i64, bool)
        ensures |r| r.0 == self.wrapping_add(rhs)
        ensures |r| r.1 == (self as int + rhs as int < i64::MIN as int || self as int + rhs as int > i64::MAX as int)
        ensures |r| !r.1 ==> r.0 as int == self as int + rhs as int
    {
        let r = self.wrapping_add(rhs);
        return (r, ((self ^ r) & (rhs ^ r)) < 0);
    }
    /// Returns `(wrapping_sub(rhs), overflowed)`.
    pub const fn overflowing_sub(self: i64, rhs: i64) (i64, bool)
        ensures |r| r.0 == self.wrapping_sub(rhs)
        ensures |r| r.1 == (self as int - rhs as int < i64::MIN as int || self as int - rhs as int > i64::MAX as int)
        ensures |r| !r.1 ==> r.0 as int == self as int - rhs as int
    {
        let r = self.wrapping_sub(rhs);
        return (r, ((self ^ rhs) & (self ^ r)) < 0);
    }
    /// Returns `(wrapping_mul(rhs), overflowed)`.
    pub const fn overflowing_mul(self: i64, rhs: i64) (i64, bool)
        ensures |r| r.0 == self.wrapping_mul(rhs)
        ensures |r| r.1 == (self as int * rhs as int < i64::MIN as int || self as int * rhs as int > i64::MAX as int)
        ensures |r| !r.1 ==> r.0 as int == self as int * rhs as int
    {
        return (self.wrapping_mul(rhs), unsafe sc_mulo_i64(self, rhs));
    }
    /// Returns `Some(self + rhs)`, or `None` on overflow.
    pub const fn checked_add(self: i64, rhs: i64) Option<i64>
        ensures |r| switch r {
            None => self as int + rhs as int < i64::MIN as int || self as int + rhs as int > i64::MAX as int,
            Some(v) => v as int == self as int + rhs as int,
        }
    {
        let (r, o) = self.overflowing_add(rhs);
        if o {
            return None;
        }
        return Some(r);
    }
    /// Returns `Some(self - rhs)`, or `None` on overflow.
    pub const fn checked_sub(self: i64, rhs: i64) Option<i64>
        ensures |r| switch r {
            None => self as int - rhs as int < i64::MIN as int || self as int - rhs as int > i64::MAX as int,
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
    pub const fn checked_mul(self: i64, rhs: i64) Option<i64>
        ensures |r| switch r {
            None => self as int * rhs as int < i64::MIN as int || self as int * rhs as int > i64::MAX as int,
            Some(v) => v as int == self as int * rhs as int,
        }
    {
        let (r, o) = self.overflowing_mul(rhs);
        if o {
            return None;
        }
        return Some(r);
    }
    /// Returns `Some(self / rhs)`, or `None` for zero divisor or `MIN / -1`.
    pub const fn checked_div(self: i64, rhs: i64) Option<i64>
        ensures |r| switch r {
            None => rhs == 0 || self == i64::MIN && rhs == -1,
            Some(v) => rhs != 0 && !(self == i64::MIN && rhs == -1) && v == self / rhs,
        }
    {
        if rhs == 0 || self == i64::MIN && rhs == -1 {
            return None;
        }
        return Some(self / rhs);
    }
    /// Returns `Some(self % rhs)`, or `None` for zero divisor or `MIN % -1`.
    pub const fn checked_rem(self: i64, rhs: i64) Option<i64>
        ensures |r| switch r {
            None => rhs == 0 || self == i64::MIN && rhs == -1,
            Some(v) => rhs != 0 && !(self == i64::MIN && rhs == -1) && v == self % rhs,
        }
    {
        if rhs == 0 || self == i64::MIN && rhs == -1 {
            return None;
        }
        return Some(self % rhs);
    }
    /// Returns `Some(-self)`, or `None` when `self == MIN`.
    pub const fn checked_neg(self: i64) Option<i64>
        ensures |r| switch r {
            None => self == i64::MIN,
            Some(v) => self != i64::MIN && v as int == -(self as int),
        }
    {
        if self == i64::MIN {
            return None;
        }
        return Some(self.wrapping_neg());
    }
    /// Returns `Some(self << n)`, or `None` if `n >= BITS`.
    pub const fn checked_shl(self: i64, n: u32) Option<i64>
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
    pub const fn checked_shr(self: i64, n: u32) Option<i64>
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
    /// Counts clear (`0`) bits in the two's-complement representation.
    pub const fn count_zeros(self: i64) usize {
        return (self as u64).count_zeros();
    }
    /// Counts leading one bits (`i64::BITS` for `-1`).
    pub const fn leading_ones(self: i64) usize {
        return (self as u64).leading_ones();
    }
    /// Counts trailing one bits (`i64::BITS` for `-1`).
    pub const fn trailing_ones(self: i64) usize {
        return (self as u64).trailing_ones();
    }
    /// Reverses the byte order of `self`.
    pub const fn swap_bytes(self: i64) i64 {
        return (self as u64).swap_bytes() as i64;
    }
    /// Reverses the bit order of `self`.
    pub const fn reverse_bits(self: i64) i64 {
        return (self as u64).reverse_bits() as i64;
    }
    /// Converts `self` from native endianness to big-endian byte order.
    pub const fn to_be(self: i64) i64 {
        return (self as u64).to_be() as i64;
    }
    /// Converts `self` from native endianness to little-endian byte order.
    pub const fn to_le(self: i64) i64 {
        return (self as u64).to_le() as i64;
    }
    /// Converts big-endian value `x` to native endianness.
    pub const fn from_be(x: i64) i64 {
        return (x as u64).to_be() as i64;
    }
    /// Converts little-endian value `x` to native endianness.
    pub const fn from_le(x: i64) i64 {
        return (x as u64).to_le() as i64;
    }
    /// Returns the two's-complement bytes of `self` in big-endian order.
    pub const fn to_be_bytes(self: i64) [u8; 8] {
        return (self as u64).to_be_bytes();
    }
    /// Returns the two's-complement bytes of `self` in little-endian order.
    pub const fn to_le_bytes(self: i64) [u8; 8] {
        return (self as u64).to_le_bytes();
    }
    /// Returns the two's-complement bytes of `self` in target native byte order.
    pub const fn to_ne_bytes(self: i64) [u8; 8] {
        return (self as u64).to_ne_bytes();
    }
    /// Constructs a value from big-endian two's-complement bytes `b`.
    pub const fn from_be_bytes(b: [u8; 8]) i64 {
        return u64::from_be_bytes(b) as i64;
    }
    /// Constructs a value from little-endian two's-complement bytes `b`.
    pub const fn from_le_bytes(b: [u8; 8]) i64 {
        return u64::from_le_bytes(b) as i64;
    }
    /// Constructs a value from native-endian two's-complement bytes `b`.
    pub const fn from_ne_bytes(b: [u8; 8]) i64 {
        return u64::from_ne_bytes(b) as i64;
    }
    /// Raises `self` to `exp` (`0^0 == 1`); traps or wraps on overflow per build profile.
    pub const fn pow(self: i64, exp: u32) i64 {
        if exp == 0 {
            return 1;
        }
        let mut base = self;
        let mut acc: i64 = 1;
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
    ///
    /// Panics: if `self < 0`.
    pub const fn isqrt(self: i64) i64
        panics if self < 0
        ensures |r| r >= 0 && r as int * r as int <= self as int && (r as int + 1) * (r as int + 1) > self as int
    {
        if self < 0 {
            panic("argument of integer square root cannot be negative");
        }
        let r = (self as u64).isqrt();
        isqrt_lt_bound(r as int, self as int, 4294967296);
        return r as i64;
    }
    /// Returns `floor(log2(self))`.
    ///
    /// Panics: if `self <= 0`.
    pub const fn ilog2(self: i64) u32
        panics if self <= 0
        ensures |r| r < 64 - 1 && pow_int(2, r as int) <= self as int && self as int < pow_int(2, r as int + 1)
    {
        if self <= 0 {
            panic("argument of integer logarithm must be positive");
        }
        let r = (self as u64).ilog2();
        pow_int_2_widths();
        pow_int_2_gt(r as int, 64 - 1);
        return r;
    }
    /// Returns `floor(log10(self))`.
    ///
    /// Panics: if `self <= 0`.
    pub const fn ilog10(self: i64) u32
        panics if self <= 0
        ensures |r| pow_int(10, r as int) <= self as int && self as int < pow_int(10, r as int + 1)
    {
        if self <= 0 {
            panic("argument of integer logarithm must be positive");
        }
        return ilog10_u64(self as u64);
    }
    /// Returns `floor(log_base(self))`.
    ///
    /// Panics: if `base < 2` or `self <= 0`.
    pub const fn ilog(self: i64, base: i64) u32
        panics if base < 2 || self <= 0
        ensures |r| pow_int(base as int, r as int) <= self as int && self as int < pow_int(base as int, r as int + 1)
    {
        if base < 2 {
            panic("base of integer logarithm must be at least 2");
        }
        if self <= 0 {
            panic("argument of integer logarithm must be positive");
        }
        return ilog_u64(self as u64, base as u64);
    }
    /// Returns exact `|self - other|` as `u64` without overflow.
    pub const fn abs_diff(self: i64, other: i64) u64 {
        if self < other {
            return (other as u64).wrapping_sub(self as u64);
        }
        return (self as u64).wrapping_sub(other as u64);
    }
    /// Returns exact `|self|` as `u64`, including for `MIN`.
    pub const fn unsigned_abs(self: i64) u64 {
        return self.wrapping_abs() as u64;
    }
    /// Computes `(self + rhs) / 2` rounded toward zero without overflow.
    pub const fn midpoint(self: i64, rhs: i64) i64 {
        let floor = (self & rhs) + ((self ^ rhs) >> 1);
        if floor < 0 && ((self ^ rhs) & 1) == 1 {
            return floor + 1;
        }
        return floor;
    }
    /// Euclidean quotient with remainder in `[0, |rhs|)`.
    ///
    /// Panics: if `rhs == 0` or on `MIN / -1`.
    pub const fn div_euclid(self: i64, rhs: i64) i64
        panics if rhs == 0 || self == i64::MIN && rhs == -1
        ensures |q| q as int == (self / rhs) as int + if self % rhs < 0 {
            if rhs > 0 {
                -1
            } else {
                1
            }
        } else {
            0
        }
        ensures |q| self as int - q as int * rhs as int >= 0
        ensures |q| self as int - q as int * rhs as int < if rhs > 0 {
            rhs as int
        } else {
            -(rhs as int)
        }
    {
        let q = self / rhs;
        if self % rhs < 0 {
            if rhs > 0 {
                return q - 1;
            }
            return q + 1;
        }
        return q;
    }
    /// Non-negative Euclidean remainder in `[0, |rhs|)`.
    ///
    /// Panics: if `rhs == 0` or on `MIN % -1`.
    pub const fn rem_euclid(self: i64, rhs: i64) i64
        panics if rhs == 0 || self == i64::MIN && rhs == -1
        ensures |r| r as int == (self % rhs) as int + if self % rhs < 0 {
            if rhs > 0 {
                rhs as int
            } else {
                -(rhs as int)
            }
        } else {
            0
        }
        ensures |r| r >= 0 && r as int < if rhs > 0 {
            rhs as int
        } else {
            -(rhs as int)
        }
    {
        let r = self % rhs;
        if r < 0 {
            return r.wrapping_add(rhs.wrapping_abs());
        }
        return r;
    }
    /// Reinterprets the two's-complement bit pattern as `u64`.
    pub const fn cast_unsigned(self: i64) u64 {
        return self as u64;
    }
    /// Truncating division with `MIN / -1` wrapping to `MIN`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn wrapping_div(self: i64, rhs: i64) i64 {
        if self == -9223372036854775807 - 1 && rhs == -1 {
            return -9223372036854775807 - 1;
        }
        return self / rhs;
    }
    /// Truncating remainder with `MIN % -1` wrapping to `0`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn wrapping_rem(self: i64, rhs: i64) i64 {
        if rhs == -1 {
            return 0;
        }
        return self % rhs;
    }
    /// Euclidean division with `MIN / -1` wrapping to `MIN`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn wrapping_div_euclid(self: i64, rhs: i64) i64 {
        if self == -9223372036854775807 - 1 && rhs == -1 {
            return -9223372036854775807 - 1;
        }
        return self.div_euclid(rhs);
    }
    /// Euclidean remainder with `MIN % -1` wrapping to `0`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn wrapping_rem_euclid(self: i64, rhs: i64) i64 {
        if rhs == -1 {
            return 0;
        }
        return self.rem_euclid(rhs);
    }
    /// Absolute value modulo `2^BITS` (`MIN` wraps to `MIN`).
    pub const fn wrapping_abs(self: i64) i64
        ensures |r| self == i64::MIN ==> r == i64::MIN
        ensures |r| self != i64::MIN ==> r >= 0 && r as int == if self < 0 {
            -(self as int)
        } else {
            self as int
        }
    {
        if self < 0 {
            return self.wrapping_neg();
        }
        return self;
    }
    /// Raises `self` to `exp` modulo `2^BITS`.
    pub const fn wrapping_pow(self: i64, exp: u32) i64 {
        return (self as u64).wrapping_pow(exp) as i64;
    }
    /// Returns `(wrapping_neg(), self == MIN)`.
    pub const fn overflowing_neg(self: i64) (i64, bool)
        ensures |r| r.0 == self.wrapping_neg() && r.1 == (self == i64::MIN)
        ensures |r| !r.1 ==> r.0 as int == -(self as int)
    {
        return (self.wrapping_neg(), self == i64::MIN);
    }
    /// Returns `(wrapping_shl(n), n >= BITS)`.
    pub const fn overflowing_shl(self: i64, n: u32) (i64, bool)
        ensures |r| r.0 == self.wrapping_shl(n) && r.1 == n >= 64
    {
        return (self.wrapping_shl(n), n >= 64);
    }
    /// Returns `(wrapping_shr(n), n >= BITS)`.
    pub const fn overflowing_shr(self: i64, n: u32) (i64, bool)
        ensures |r| r.0 == self.wrapping_shr(n) && r.1 == n >= 64
    {
        return (self.wrapping_shr(n), n >= 64);
    }
    /// Returns `(wrapping_div(rhs), self == MIN && rhs == -1)`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn overflowing_div(self: i64, rhs: i64) (i64, bool)
        panics if rhs == 0
        ensures |r| r.1 == (self == i64::MIN && rhs == -1)
        ensures |r| r.1 ==> r.0 == i64::MIN
        ensures |r| !r.1 ==> r.0 == self / rhs
    {
        if self == i64::MIN && rhs == -1 {
            return (self, true);
        }
        return (self / rhs, false);
    }
    /// Returns `(wrapping_rem(rhs), self == MIN && rhs == -1)`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn overflowing_rem(self: i64, rhs: i64) (i64, bool)
        panics if rhs == 0
        ensures |r| r.1 == (self == i64::MIN && rhs == -1)
        ensures |r| r.1 ==> r.0 == 0
        ensures |r| !r.1 ==> r.0 == self % rhs
    {
        if rhs == -1 {
            return (0, self == i64::MIN);
        }
        return (self % rhs, false);
    }
    /// Returns `(wrapping_div_euclid(rhs), self == MIN && rhs == -1)`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn overflowing_div_euclid(self: i64, rhs: i64) (i64, bool)
        panics if rhs == 0
        ensures |r| r.1 == (self == i64::MIN && rhs == -1)
        ensures |r| r.1 ==> r.0 == i64::MIN
        ensures |r| !r.1 ==> self as int - r.0 as int * rhs as int >= 0
    {
        if self == i64::MIN && rhs == -1 {
            return (self, true);
        }
        return (self.div_euclid(rhs), false);
    }
    /// Returns `(wrapping_rem_euclid(rhs), self == MIN && rhs == -1)`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn overflowing_rem_euclid(self: i64, rhs: i64) (i64, bool)
        panics if rhs == 0
        ensures |r| r.1 == (self == i64::MIN && rhs == -1)
        ensures |r| r.1 ==> r.0 == 0
        ensures |r| !r.1 ==> r.0 >= 0
    {
        if rhs == -1 {
            return (0, self == i64::MIN);
        }
        return (self.rem_euclid(rhs), false);
    }
    /// Returns `(wrapping_abs(), self == MIN)`.
    pub const fn overflowing_abs(self: i64) (i64, bool)
        ensures |r| r.1 == (self == i64::MIN)
        ensures |r| r.1 ==> r.0 == i64::MIN
        ensures |r| !r.1 ==> r.0 >= 0 && r.0 as int == if self < 0 {
            -(self as int)
        } else {
            self as int
        }
    {
        return (self.wrapping_abs(), self == i64::MIN);
    }
    /// Returns `(wrapping_pow(exp), overflowed)`.
    pub const fn overflowing_pow(self: i64, exp: u32) (i64, bool)
        ensures |r| r.1 == (pow_int(self as int, exp as int) < i64::MIN as int || pow_int(self as int, exp as int) > i64::MAX as int)
        ensures |r| !r.1 ==> r.0 as int == pow_int(self as int, exp as int)
    {
        if exp == 0 {
            assert pow_int(self as int, 0) == 1 by {};
            return (1, false);
        }
        let mut base = self;
        let mut acc: i64 = 1;
        let mut e = exp;
        let mut o = false;
        while e > 1
            invariant e >= 1
            invariant !o ==> self != 0 ==> acc != 0 && base != 0
            invariant !o ==> self == 0 ==> base == 0
            invariant !o ==> acc as int * pow_int(base as int, e as int) == pow_int(self as int, exp as int)
            invariant o ==> pow_int(self as int, exp as int) < i64::MIN as int || pow_int(self as int, exp as int) > i64::MAX as int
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
                    not_square_min(old_base as int, 3037000499, i64::MAX as int + 1);
                    pow_int_spow_ovf(old_acc as int, old_base as int, old_e as int, i64::MIN as int, i64::MAX as int);
                } else {
                    pow_int_sq_step(old_acc as int, old_base as int, old_e as int);
                    if self != 0 {
                        assert old_acc != 0 && old_base != 0 by {};
                        mul_nz(old_base as int, old_base as int);
                        mul_nz(old_acc as int, old_base as int);
                    }
                }
            }
        }
        let (r, ro) = acc.overflowing_mul(base);
        assert pow_int(base as int, 0) == 1 && pow_int(base as int, 1) == base as int by {};
        assert acc as int * pow_int(base as int, 1) == acc as int * base as int by {};
        return (r, o || ro);
    }
    /// Returns `Some(|self|)`, or `None` when `self == MIN`.
    pub const fn checked_abs(self: i64) Option<i64>
        ensures |r| switch r {
            None => self == i64::MIN,
            Some(v) => self != i64::MIN && v >= 0 && v as int == if self < 0 {
                -(self as int)
            } else {
                self as int
            },
        }
    {
        if self == i64::MIN {
            return None;
        }
        return Some(self.wrapping_abs());
    }
    /// Returns `Some(self^exp)`, or `None` on overflow.
    pub const fn checked_pow(self: i64, exp: u32) Option<i64>
        ensures |r| switch r {
            None => pow_int(self as int, exp as int) < i64::MIN as int || pow_int(self as int, exp as int) > i64::MAX as int,
            Some(v) => v as int == pow_int(self as int, exp as int),
        }
    {
        let (r, o) = self.overflowing_pow(exp);
        if o {
            return None;
        }
        return Some(r);
    }
    /// Returns the floor integer square root, or `None` if `self < 0`.
    pub const fn checked_isqrt(self: i64) Option<i64>
        panics if false
        ensures |r| switch r {
            None => self < 0,
            Some(v) => self >= 0 && v >= 0 && v as int * v as int <= self as int && (v as int + 1) * (v as int + 1) > self as int,
        }
    {
        if self < 0 {
            return None;
        }
        let r = (self as u64).isqrt();
        isqrt_lt_bound(r as int, self as int, 4294967296);
        return Some(r as i64);
    }
    /// Returns `floor(log2(self))`, or `None` if `self <= 0`.
    pub const fn checked_ilog2(self: i64) Option<u32>
        panics if false
        ensures |r| switch r {
            None => self <= 0,
            Some(v) => self > 0 && v < 64 - 1 && pow_int(2, v as int) <= self as int && self as int < pow_int(
                2,
                v as int + 1,
            ),
        }
    {
        if self <= 0 {
            return None;
        }
        return Some(self.ilog2());
    }
    /// Returns `floor(log10(self))`, or `None` if `self <= 0`.
    pub const fn checked_ilog10(self: i64) Option<u32>
        panics if false
        ensures |r| switch r {
            None => self <= 0,
            Some(v) => self > 0 && pow_int(10, v as int) <= self as int && self as int < pow_int(10, v as int + 1),
        }
    {
        if self <= 0 {
            return None;
        }
        return Some(ilog10_u64(self as u64));
    }
    /// Returns `floor(log_base(self))`, or `None` if `base < 2` or `self <= 0`.
    pub const fn checked_ilog(self: i64, base: i64) Option<u32>
        panics if false
        ensures |r| switch r {
            None => base < 2 || self <= 0,
            Some(v) => base >= 2 && self > 0 && pow_int(base as int, v as int) <= self as int && self as int < pow_int(
                base as int,
                v as int + 1,
            ),
        }
    {
        if base < 2 || self <= 0 {
            return None;
        }
        return Some(ilog_u64(self as u64, base as u64));
    }
    /// Returns Euclidean quotient, or `None` for zero divisor or `MIN / -1`.
    pub const fn checked_div_euclid(self: i64, rhs: i64) Option<i64>
        panics if false
        ensures |r| switch r {
            None => rhs == 0 || self == i64::MIN && rhs == -1,
            Some(q) => rhs != 0 && !(self == i64::MIN && rhs == -1) && self as int - q as int * rhs as int >= 0,
        }
    {
        if rhs == 0 || self == i64::MIN && rhs == -1 {
            return None;
        }
        return Some(self.div_euclid(rhs));
    }
    /// Returns non-negative Euclidean remainder, or `None` for zero divisor or `MIN % -1`.
    pub const fn checked_rem_euclid(self: i64, rhs: i64) Option<i64>
        panics if false
        ensures |r| switch r {
            None => rhs == 0 || self == i64::MIN && rhs == -1,
            Some(v) => rhs != 0 && !(self == i64::MIN && rhs == -1) && v >= 0 && v as int < if rhs > 0 {
                rhs as int
            } else {
                -(rhs as int)
            },
        }
    {
        if rhs == 0 || self == i64::MIN && rhs == -1 {
            return None;
        }
        return Some(self.rem_euclid(rhs));
    }
    /// Negation clamped to `MAX` for `MIN`.
    pub const fn saturating_neg(self: i64) i64
        ensures |r| self == i64::MIN ==> r == i64::MAX
        ensures |r| self != i64::MIN ==> r as int == -(self as int)
    {
        if self == i64::MIN {
            return i64::MAX;
        }
        return -self;
    }
    /// Absolute value clamped to `MAX` for `MIN`.
    pub const fn saturating_abs(self: i64) i64
        ensures |r| self == i64::MIN ==> r == i64::MAX
        ensures |r| self != i64::MIN ==> r >= 0 && r as int == if self < 0 {
            -(self as int)
        } else {
            self as int
        }
    {
        if self == i64::MIN {
            return i64::MAX;
        }
        return self.wrapping_abs();
    }
    /// Truncating division with `MIN / -1` clamped to `MAX`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn saturating_div(self: i64, rhs: i64) i64
        panics if rhs == 0
        ensures |r| self == i64::MIN && rhs == -1 ==> r == i64::MAX
        ensures |r| !(self == i64::MIN && rhs == -1) ==> r == self / rhs
    {
        if self == i64::MIN && rhs == -1 {
            return i64::MAX;
        }
        return self / rhs;
    }
    /// Raises `self` to `exp`, clamped to `[MIN, MAX]`.
    pub const fn saturating_pow(self: i64, exp: u32) i64
        ensures |r| pow_int(self as int, exp as int) < i64::MIN as int ==> r == i64::MIN
        ensures |r| pow_int(self as int, exp as int) > i64::MAX as int ==> r == i64::MAX
        ensures |r| i64::MIN as int <= pow_int(self as int, exp as int) && pow_int(self as int, exp as int) <= i64::MAX as int ==> r as int == pow_int(
            self as int,
            exp as int,
        )
    {
        let (r, o) = self.overflowing_pow(exp);
        if !o {
            return r;
        }
        pow_int_sign(self as int, exp as int);
        assert (exp & 1) as int == exp as int % 2 by {};
        if self < 0 && (exp & 1) == 1 {
            return i64::MIN;
        }
        return i64::MAX;
    }
}

extend isize {
    /// Returns `|self|`; traps or wraps on `MIN` per build profile.
    pub const fn abs(self: isize) isize {
        if self < 0 {
            return -self;
        }
        return self;
    }
    /// Returns `-1`, `0`, or `1` according to the sign of `self`.
    pub const fn signum(self: isize) isize {
        if self < 0 {
            return -1;
        }
        if self > 0 {
            return 1;
        }
        return 0;
    }
    /// Returns `true` if `self > 0`.
    pub const fn is_positive(self: isize) bool {
        return self > 0;
    }
    /// Returns `true` if `self < 0`.
    pub const fn is_negative(self: isize) bool {
        return self < 0;
    }
    /// Returns the larger of `self` and `other`.
    pub const fn max(self: isize, other: isize) isize {
        if self > other {
            return self;
        }
        return other;
    }
    /// Clamps `self` into `[min, max]`.
    ///
    /// Panics: if `min > max`.
    pub const fn clamp(self: isize, min: isize, max: isize) isize {
        if self < min {
            return min;
        }
        if self > max {
            return max;
        }
        return self;
    }
    /// Returns `(wrapping_add(rhs), overflowed)`.
    pub const fn overflowing_add(self: isize, rhs: isize) (isize, bool)
        ensures |r| r.0 == self.wrapping_add(rhs)
        ensures |r| r.1 == (self as int + rhs as int < isize::MIN as int || self as int + rhs as int > isize::MAX as int)
        ensures |r| !r.1 ==> r.0 as int == self as int + rhs as int
    {
        let r = self.wrapping_add(rhs);
        return (r, ((self ^ r) & (rhs ^ r)) < 0);
    }
    /// Returns `(wrapping_sub(rhs), overflowed)`.
    pub const fn overflowing_sub(self: isize, rhs: isize) (isize, bool)
        ensures |r| r.0 == self.wrapping_sub(rhs)
        ensures |r| r.1 == (self as int - rhs as int < isize::MIN as int || self as int - rhs as int > isize::MAX as int)
        ensures |r| !r.1 ==> r.0 as int == self as int - rhs as int
    {
        let r = self.wrapping_sub(rhs);
        return (r, ((self ^ rhs) & (self ^ r)) < 0);
    }
    /// Returns `(wrapping_mul(rhs), overflowed)`.
    pub const fn overflowing_mul(self: isize, rhs: isize) (isize, bool)
        ensures |r| r.0 == self.wrapping_mul(rhs)
        ensures |r| r.1 == (self as int * rhs as int < isize::MIN as int || self as int * rhs as int > isize::MAX as int)
        ensures |r| !r.1 ==> r.0 as int == self as int * rhs as int
    {
        let (p, o64) = (self as i64).overflowing_mul(rhs as i64);
        let r = p as isize;
        return (r, o64 || r as i64 != p);
    }
    /// Returns `Some(self + rhs)`, or `None` on overflow.
    pub const fn checked_add(self: isize, rhs: isize) Option<isize>
        ensures |r| switch r {
            None => self as int + rhs as int < isize::MIN as int || self as int + rhs as int > isize::MAX as int,
            Some(v) => v as int == self as int + rhs as int,
        }
    {
        let (r, o) = self.overflowing_add(rhs);
        if o {
            return None;
        }
        return Some(r);
    }
    /// Returns `Some(self - rhs)`, or `None` on overflow.
    pub const fn checked_sub(self: isize, rhs: isize) Option<isize>
        ensures |r| switch r {
            None => self as int - rhs as int < isize::MIN as int || self as int - rhs as int > isize::MAX as int,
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
    pub const fn checked_mul(self: isize, rhs: isize) Option<isize>
        ensures |r| switch r {
            None => self as int * rhs as int < isize::MIN as int || self as int * rhs as int > isize::MAX as int,
            Some(v) => v as int == self as int * rhs as int,
        }
    {
        let (r, o) = self.overflowing_mul(rhs);
        if o {
            return None;
        }
        return Some(r);
    }
    /// Returns `Some(self / rhs)`, or `None` for zero divisor or `MIN / -1`.
    pub const fn checked_div(self: isize, rhs: isize) Option<isize>
        ensures |r| switch r {
            None => rhs == 0 || self == isize::MIN && rhs == -1,
            Some(v) => rhs != 0 && !(self == isize::MIN && rhs == -1) && v == self / rhs,
        }
    {
        if rhs == 0 || self == isize::MIN && rhs == -1 {
            return None;
        }
        return Some(self / rhs);
    }
    /// Returns `Some(self % rhs)`, or `None` for zero divisor or `MIN % -1`.
    pub const fn checked_rem(self: isize, rhs: isize) Option<isize>
        ensures |r| switch r {
            None => rhs == 0 || self == isize::MIN && rhs == -1,
            Some(v) => rhs != 0 && !(self == isize::MIN && rhs == -1) && v == self % rhs,
        }
    {
        if rhs == 0 || self == isize::MIN && rhs == -1 {
            return None;
        }
        return Some(self % rhs);
    }
    /// Returns `Some(-self)`, or `None` when `self == MIN`.
    pub const fn checked_neg(self: isize) Option<isize>
        ensures |r| switch r {
            None => self == isize::MIN,
            Some(v) => self != isize::MIN && v as int == -(self as int),
        }
    {
        if self == isize::MIN {
            return None;
        }
        return Some(self.wrapping_neg());
    }
    /// Returns `Some(self << n)`, or `None` if `n >= BITS`.
    pub const fn checked_shl(self: isize, n: u32) Option<isize>
        ensures |r| switch r {
            None => n >= isize::BITS,
            Some(v) => n < isize::BITS && v == self.wrapping_shl(n),
        }
    {
        if n >= isize::BITS {
            return None;
        }
        return Some(self.wrapping_shl(n));
    }
    /// Returns `Some(self >> n)`, or `None` if `n >= BITS`.
    pub const fn checked_shr(self: isize, n: u32) Option<isize>
        ensures |r| switch r {
            None => n >= isize::BITS,
            Some(v) => n < isize::BITS && v == self.wrapping_shr(n),
        }
    {
        if n >= isize::BITS {
            return None;
        }
        return Some(self.wrapping_shr(n));
    }
    /// Counts clear (`0`) bits in the two's-complement representation.
    pub const fn count_zeros(self: isize) usize {
        return (self as usize).count_zeros();
    }
    /// Counts leading one bits (`isize::BITS` for `-1`).
    pub const fn leading_ones(self: isize) usize {
        return (self as usize).leading_ones();
    }
    /// Counts trailing one bits (`isize::BITS` for `-1`).
    pub const fn trailing_ones(self: isize) usize {
        return (self as usize).trailing_ones();
    }
    /// Reverses the byte order of `self`.
    pub const fn swap_bytes(self: isize) isize {
        return (self as usize).swap_bytes() as isize;
    }
    /// Reverses the bit order of `self`.
    pub const fn reverse_bits(self: isize) isize {
        return (self as usize).reverse_bits() as isize;
    }
    /// Converts `self` from native endianness to big-endian byte order.
    pub const fn to_be(self: isize) isize {
        return (self as usize).to_be() as isize;
    }
    /// Converts `self` from native endianness to little-endian byte order.
    pub const fn to_le(self: isize) isize {
        return (self as usize).to_le() as isize;
    }
    /// Converts big-endian value `x` to native endianness.
    pub const fn from_be(x: isize) isize {
        return (x as usize).to_be() as isize;
    }
    /// Converts little-endian value `x` to native endianness.
    pub const fn from_le(x: isize) isize {
        return (x as usize).to_le() as isize;
    }
    /// Returns the two's-complement bytes of `self` in big-endian order.
    pub const fn to_be_bytes(self: isize) [u8; sizeof(usize)] {
        if POINTER_WIDTH == 32 {
            return (self as u32).to_be_bytes();
        } else {
            return (self as u64).to_be_bytes();
        }
    }
    /// Returns the two's-complement bytes of `self` in little-endian order.
    pub const fn to_le_bytes(self: isize) [u8; sizeof(usize)] {
        if POINTER_WIDTH == 32 {
            return (self as u32).to_le_bytes();
        } else {
            return (self as u64).to_le_bytes();
        }
    }
    /// Returns the two's-complement bytes of `self` in target native byte order.
    pub const fn to_ne_bytes(self: isize) [u8; sizeof(usize)] {
        if POINTER_WIDTH == 32 {
            return (self as u32).to_ne_bytes();
        } else {
            return (self as u64).to_ne_bytes();
        }
    }
    /// Constructs a value from big-endian two's-complement bytes `b`.
    pub const fn from_be_bytes(b: [u8; sizeof(usize)]) isize {
        if POINTER_WIDTH == 32 {
            return u32::from_be_bytes(b) as isize;
        } else {
            return u64::from_be_bytes(b) as isize;
        }
    }
    /// Constructs a value from little-endian two's-complement bytes `b`.
    pub const fn from_le_bytes(b: [u8; sizeof(usize)]) isize {
        if POINTER_WIDTH == 32 {
            return u32::from_le_bytes(b) as isize;
        } else {
            return u64::from_le_bytes(b) as isize;
        }
    }
    /// Constructs a value from native-endian two's-complement bytes `b`.
    pub const fn from_ne_bytes(b: [u8; sizeof(usize)]) isize {
        if POINTER_WIDTH == 32 {
            return u32::from_ne_bytes(b) as isize;
        } else {
            return u64::from_ne_bytes(b) as isize;
        }
    }
    /// Raises `self` to `exp` (`0^0 == 1`); traps or wraps on overflow per build profile.
    pub const fn pow(self: isize, exp: u32) isize {
        if exp == 0 {
            return 1;
        }
        let mut base = self;
        let mut acc: isize = 1;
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
    ///
    /// Panics: if `self < 0`.
    pub const fn isqrt(self: isize) isize
        panics if self < 0
        ensures |r| r >= 0 && r as int * r as int <= self as int && (r as int + 1) * (r as int + 1) > self as int
    {
        if self < 0 {
            panic("argument of integer square root cannot be negative");
        }
        let r = (self as usize).isqrt();
        isqrt_lt_bound(
            r as int,
            self as int,
            if POINTER_WIDTH == 64 {
                4294967296 as int
            } else {
                65536 as int
            },
        );
        return r as isize;
    }
    /// Returns `floor(log2(self))`.
    ///
    /// Panics: if `self <= 0`.
    pub const fn ilog2(self: isize) u32
        panics if self <= 0
        ensures |r| r < isize::BITS - 1 && pow_int(2, r as int) <= self as int && self as int < pow_int(2, r as int + 1)
    {
        if self <= 0 {
            panic("argument of integer logarithm must be positive");
        }
        let r = (self as usize).ilog2();
        pow_int_2_widths();
        pow_int_2_gt(r as int, (isize::BITS - 1) as int);
        return r;
    }
    /// Returns `floor(log10(self))`.
    ///
    /// Panics: if `self <= 0`.
    pub const fn ilog10(self: isize) u32
        panics if self <= 0
        ensures |r| pow_int(10, r as int) <= self as int && self as int < pow_int(10, r as int + 1)
    {
        if self <= 0 {
            panic("argument of integer logarithm must be positive");
        }
        return ilog10_u64(self as u64);
    }
    /// Returns `floor(log_base(self))`.
    ///
    /// Panics: if `base < 2` or `self <= 0`.
    pub const fn ilog(self: isize, base: isize) u32
        panics if base < 2 || self <= 0
        ensures |r| pow_int(base as int, r as int) <= self as int && self as int < pow_int(base as int, r as int + 1)
    {
        if base < 2 {
            panic("base of integer logarithm must be at least 2");
        }
        if self <= 0 {
            panic("argument of integer logarithm must be positive");
        }
        return ilog_u64(self as u64, base as u64);
    }
    /// Returns exact `|self - other|` as `usize` without overflow.
    pub const fn abs_diff(self: isize, other: isize) usize {
        if self < other {
            return (other as usize).wrapping_sub(self as usize);
        }
        return (self as usize).wrapping_sub(other as usize);
    }
    /// Returns exact `|self|` as `usize`, including for `MIN`.
    pub const fn unsigned_abs(self: isize) usize {
        return self.wrapping_abs() as usize;
    }
    /// Computes `(self + rhs) / 2` rounded toward zero without overflow.
    pub const fn midpoint(self: isize, rhs: isize) isize {
        let floor = (self & rhs) + ((self ^ rhs) >> 1);
        if floor < 0 && ((self ^ rhs) & 1) == 1 {
            return floor + 1;
        }
        return floor;
    }
    /// Euclidean quotient with remainder in `[0, |rhs|)`.
    ///
    /// Panics: if `rhs == 0` or on `MIN / -1`.
    pub const fn div_euclid(self: isize, rhs: isize) isize
        panics if rhs == 0 || self == isize::MIN && rhs == -1
        ensures |q| q as int == (self / rhs) as int + if self % rhs < 0 {
            if rhs > 0 {
                -1
            } else {
                1
            }
        } else {
            0
        }
        ensures |q| self as int - q as int * rhs as int >= 0
        ensures |q| self as int - q as int * rhs as int < if rhs > 0 {
            rhs as int
        } else {
            -(rhs as int)
        }
    {
        let q = self / rhs;
        if self % rhs < 0 {
            if rhs > 0 {
                return q - 1;
            }
            return q + 1;
        }
        return q;
    }
    /// Non-negative Euclidean remainder in `[0, |rhs|)`.
    ///
    /// Panics: if `rhs == 0` or on `MIN % -1`.
    pub const fn rem_euclid(self: isize, rhs: isize) isize
        panics if rhs == 0 || self == isize::MIN && rhs == -1
        ensures |r| r as int == (self % rhs) as int + if self % rhs < 0 {
            if rhs > 0 {
                rhs as int
            } else {
                -(rhs as int)
            }
        } else {
            0
        }
        ensures |r| r >= 0 && r as int < if rhs > 0 {
            rhs as int
        } else {
            -(rhs as int)
        }
    {
        let r = self % rhs;
        if r < 0 {
            return r.wrapping_add(rhs.wrapping_abs());
        }
        return r;
    }
    /// Reinterprets the two's-complement bit pattern as `usize`.
    pub const fn cast_unsigned(self: isize) usize {
        return self as usize;
    }
    /// Truncating division with `MIN / -1` wrapping to `MIN`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn wrapping_div(self: isize, rhs: isize) isize {
        if self == -((~0usize >> 1) as isize) - 1 && rhs == -1 {
            return -((~0usize >> 1) as isize) - 1;
        }
        return self / rhs;
    }
    /// Truncating remainder with `MIN % -1` wrapping to `0`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn wrapping_rem(self: isize, rhs: isize) isize {
        if rhs == -1 {
            return 0;
        }
        return self % rhs;
    }
    /// Euclidean division with `MIN / -1` wrapping to `MIN`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn wrapping_div_euclid(self: isize, rhs: isize) isize {
        if self == -((~0usize >> 1) as isize) - 1 && rhs == -1 {
            return -((~0usize >> 1) as isize) - 1;
        }
        return self.div_euclid(rhs);
    }
    /// Euclidean remainder with `MIN % -1` wrapping to `0`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn wrapping_rem_euclid(self: isize, rhs: isize) isize {
        if rhs == -1 {
            return 0;
        }
        return self.rem_euclid(rhs);
    }
    /// Absolute value modulo `2^BITS` (`MIN` wraps to `MIN`).
    pub const fn wrapping_abs(self: isize) isize
        ensures |r| self == isize::MIN ==> r == isize::MIN
        ensures |r| self != isize::MIN ==> r >= 0 && r as int == if self < 0 {
            -(self as int)
        } else {
            self as int
        }
    {
        if self < 0 {
            return self.wrapping_neg();
        }
        return self;
    }
    /// Raises `self` to `exp` modulo `2^BITS`.
    pub const fn wrapping_pow(self: isize, exp: u32) isize {
        return (self as usize).wrapping_pow(exp) as isize;
    }
    /// Returns `(wrapping_neg(), self == MIN)`.
    pub const fn overflowing_neg(self: isize) (isize, bool)
        ensures |r| r.0 == self.wrapping_neg() && r.1 == (self == isize::MIN)
        ensures |r| !r.1 ==> r.0 as int == -(self as int)
    {
        return (self.wrapping_neg(), self == isize::MIN);
    }
    /// Returns `(wrapping_shl(n), n >= BITS)`.
    pub const fn overflowing_shl(self: isize, n: u32) (isize, bool)
        ensures |r| r.0 == self.wrapping_shl(n) && r.1 == n >= isize::BITS
    {
        return (self.wrapping_shl(n), n >= isize::BITS);
    }
    /// Returns `(wrapping_shr(n), n >= BITS)`.
    pub const fn overflowing_shr(self: isize, n: u32) (isize, bool)
        ensures |r| r.0 == self.wrapping_shr(n) && r.1 == n >= isize::BITS
    {
        return (self.wrapping_shr(n), n >= isize::BITS);
    }
    /// Returns `(wrapping_div(rhs), self == MIN && rhs == -1)`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn overflowing_div(self: isize, rhs: isize) (isize, bool)
        panics if rhs == 0
        ensures |r| r.1 == (self == isize::MIN && rhs == -1)
        ensures |r| r.1 ==> r.0 == isize::MIN
        ensures |r| !r.1 ==> r.0 == self / rhs
    {
        if self == isize::MIN && rhs == -1 {
            return (self, true);
        }
        return (self / rhs, false);
    }
    /// Returns `(wrapping_rem(rhs), self == MIN && rhs == -1)`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn overflowing_rem(self: isize, rhs: isize) (isize, bool)
        panics if rhs == 0
        ensures |r| r.1 == (self == isize::MIN && rhs == -1)
        ensures |r| r.1 ==> r.0 == 0
        ensures |r| !r.1 ==> r.0 == self % rhs
    {
        if rhs == -1 {
            return (0, self == isize::MIN);
        }
        return (self % rhs, false);
    }
    /// Returns `(wrapping_div_euclid(rhs), self == MIN && rhs == -1)`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn overflowing_div_euclid(self: isize, rhs: isize) (isize, bool)
        panics if rhs == 0
        ensures |r| r.1 == (self == isize::MIN && rhs == -1)
        ensures |r| r.1 ==> r.0 == isize::MIN
        ensures |r| !r.1 ==> self as int - r.0 as int * rhs as int >= 0
    {
        if self == isize::MIN && rhs == -1 {
            return (self, true);
        }
        return (self.div_euclid(rhs), false);
    }
    /// Returns `(wrapping_rem_euclid(rhs), self == MIN && rhs == -1)`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn overflowing_rem_euclid(self: isize, rhs: isize) (isize, bool)
        panics if rhs == 0
        ensures |r| r.1 == (self == isize::MIN && rhs == -1)
        ensures |r| r.1 ==> r.0 == 0
        ensures |r| !r.1 ==> r.0 >= 0
    {
        if rhs == -1 {
            return (0, self == isize::MIN);
        }
        return (self.rem_euclid(rhs), false);
    }
    /// Returns `(wrapping_abs(), self == MIN)`.
    pub const fn overflowing_abs(self: isize) (isize, bool)
        ensures |r| r.1 == (self == isize::MIN)
        ensures |r| r.1 ==> r.0 == isize::MIN
        ensures |r| !r.1 ==> r.0 >= 0 && r.0 as int == if self < 0 {
            -(self as int)
        } else {
            self as int
        }
    {
        return (self.wrapping_abs(), self == isize::MIN);
    }
    /// Returns `(wrapping_pow(exp), overflowed)`.
    pub const fn overflowing_pow(self: isize, exp: u32) (isize, bool)
        ensures |r| r.1 == (pow_int(self as int, exp as int) < isize::MIN as int || pow_int(self as int, exp as int) > isize::MAX as int)
        ensures |r| !r.1 ==> r.0 as int == pow_int(self as int, exp as int)
    {
        if exp == 0 {
            assert pow_int(self as int, 0) == 1 by {};
            return (1, false);
        }
        let mut base = self;
        let mut acc: isize = 1;
        let mut e = exp;
        let mut o = false;
        while e > 1
            invariant e >= 1
            invariant !o ==> self != 0 ==> acc != 0 && base != 0
            invariant !o ==> self == 0 ==> base == 0
            invariant !o ==> acc as int * pow_int(base as int, e as int) == pow_int(self as int, exp as int)
            invariant o ==> pow_int(self as int, exp as int) < isize::MIN as int || pow_int(self as int, exp as int) > isize::MAX as int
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
                    not_square_min(
                        old_base as int,
                        if POINTER_WIDTH == 64 {
                            3037000499 as int
                        } else {
                            46340 as int
                        },
                        isize::MAX as int + 1,
                    );
                    pow_int_spow_ovf(
                        old_acc as int,
                        old_base as int,
                        old_e as int,
                        isize::MIN as int,
                        isize::MAX as int,
                    );
                } else {
                    pow_int_sq_step(old_acc as int, old_base as int, old_e as int);
                    if self != 0 {
                        assert old_acc != 0 && old_base != 0 by {};
                        mul_nz(old_base as int, old_base as int);
                        mul_nz(old_acc as int, old_base as int);
                    }
                }
            }
        }
        let (r, ro) = acc.overflowing_mul(base);
        assert pow_int(base as int, 0) == 1 && pow_int(base as int, 1) == base as int by {};
        assert acc as int * pow_int(base as int, 1) == acc as int * base as int by {};
        return (r, o || ro);
    }
    /// Returns `Some(|self|)`, or `None` when `self == MIN`.
    pub const fn checked_abs(self: isize) Option<isize>
        ensures |r| switch r {
            None => self == isize::MIN,
            Some(v) => self != isize::MIN && v >= 0 && v as int == if self < 0 {
                -(self as int)
            } else {
                self as int
            },
        }
    {
        if self == isize::MIN {
            return None;
        }
        return Some(self.wrapping_abs());
    }
    /// Returns `Some(self^exp)`, or `None` on overflow.
    pub const fn checked_pow(self: isize, exp: u32) Option<isize>
        ensures |r| switch r {
            None => pow_int(self as int, exp as int) < isize::MIN as int || pow_int(self as int, exp as int) > isize::MAX as int,
            Some(v) => v as int == pow_int(self as int, exp as int),
        }
    {
        let (r, o) = self.overflowing_pow(exp);
        if o {
            return None;
        }
        return Some(r);
    }
    /// Returns the floor integer square root, or `None` if `self < 0`.
    pub const fn checked_isqrt(self: isize) Option<isize>
        panics if false
        ensures |r| switch r {
            None => self < 0,
            Some(v) => self >= 0 && v >= 0 && v as int * v as int <= self as int && (v as int + 1) * (v as int + 1) > self as int,
        }
    {
        if self < 0 {
            return None;
        }
        let r = (self as usize).isqrt();
        isqrt_lt_bound(
            r as int,
            self as int,
            if POINTER_WIDTH == 64 {
                4294967296 as int
            } else {
                65536 as int
            },
        );
        return Some(r as isize);
    }
    /// Returns `floor(log2(self))`, or `None` if `self <= 0`.
    pub const fn checked_ilog2(self: isize) Option<u32>
        panics if false
        ensures |r| switch r {
            None => self <= 0,
            Some(v) => self > 0 && v < isize::BITS - 1 && pow_int(2, v as int) <= self as int && self as int < pow_int(
                2,
                v as int + 1,
            ),
        }
    {
        if self <= 0 {
            return None;
        }
        return Some(self.ilog2());
    }
    /// Returns `floor(log10(self))`, or `None` if `self <= 0`.
    pub const fn checked_ilog10(self: isize) Option<u32>
        panics if false
        ensures |r| switch r {
            None => self <= 0,
            Some(v) => self > 0 && pow_int(10, v as int) <= self as int && self as int < pow_int(10, v as int + 1),
        }
    {
        if self <= 0 {
            return None;
        }
        return Some(ilog10_u64(self as u64));
    }
    /// Returns `floor(log_base(self))`, or `None` if `base < 2` or `self <= 0`.
    pub const fn checked_ilog(self: isize, base: isize) Option<u32>
        panics if false
        ensures |r| switch r {
            None => base < 2 || self <= 0,
            Some(v) => base >= 2 && self > 0 && pow_int(base as int, v as int) <= self as int && self as int < pow_int(
                base as int,
                v as int + 1,
            ),
        }
    {
        if base < 2 || self <= 0 {
            return None;
        }
        return Some(ilog_u64(self as u64, base as u64));
    }
    /// Returns Euclidean quotient, or `None` for zero divisor or `MIN / -1`.
    pub const fn checked_div_euclid(self: isize, rhs: isize) Option<isize>
        panics if false
        ensures |r| switch r {
            None => rhs == 0 || self == isize::MIN && rhs == -1,
            Some(q) => rhs != 0 && !(self == isize::MIN && rhs == -1) && self as int - q as int * rhs as int >= 0,
        }
    {
        if rhs == 0 || self == isize::MIN && rhs == -1 {
            return None;
        }
        return Some(self.div_euclid(rhs));
    }
    /// Returns non-negative Euclidean remainder, or `None` for zero divisor or `MIN % -1`.
    pub const fn checked_rem_euclid(self: isize, rhs: isize) Option<isize>
        panics if false
        ensures |r| switch r {
            None => rhs == 0 || self == isize::MIN && rhs == -1,
            Some(v) => rhs != 0 && !(self == isize::MIN && rhs == -1) && v >= 0 && v as int < if rhs > 0 {
                rhs as int
            } else {
                -(rhs as int)
            },
        }
    {
        if rhs == 0 || self == isize::MIN && rhs == -1 {
            return None;
        }
        return Some(self.rem_euclid(rhs));
    }
    /// Negation clamped to `MAX` for `MIN`.
    pub const fn saturating_neg(self: isize) isize
        ensures |r| self == isize::MIN ==> r == isize::MAX
        ensures |r| self != isize::MIN ==> r as int == -(self as int)
    {
        if self == isize::MIN {
            return isize::MAX;
        }
        return -self;
    }
    /// Absolute value clamped to `MAX` for `MIN`.
    pub const fn saturating_abs(self: isize) isize
        ensures |r| self == isize::MIN ==> r == isize::MAX
        ensures |r| self != isize::MIN ==> r >= 0 && r as int == if self < 0 {
            -(self as int)
        } else {
            self as int
        }
    {
        if self == isize::MIN {
            return isize::MAX;
        }
        return self.wrapping_abs();
    }
    /// Truncating division with `MIN / -1` clamped to `MAX`.
    ///
    /// Panics: if `rhs == 0`.
    pub const fn saturating_div(self: isize, rhs: isize) isize
        panics if rhs == 0
        ensures |r| self == isize::MIN && rhs == -1 ==> r == isize::MAX
        ensures |r| !(self == isize::MIN && rhs == -1) ==> r == self / rhs
    {
        if self == isize::MIN && rhs == -1 {
            return isize::MAX;
        }
        return self / rhs;
    }
    /// Raises `self` to `exp`, clamped to `[MIN, MAX]`.
    pub const fn saturating_pow(self: isize, exp: u32) isize
        ensures |r| pow_int(self as int, exp as int) < isize::MIN as int ==> r == isize::MIN
        ensures |r| pow_int(self as int, exp as int) > isize::MAX as int ==> r == isize::MAX
        ensures |r| isize::MIN as int <= pow_int(self as int, exp as int) && pow_int(self as int, exp as int) <= isize::MAX as int ==> r as int == pow_int(
            self as int,
            exp as int,
        )
    {
        let (r, o) = self.overflowing_pow(exp);
        if !o {
            return r;
        }
        pow_int_sign(self as int, exp as int);
        assert (exp & 1) as int == exp as int % 2 by {};
        if self < 0 && (exp & 1) == 1 {
            return isize::MIN;
        }
        return isize::MAX;
    }
}
