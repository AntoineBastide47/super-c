// Deterministic random number generation and geometric sampling distributions over an explicit `Rng`.
// Every sampler accepts `rng: &mut R` for cross-platform reproducibility; `Pcg32` is a built-in deterministic `Rng`.
// Rejection samplers (`gauss_rand`, `disk_rand`, `ball_rand`) bound loops at `MAX_TRIES` iterations and panic on exhaustion.

import std::float as sf;
import std::int as si;
import std::math::scalar as *;
import std::math::vec as *;
import std::math::geometric as *;

/// Source of uniform random `u32` words.
pub interface Rng {
    /// Returns the next uniform `u32` output word.
    fn next_u32(self: &mut Self) u32;
}

/// Deterministic PCG32 (XSH-RR) generator with 64-bit state, period `2^64`, and `2^63` streams.
pub struct Pcg32 {
    state: u64,
    inc: u64,
}

extend Pcg32 {
    /// Seeds a `Pcg32` generator with `seed` on stream `stream` (`pcg32_srandom_r`).
    pub const fn new(seed: u64, stream: u64) Pcg32 {
        let mut r = Pcg32 { state: 0, inc: stream << 1 | 1 };
        r.next_u32();
        r.state = r.state.wrapping_add(seed);
        r.next_u32();
        return r;
    }
}

extend Pcg32 as Rng {
    pub fn next_u32(self: &mut Pcg32) u32
        panics if false
    {
        let old = self.state;
        self.state = old.wrapping_mul(6364136223846793005).wrapping_add(self.inc);
        let xorshifted = ((old >> 18 ^ old) >> 27) as u32;
        let rot = (old >> 59) as u32;
        return xorshifted >> rot | xorshifted << (rot.wrapping_neg() & 31);
    }
}

/// Maximum consecutive rejections allowed in [`gauss_rand`], [`disk_rand`], and [`ball_rand`] before panicking.
pub const MAX_TRIES: i32 = 128;

/// Scalar types supported by [`linear_rand`] (all `Int` and `Float` types in `std::math`).
pub interface LinearRand: Scalar {
    /// Draws a single uniform value in `[lo, hi]` from `rng`.
    fn linear_rand_of<R: Rng>(rng: &mut R, lo: Self, hi: Self) Self;
}

fn builtin_int_rand<T: Int, R: Rng>(rng: &mut R, lo: T, hi: T) T {
    let first = rng.next_u32() as u64;
    let word = if T::bits() == 64 {
        first << 32 | rng.next_u32() as u64
    } else {
        first
    };
    return int_in_range(word, lo, hi);
}

/// Maps random bits `word` into `[lo, hi]` via `word % (hi + 1 - lo) + lo` modulo `2^bits(T)`.
///
/// Panics: if `[lo, hi]` spans the entire type `T` (wrapping range to `0`).
pub const fn int_in_range<T: Int>(word: u64, lo: T, hi: T) T {
    let bits = T::bits();
    let mask = if bits == 64 {
        u64::MAX
    } else {
        (1u64 << bits as u64) - 1
    };
    let range = hi.to_u64().wrapping_sub(lo.to_u64()).wrapping_add(1) & mask;
    return T::from_u64(((word & mask) % range).wrapping_add(lo.to_u64()));
}

extend i8 as LinearRand {
    pub fn linear_rand_of<R: Rng>(rng: &mut R, lo: i8, hi: i8) i8 {
        return builtin_int_rand(rng, lo, hi);
    }
}

extend i16 as LinearRand {
    pub fn linear_rand_of<R: Rng>(rng: &mut R, lo: i16, hi: i16) i16 {
        return builtin_int_rand(rng, lo, hi);
    }
}

extend i32 as LinearRand {
    pub fn linear_rand_of<R: Rng>(rng: &mut R, lo: i32, hi: i32) i32 {
        return builtin_int_rand(rng, lo, hi);
    }
}

extend i64 as LinearRand {
    pub fn linear_rand_of<R: Rng>(rng: &mut R, lo: i64, hi: i64) i64 {
        return builtin_int_rand(rng, lo, hi);
    }
}

extend u8 as LinearRand {
    pub fn linear_rand_of<R: Rng>(rng: &mut R, lo: u8, hi: u8) u8 {
        return builtin_int_rand(rng, lo, hi);
    }
}

extend u16 as LinearRand {
    pub fn linear_rand_of<R: Rng>(rng: &mut R, lo: u16, hi: u16) u16 {
        return builtin_int_rand(rng, lo, hi);
    }
}

extend u32 as LinearRand {
    pub fn linear_rand_of<R: Rng>(rng: &mut R, lo: u32, hi: u32) u32 {
        return builtin_int_rand(rng, lo, hi);
    }
}

extend u64 as LinearRand {
    pub fn linear_rand_of<R: Rng>(rng: &mut R, lo: u64, hi: u64) u64 {
        return builtin_int_rand(rng, lo, hi);
    }
}

fn wide_word<const B: usize, R: Rng>(rng: &mut R) si::UInt<B> {
    let mut w = si::UInt::<B>::zero();
    for i in 0..si::UInt::<B>::limbs() {
        let first = rng.next_u32() as u64;
        w.set_limb(i, first << 32 | rng.next_u32() as u64);
    }
    return w;
}

extend<const B: usize> si::UInt<B> as LinearRand {
    pub fn linear_rand_of<R: Rng>(rng: &mut R, lo: si::UInt<B>, hi: si::UInt<B>) si::UInt<B> {
        let range = hi + si::UInt::<B>::one() - lo;
        return wide_word::<B, R>(rng) % range + lo;
    }
}

extend<const B: usize> si::Int<B> as LinearRand {
    pub fn linear_rand_of<R: Rng>(rng: &mut R, lo: si::Int<B>, hi: si::Int<B>) si::Int<B> {
        let range = (hi + si::Int::<B>::one() - lo).to_unsigned();
        let off = wide_word::<B, R>(rng) % range;
        return lo + si::Int::<B>::cast_unsigned(&off);
    }
}

extend<const E: usize, const F: usize, const FAM: sf::FloatFamily> sf::Float<E, F, FAM> as LinearRand {
    pub fn linear_rand_of<R: Rng>(rng: &mut R, lo: sf::Float<E, F, FAM>, hi: sf::Float<E, F, FAM>) sf::Float<E, F, FAM> {
        let w = wide_word::<{F + 1}, R>(rng);
        let top = si::UInt::<{F + 1}>::max();
        let u = sf::Float::<E, F, FAM>::from_uint(&w) / sf::Float::<E, F, FAM>::from_uint(&top);
        return u * (hi - lo) + lo;
    }
}

extend f32 as LinearRand {
    pub fn linear_rand_of<R: Rng>(rng: &mut R, lo: f32, hi: f32) f32 {
        return rng.next_u32() as f32 / u32::MAX as f32 * (hi - lo) + lo;
    }
}

extend f64 as LinearRand {
    pub fn linear_rand_of<R: Rng>(rng: &mut R, lo: f64, hi: f64) f64 {
        let first = rng.next_u32() as u64;
        let word = first << 32 | rng.next_u32() as u64;
        return word as f64 / u64::MAX as f64 * (hi - lo) + lo;
    }
}

/// Draws each component uniformly in `[min, max]` in component order.
///
/// Panics: if an integer range covers its entire type, or if `i32`/`i64` `max + 1 - min` overflows in checked profiles.
pub fn linear_rand<T: LinearRand, G: Gen<T>, R: Rng>(rng: &mut R, min: G, max: G) G {
    let mut r = min;
    for i in 0..G::len() {
        r.put(i, T::linear_rand_of(rng, min.at(i), max.at(i)));
    }
    return r;
}

/// Draws each component from a polar Box-Muller distribution with mean `mean` and standard deviation `deviation * deviation`.
///
/// Panics: if [`MAX_TRIES`] consecutive sample pairs are rejected.
pub fn gauss_rand<T: Float + LinearRand, G: Gen<T>, R: Rng>(rng: &mut R, mean: G, deviation: G) G {
    let mut r = mean;
    for i in 0..G::len() {
        r.put(i, gauss_of(rng, mean.at(i), deviation.at(i)));
    }
    return r;
}

fn gauss_of<T: Float + LinearRand, R: Rng>(rng: &mut R, mean: T, deviation: T) T {
    for _ in 0..MAX_TRIES {
        let x1 = T::linear_rand_of(rng, -T::one(), T::one());
        let x2 = T::linear_rand_of(rng, -T::one(), T::one());
        let w = x1 * x1 + x2 * x2;
        if !w.greater(T::one()) {
            return x2 * deviation * deviation * (T::from_i64(-2) * w.ln() / w).sqrt() + mean;
        }
    }
    panic("gauss_rand: the generator gave MAX_TRIES rejected samples in a row");
}

/// Draws a uniform point on the circle of radius `radius`.
///
/// Panics: if `radius <= 0` or NaN.
pub fn circular_rand<T: Float + LinearRand, R: Rng>(rng: &mut R, radius: T) Vec<T, 2> {
    check_radius(radius);
    let a = T::linear_rand_of(
        rng,
        T::zero(),
        T::from_decimal(
            6.283185307179586476925286766559,
            "6.2831853071795864769252867665590057683943387987502116419498891846156328125724180",
        ),
    );
    return Vec::<T, 2>::new(a.cos(), a.sin()) * radius;
}

/// Draws a uniform point on the sphere of radius `radius`.
///
/// Panics: if `radius <= 0` or NaN.
pub fn spherical_rand<T: Float + LinearRand, R: Rng>(rng: &mut R, radius: T) Vec<T, 3> {
    check_radius(radius);
    let theta = T::linear_rand_of(rng, T::zero(), T::from_f32(6.283185307179586476925286766559));
    let phi = T::linear_rand_of(rng, T::from_f32(-1.0), T::from_f32(1.0)).acos();
    let x = phi.sin() * theta.cos();
    let y = phi.sin() * theta.sin();
    let z = phi.cos();
    return Vec::<T, 3>::new(x, y, z) * radius;
}

/// Draws a uniform point inside the 2D disk of radius `radius` by rejection sampling.
///
/// Panics: if `radius <= 0`, `radius` is NaN, or [`MAX_TRIES`] consecutive samples are rejected.
pub fn disk_rand<T: Float + LinearRand, R: Rng>(rng: &mut R, radius: T) Vec<T, 2> {
    check_radius(radius);
    for _ in 0..MAX_TRIES {
        let r = linear_rand(rng, Vec::<T, 2>::splat(-radius), Vec::<T, 2>::splat(radius));
        if !length(r).greater(radius) {
            return r;
        }
    }
    panic("disk_rand: the generator gave MAX_TRIES rejected samples in a row");
}

/// Draws a uniform point inside the 3D ball of radius `radius` by rejection sampling.
///
/// Panics: if `radius <= 0`, `radius` is NaN, or [`MAX_TRIES`] consecutive samples are rejected.
pub fn ball_rand<T: Float + LinearRand, R: Rng>(rng: &mut R, radius: T) Vec<T, 3> {
    check_radius(radius);
    for _ in 0..MAX_TRIES {
        let r = linear_rand(rng, Vec::<T, 3>::splat(-radius), Vec::<T, 3>::splat(radius));
        if !length(r).greater(radius) {
            return r;
        }
    }
    panic("ball_rand: the generator gave MAX_TRIES rejected samples in a row");
}

fn check_radius<T: Float>(radius: T) {
    if !radius.greater(T::zero()) {
        panic("std::math::random: the radius must be greater than 0");
    }
}
