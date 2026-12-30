// Shared constants and RNG/checking helpers for `tests::stdlib::scalar_test`.
import std::math::random as random;

// The rounds of each randomized test.
pub(module) const ROUNDS: u32 = 4096;

// The first failing case: `n` once it is set, else `k` when `ok` is false.
pub(module) const fn check(n: u32, k: u32, ok: bool) u32 {
    if n == 0 && !ok {
        return k;
    }
    return n;
}

// True when both arrays hold the same bytes.
pub(module) const fn bytes_are<const N: usize>(a: [u8; N], b: [u8; N]) bool {
    for i in 0..N {
        if unsafe a[i] != unsafe b[i] {
            return false;
        }
    }
    return true;
}

pub(module) const fn next_u64(rng: &mut random::Pcg32) u64 {
    let hi = rng.next_u32() as u64;
    return hi << 32 | rng.next_u32();
}

// A random value with a random number of leading zeros, so every magnitude occurs.
pub(module) const fn spread_u64(rng: &mut random::Pcg32) u64 {
    return next_u64(rng) >> rng.next_u32() % 64;
}
