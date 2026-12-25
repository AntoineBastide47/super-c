// Secret values for constant-time code. A `Secret<T>` holds a value whose bits no branch, memory address
// or variable-time operation may depend on: the build checks the code it generates for each function that
// reads one, which must be `@constant_time` (`lir::ct`). The methods here, and the processor's hash
// instructions over groups of secret words below, are the only operations on the value. Each one is
// branch-free, wraps where an integer operator would trap, and is `@constant_time` when it reads a secret;
// a secret goes from one function to another only inside a `Secret`, never as a bare integer.
// `declassify` gives the value back.
import std::cpu;
import arm_neon;
import immintrin;

/// A value that constant-time code computes on without revealing it through its timing. A buffer of
/// secret bytes is `[]Secret<u8>`: its length is public, its elements secret.
pub struct Secret<T> {
    v: T,
}

/// A type a `Secret` holds: `u8`, `u16`, `u32`, `u64`, `usize` or `bool`. Only this module implements
/// it.
pub interface SecretWord: Copy {
    /// Zero-extended value in 64 bits, for specifications.
    spec fn widen_val(v: Self) u64;
    /// The width in bits (`bool`: 1).
    fn word_bits() u32
        ensures |r| r == 1 || r == 8 || r == 16 || r == 32 || r == 64;
    /// `s` zero-extended to 64 bits.
    fn widen(s: Secret<Self>) Secret<u64>
        ensures |r| r.v == Self::widen_val(s.v);
    /// The low `word_bits()` bits of `w`.
    fn narrow(w: Secret<u64>) Secret<Self>;
}

/// An unsigned integer type a `Secret` holds: `u8`, `u16`, `u32`, `u64` or `usize`. Only this module
/// implements it.
pub interface SecretInt: SecretWord {}

extern "C" {
    @trusted
    fn sc_wadd64(a: u64, b: u64) u64
        ensures |r| r == a.wrapping_add(b);
    @trusted
    fn sc_wsub64(a: u64, b: u64) u64
        ensures |r| r == a.wrapping_sub(b);
    @trusted
    fn sc_wmul64(a: u64, b: u64) u64
        ensures |r| r == a.wrapping_mul(b);
    @trusted
    fn sc_wshl64(a: u64, n: u32) u64
        requires n < 64
        ensures |r| r == a.wrapping_shl(n);
    @trusted
    fn sc_wshr64(a: u64, n: u32) u64
        requires n < 64
        ensures |r| r == a.wrapping_shr(n);
}

@intrinsic("secret.declassify")
const fn reveal<T>(x: T) T;

extend<T: SecretWord> Secret<T> {
    /// `x` as a secret.
    pub const fn new(x: T) Secret<T>
        ensures |r| r.v == x
    {
        return Secret::<T> { v: x };
    }

    /// The value, for proofs: the prover gives each method its meaning on it (`add` wraps, `pick`
    /// selects, ...), so a specification states what a function on secrets computes.
    pub spec fn value(self: Secret<T>) T {
        return self.v;
    }

    /// The value, which no check counts as secret from here on: the one way out of a `Secret`.
    @trusted
    @constant_time
    pub const fn declassify(self: Secret<T>) T
        ensures |r| r == self.v
    {
        return reveal(self.v);
    }

    /// Whether `self` and `other` are equal.
    @constant_time
    pub fn eq(self: Secret<T>, other: Secret<T>) Secret<bool>
        panics if false
    {
        return eq64(T::widen(self), T::widen(other));
    }

    /// Whether `self` and `other` differ.
    @constant_time
    pub fn ne(self: Secret<T>, other: Secret<T>) Secret<bool>
        panics if false
    {
        return ne64(T::widen(self), T::widen(other));
    }

    /// `a` where `c` is true, else `b`.
    @constant_time
    pub fn pick(c: Secret<bool>, a: Secret<T>, b: Secret<T>) Secret<T>
        panics if false
    {
        let x = T::widen(a);
        let y = T::widen(b);
        return T::narrow(pick64(c, x, y));
    }
}

extend<T: SecretInt> Secret<T> {
    /// Whether `self < other`.
    @constant_time
    pub fn lt(self: Secret<T>, other: Secret<T>) Secret<bool>
        panics if false
    {
        return lt64(T::widen(self), T::widen(other));
    }

    /// Whether `self <= other`.
    @constant_time
    pub fn le(self: Secret<T>, other: Secret<T>) Secret<bool>
        panics if false
    {
        return le64(T::widen(self), T::widen(other));
    }

    /// Whether `self > other`.
    @constant_time
    pub fn gt(self: Secret<T>, other: Secret<T>) Secret<bool>
        panics if false
    {
        return gt64(T::widen(self), T::widen(other));
    }

    /// Whether `self >= other`.
    @constant_time
    pub fn ge(self: Secret<T>, other: Secret<T>) Secret<bool>
        panics if false
    {
        return ge64(T::widen(self), T::widen(other));
    }

    /// The bits rotated left by `n` modulo the width.
    @constant_time
    pub fn rotate_left(self: Secret<T>, n: u32) Secret<T>
        panics if false
    {
        let b = T::word_bits();
        let k = n % b;
        let w = T::widen(self).v;
        return T::narrow(Secret::<u64> { v: unsafe sc_wshl64(w, k) | unsafe sc_wshr64(w, (b - k) % b) });
    }

    /// The bits rotated right by `n` modulo the width.
    @constant_time
    pub fn rotate_right(self: Secret<T>, n: u32) Secret<T>
        panics if false
    {
        let b = T::word_bits();
        return self.rotate_left((b - n % b) % b);
    }

    /// The value in `U`: zero-extended, or truncated to `U`'s width.
    @constant_time
    pub fn cast<U: SecretInt>(self: Secret<T>) Secret<U>
        panics if false
    {
        let w = T::widen(self);
        return U::narrow(w);
    }
}

lemma xor_zero_iff_eq(a: u64, b: u64)
    ensures (a ^ b) == 0 == (a == b)
{}

@always_inline
@constant_time
const fn bit_to_bool(w: Secret<u64>) Secret<bool>
    requires w.v == 0 || w.v == 1
    ensures |r| r.v == (w.v == 1)
{
    return bool::narrow(w);
}

@always_inline
@constant_time
const fn eq64(a: Secret<u64>, b: Secret<u64>) Secret<bool>
    ensures |r| r.v == (a.v == b.v)
{
    xor_zero_iff_eq(a.v, b.v);
    let z = is_zero(Secret::<u64> { v: a.v ^ b.v });
    return bit_to_bool(z);
}

@always_inline
@constant_time
const fn ne64(a: Secret<u64>, b: Secret<u64>) Secret<bool>
    ensures |r| r.v == (a.v != b.v)
{
    xor_zero_iff_eq(a.v, b.v);
    let z = is_zero(Secret::<u64> { v: a.v ^ b.v });
    return bit_to_bool(Secret::<u64> { v: z.v ^ 1 });
}

@always_inline
@constant_time
const fn lt64(a: Secret<u64>, b: Secret<u64>) Secret<bool>
    ensures |r| r.v == a.v < b.v
{
    return bit_to_bool(less(a, b));
}

@always_inline
@constant_time
const fn le64(a: Secret<u64>, b: Secret<u64>) Secret<bool>
    ensures |r| r.v == a.v <= b.v
{
    let l = less(b, a);
    return bit_to_bool(Secret::<u64> { v: l.v ^ 1 });
}

@always_inline
@constant_time
const fn gt64(a: Secret<u64>, b: Secret<u64>) Secret<bool>
    ensures |r| r.v == a.v > b.v
{
    return bit_to_bool(less(b, a));
}

@always_inline
@constant_time
const fn ge64(a: Secret<u64>, b: Secret<u64>) Secret<bool>
    ensures |r| r.v == a.v >= b.v
{
    let l = less(a, b);
    return bit_to_bool(Secret::<u64> { v: l.v ^ 1 });
}

// Branchless 64-bit selection: `x` when `c` is true, else `y`.
@always_inline
@constant_time
const fn pick64(c: Secret<bool>, x: Secret<u64>, y: Secret<u64>) Secret<u64>
    ensures |r| r.v == if c.v {
        x.v
    } else {
        y.v
    }
{
    let m = unsafe sc_wsub64(0, bool::widen(c).v);
    return Secret::<u64> { v: x.v & m | y.v & ~m };
}

// Bounds-checked constant-time shift left on a widened secret word.
@always_inline
@constant_time
fn shl64_checked(w: Secret<u64>, amount: usize, bits: u32) Secret<u64>
    requires bits >= 1 && bits <= 64
    panics if amount >= bits as usize
    ensures |r| r.v == w.v.wrapping_shl(amount as u32)
{
    assert(amount < bits as usize, "Secret: shift amount out of range");
    return Secret::<u64> { v: unsafe sc_wshl64(w.v, amount as u32) };
}

// Bounds-checked constant-time logical shift right on a widened secret word.
@always_inline
@constant_time
fn shr64_checked(w: Secret<u64>, amount: usize, bits: u32) Secret<u64>
    requires bits >= 1 && bits <= 64
    panics if amount >= bits as usize
    ensures |r| r.v == w.v.wrapping_shr(amount as u32)
{
    assert(amount < bits as usize, "Secret: shift amount out of range");
    return Secret::<u64> { v: unsafe sc_wshr64(w.v, amount as u32) };
}

// 1 when `w` is 0, else 0: `w | -w` has its top bit set exactly when `w` is not 0.
@constant_time
const fn is_zero(w: Secret<u64>) Secret<u64>
    ensures |r| r.v == if w.v == 0 {
        1u64
    } else {
        0u64
    }
{
    let x = w.v;
    return Secret::<u64> { v: (x | unsafe sc_wsub64(0, x)) >> 63 ^ 1 };
}

// 1 when `x < y` as unsigned 64-bit words, else 0 (Hacker's Delight, 2-12).
@constant_time
const fn less(x: Secret<u64>, y: Secret<u64>) Secret<u64>
    ensures |r| r.v == if x.v < y.v {
        1u64
    } else {
        0u64
    }
{
    let a = x.v;
    let b = y.v;
    return Secret::<u64> { v: (~a & b | ~(a ^ b) & unsafe sc_wsub64(a, b)) >> 63 };
}

extend<T: SecretInt> Secret<T> as Add {
    type Output = Secret<T>;

    /// `self + other` modulo 2^N, N the width.
    @constant_time
    pub fn add(self: &Secret<T>, other: &Secret<T>) Secret<T>
        panics if false
    {
        return T::narrow(Secret::<u64> { v: unsafe sc_wadd64(T::widen(*self).v, T::widen(*other).v) });
    }
}

extend<T: SecretInt> Secret<T> as Sub {
    type Output = Secret<T>;

    /// `self - other` modulo 2^N.
    @constant_time
    pub fn sub(self: &Secret<T>, other: &Secret<T>) Secret<T>
        panics if false
    {
        return T::narrow(Secret::<u64> { v: unsafe sc_wsub64(T::widen(*self).v, T::widen(*other).v) });
    }
}

extend<T: SecretInt> Secret<T> as Mul {
    type Output = Secret<T>;

    /// `self * other` modulo 2^N.
    @constant_time
    pub fn mul(self: &Secret<T>, other: &Secret<T>) Secret<T>
        panics if false
    {
        return T::narrow(Secret::<u64> { v: unsafe sc_wmul64(T::widen(*self).v, T::widen(*other).v) });
    }
}

extend<T: SecretInt> Secret<T> as Neg {
    type Output = Secret<T>;

    /// `-self` modulo 2^N.
    @constant_time
    pub fn neg(self: &Secret<T>) Secret<T>
        panics if false
    {
        return T::narrow(Secret::<u64> { v: unsafe sc_wsub64(0, T::widen(*self).v) });
    }
}

extend<T: SecretWord> Secret<T> as BitAnd {
    type Output = Secret<T>;

    @constant_time
    pub fn bit_and(self: &Secret<T>, other: &Secret<T>) Secret<T>
        panics if false
    {
        return T::narrow(Secret::<u64> { v: T::widen(*self).v & T::widen(*other).v });
    }
}

extend<T: SecretWord> Secret<T> as BitOr {
    type Output = Secret<T>;

    @constant_time
    pub fn bit_or(self: &Secret<T>, other: &Secret<T>) Secret<T>
        panics if false
    {
        return T::narrow(Secret::<u64> { v: T::widen(*self).v | T::widen(*other).v });
    }
}

extend<T: SecretWord> Secret<T> as BitXor {
    type Output = Secret<T>;

    @constant_time
    pub fn bit_xor(self: &Secret<T>, other: &Secret<T>) Secret<T>
        panics if false
    {
        return T::narrow(Secret::<u64> { v: T::widen(*self).v ^ T::widen(*other).v });
    }
}

extend<T: SecretWord> Secret<T> as BitNot {
    type Output = Secret<T>;

    /// Each bit inverted (`bool`: the negation).
    @constant_time
    pub fn bit_not(self: &Secret<T>) Secret<T>
        panics if false
    {
        return T::narrow(Secret::<u64> { v: ~T::widen(*self).v });
    }
}

extend<T: SecretInt> Secret<T> as Shl {
    type Output = Secret<T>;

    /// `self << amount`; `amount`, which is public, must be below the width.
    @constant_time
    pub fn shl(self: &Secret<T>, amount: usize) Secret<T> {
        return T::narrow(shl64_checked(T::widen(*self), amount, T::word_bits()));
    }
}

extend<T: SecretInt> Secret<T> as Shr {
    type Output = Secret<T>;

    /// `self >> amount`, a logical shift; `amount`, which is public, must be below the width.
    @constant_time
    pub fn shr(self: &Secret<T>, amount: usize) Secret<T> {
        return T::narrow(shr64_checked(T::widen(*self), amount, T::word_bits()));
    }
}

extend u8 as SecretWord {
    spec fn widen_val(v: u8) u64 {
        return v;
    }

    pub fn word_bits() u32
        ensures |r| r == 8
    {
        return 8;
    }

    @constant_time
    pub fn widen(s: Secret<u8>) Secret<u64>
        ensures |r| r.v == s.v as u64
    {
        return Secret::<u64> { v: s.v };
    }

    @constant_time
    pub fn narrow(w: Secret<u64>) Secret<u8>
        ensures |r| r.v == w.v as u8
    {
        return Secret::<u8> { v: w.v as u8 };
    }
}

extend u16 as SecretWord {
    spec fn widen_val(v: u16) u64 {
        return v;
    }

    pub fn word_bits() u32
        ensures |r| r == 16
    {
        return 16;
    }

    @constant_time
    pub fn widen(s: Secret<u16>) Secret<u64>
        ensures |r| r.v == s.v as u64
    {
        return Secret::<u64> { v: s.v };
    }

    @constant_time
    pub fn narrow(w: Secret<u64>) Secret<u16>
        ensures |r| r.v == w.v as u16
    {
        return Secret::<u16> { v: w.v as u16 };
    }
}

extend u32 as SecretWord {
    spec fn widen_val(v: u32) u64 {
        return v;
    }

    pub fn word_bits() u32
        ensures |r| r == 32
    {
        return 32;
    }

    @constant_time
    pub fn widen(s: Secret<u32>) Secret<u64>
        ensures |r| r.v == s.v as u64
    {
        return Secret::<u64> { v: s.v };
    }

    @constant_time
    pub fn narrow(w: Secret<u64>) Secret<u32>
        ensures |r| r.v == w.v as u32
    {
        return Secret::<u32> { v: w.v as u32 };
    }
}

extend u64 as SecretWord {
    spec fn widen_val(v: u64) u64 {
        return v;
    }

    pub fn word_bits() u32
        ensures |r| r == 64
    {
        return 64;
    }

    @constant_time
    pub fn widen(s: Secret<u64>) Secret<u64>
        ensures |r| r.v == s.v
    {
        return Secret::<u64> { v: s.v };
    }

    @constant_time
    pub fn narrow(w: Secret<u64>) Secret<u64>
        ensures |r| r.v == w.v
    {
        return Secret::<u64> { v: w.v };
    }
}

extend usize as SecretWord {
    spec fn widen_val(v: usize) u64 {
        return v as u64;
    }

    pub fn word_bits() u32
        ensures |r| r as usize == sizeof(usize) * 8
    {
        return (sizeof(usize) * 8) as u32;
    }

    @constant_time
    pub fn widen(s: Secret<usize>) Secret<u64>
        ensures |r| r.v == s.v as u64
    {
        return Secret::<u64> { v: s.v as u64 };
    }

    @constant_time
    pub fn narrow(w: Secret<u64>) Secret<usize>
        ensures |r| r.v == w.v as usize
    {
        return Secret::<usize> { v: w.v as usize };
    }
}

extend bool as SecretWord {
    spec fn widen_val(v: bool) u64 {
        return v as u64;
    }

    pub fn word_bits() u32
        ensures |r| r == 1
    {
        return 1;
    }

    @constant_time
    pub fn widen(s: Secret<bool>) Secret<u64>
        ensures |r| r.v == s.v as u64
    {
        return Secret::<u64> { v: s.v as u64 };
    }

    @constant_time
    pub fn narrow(w: Secret<u64>) Secret<bool>
        ensures |r| r.v == ((w.v & 1) != 0)
    {
        return Secret::<bool> { v: (w.v & 1) != 0 };
    }
}

extend u8 as SecretInt {}

extend u16 as SecretInt {}

extend u32 as SecretInt {}

extend u64 as SecretInt {}

extend usize as SecretInt {}

// ---- SHA-256 instructions ----
//
// Each instruction takes and gives groups of four secret words, a vector register's lanes from lane 0.
// Its `ensures` is the vendor's pseudocode of the instruction (Arm's shared pseudocode `SHA256hash`,
// `SHA256SU0`, `SHA256SU1`; Intel's SHA256RNDS2, SHA256MSG1, SHA256MSG2), which the processor computes and
// no proof checks (`@trusted`). Both vendors list them as data-independent in time (Arm's DIT, Intel's
// DOIT).

/// The values of four secret words.
pub spec fn words4(x: [Secret<u32>; 4]) [u32; 4] {
    return [x[0].v, x[1].v, x[2].v, x[3].v];
}

// The functions of Arm's pseudocode (`SHAchoose`, `SHAmajority`, `SHAhashSIGMA0`, `SHAhashSIGMA1`) and of
// Intel's (`Ch`, `Maj`, the sigmas).
spec fn sha_choose(x: u32, y: u32, z: u32) u32 {
    return (y ^ z) & x ^ z;
}

spec fn sha_majority(x: u32, y: u32, z: u32) u32 {
    return x & y | (x | y) & z;
}

spec fn sha_ch(e: u32, f: u32, g: u32) u32 {
    return e & f ^ ~e & g;
}

spec fn sha_maj(a: u32, b: u32, c: u32) u32 {
    return a & b ^ a & c ^ b & c;
}

spec fn hash_sigma0(x: u32) u32 {
    return x.rotate_right(2) ^ x.rotate_right(13) ^ x.rotate_right(22);
}

spec fn hash_sigma1(x: u32) u32 {
    return x.rotate_right(6) ^ x.rotate_right(11) ^ x.rotate_right(25);
}

spec fn sched_sigma0(x: u32) u32 {
    return x.rotate_right(7) ^ x.rotate_right(18) ^ x >> 3;
}

spec fn sched_sigma1(x: u32) u32 {
    return x.rotate_right(17) ^ x.rotate_right(19) ^ x >> 10;
}

/// One iteration of Arm's `SHA256hash` on `X:Y`, `X` the first four words of `s` and `Y` the last, with
/// the round's word plus constant `wk`: the new `X<127:96>` and `Y<127:96>`, then `ROL(Y:X, 32)`.
pub spec fn arm_sha256_step(s: [u32; 8], wk: u32) [u32; 8] {
    let chs = sha_choose(s[4], s[5], s[6]);
    let maj = sha_majority(s[0], s[1], s[2]);
    let t = s[7].wrapping_add(hash_sigma1(s[4])).wrapping_add(chs).wrapping_add(wk);
    let x3 = t.wrapping_add(s[3]);
    let y3 = t.wrapping_add(hash_sigma0(s[0])).wrapping_add(maj);
    return [y3, s[0], s[1], s[2], x3, s[4], s[5], s[6]];
}

/// Arm's `SHA256hash(X, Y, W, part1)`: four iterations over `W`'s lanes, then `X` when `part1`, else `Y`.
pub spec fn arm_sha256_hash(x: [u32; 4], y: [u32; 4], w: [u32; 4], part1: bool) [u32; 4] {
    let s0: [u32; 8] = [x[0], x[1], x[2], x[3], y[0], y[1], y[2], y[3]];
    let s4 = arm_sha256_step(arm_sha256_step(arm_sha256_step(arm_sha256_step(s0, w[0]), w[1]), w[2]), w[3]);
    return if part1 {
        [s4[0], s4[1], s4[2], s4[3]]
    } else {
        [s4[4], s4[5], s4[6], s4[7]]
    };
}

/// Arm's `SHA256SU0`: operand 1 `d`, operand 2 `n`.
pub spec fn arm_sha256_su0(d: [u32; 4], n: [u32; 4]) [u32; 4] {
    let t: [u32; 4] = [d[1], d[2], d[3], n[0]];
    return [
        sched_sigma0(t[0]).wrapping_add(d[0]),
        sched_sigma0(t[1]).wrapping_add(d[1]),
        sched_sigma0(t[2]).wrapping_add(d[2]),
        sched_sigma0(t[3]).wrapping_add(d[3]),
    ];
}

/// Arm's `SHA256SU1`: operand 1 `d`, operand 2 `n`, operand 3 `m`; lanes 2 and 3 read the result's lanes 0
/// and 1.
pub spec fn arm_sha256_su1(d: [u32; 4], n: [u32; 4], m: [u32; 4]) [u32; 4] {
    let t0: [u32; 4] = [n[1], n[2], n[3], m[0]];
    let r0 = sched_sigma1(m[2]).wrapping_add(d[0]).wrapping_add(t0[0]);
    let r1 = sched_sigma1(m[3]).wrapping_add(d[1]).wrapping_add(t0[1]);
    let r2 = sched_sigma1(r0).wrapping_add(d[2]).wrapping_add(t0[2]);
    let r3 = sched_sigma1(r1).wrapping_add(d[3]).wrapping_add(t0[3]);
    return [r0, r1, r2, r3];
}

/// One round of Intel's SHA256RNDS2 on `A..H` (`s[0]` to `s[7]`) with word plus constant `wk`.
pub spec fn intel_sha256_round(s: [u32; 8], wk: u32) [u32; 8] {
    let t = sha_ch(s[4], s[5], s[6]).wrapping_add(hash_sigma1(s[4])).wrapping_add(wk).wrapping_add(s[7]);
    let a = t.wrapping_add(sha_maj(s[0], s[1], s[2])).wrapping_add(hash_sigma0(s[0]));
    let e = t.wrapping_add(s[3]);
    return [a, s[0], s[1], s[2], e, s[4], s[5], s[6]];
}

/// Intel's SHA256RNDS2 with `cdgh` (SRC1: C, D, G, H in lanes 3 to 0), `abef` (SRC2: A, B, E, F) and
/// `wk` (XMM0, lanes 0 and 1): A, B, E, F after two rounds, in lanes 3 to 0.
pub spec fn intel_sha256_rnds2(cdgh: [u32; 4], abef: [u32; 4], wk: [u32; 4]) [u32; 4] {
    let s0: [u32; 8] = [abef[3], abef[2], cdgh[3], cdgh[2], abef[1], abef[0], cdgh[1], cdgh[0]];
    let s2 = intel_sha256_round(intel_sha256_round(s0, wk[0]), wk[1]);
    return [s2[5], s2[4], s2[1], s2[0]];
}

/// Intel's SHA256MSG1: lane `i` is `x[i] + sigma0(W[i + 1])`, `W` the words of `x` then `y[0]`.
pub spec fn intel_sha256_msg1(x: [u32; 4], y: [u32; 4]) [u32; 4] {
    return [
        x[0].wrapping_add(sched_sigma0(x[1])),
        x[1].wrapping_add(sched_sigma0(x[2])),
        x[2].wrapping_add(sched_sigma0(x[3])),
        x[3].wrapping_add(sched_sigma0(y[0])),
    ];
}

/// Intel's SHA256MSG2: `W16 = x[0] + sigma1(y[2])`, `W17 = x[1] + sigma1(y[3])`, `W18 = x[2] +
/// sigma1(W16)`, `W19 = x[3] + sigma1(W17)`.
pub spec fn intel_sha256_msg2(x: [u32; 4], y: [u32; 4]) [u32; 4] {
    let w16 = x[0].wrapping_add(sched_sigma1(y[2]));
    let w17 = x[1].wrapping_add(sched_sigma1(y[3]));
    return [w16, w17, x[2].wrapping_add(sched_sigma1(w16)), x[3].wrapping_add(sched_sigma1(w17))];
}

/// Four SHA-256 rounds, the new `a, b, c, d` (`SHA256H`): `abcd`, `efgh` and the rounds' words plus
/// constants `wk`.
@trusted
@constant_time
@arch(aarch64)
@target_feature([cpu::Feature::Sha2])
pub fn sha256h(abcd: [Secret<u32>; 4], efgh: [Secret<u32>; 4], wk: [Secret<u32>; 4]) [Secret<u32>; 4]
    ensures |r| words4(r) == arm_sha256_hash(words4(abcd), words4(efgh), words4(wk), true)
{
    let abcd_w: [u32; 4] = [abcd[0].v, abcd[1].v, abcd[2].v, abcd[3].v];
    let efgh_w: [u32; 4] = [efgh[0].v, efgh[1].v, efgh[2].v, efgh[3].v];
    let wk_w: [u32; 4] = [wk[0].v, wk[1].v, wk[2].v, wk[3].v];
    let mut o: [u32; 4] = [0; 4];
    unsafe arm_neon::vst1q_u32(
        &mut o[0],
        arm_neon::vsha256hq_u32(
            arm_neon::vld1q_u32(&abcd_w[0]),
            arm_neon::vld1q_u32(&efgh_w[0]),
            arm_neon::vld1q_u32(&wk_w[0]),
        ),
    );
    return [Secret::<u32> { v: o[0] }, Secret::<u32> { v: o[1] }, Secret::<u32> { v: o[2] }, Secret::<u32> { v: o[3] }];
}

/// Four SHA-256 rounds, the new `e, f, g, h` (`SHA256H2`).
@trusted
@constant_time
@arch(aarch64)
@target_feature([cpu::Feature::Sha2])
pub fn sha256h2(efgh: [Secret<u32>; 4], abcd: [Secret<u32>; 4], wk: [Secret<u32>; 4]) [Secret<u32>; 4]
    ensures |r| words4(r) == arm_sha256_hash(words4(abcd), words4(efgh), words4(wk), false)
{
    let efgh_w: [u32; 4] = [efgh[0].v, efgh[1].v, efgh[2].v, efgh[3].v];
    let abcd_w: [u32; 4] = [abcd[0].v, abcd[1].v, abcd[2].v, abcd[3].v];
    let wk_w: [u32; 4] = [wk[0].v, wk[1].v, wk[2].v, wk[3].v];
    let mut o: [u32; 4] = [0; 4];
    unsafe arm_neon::vst1q_u32(
        &mut o[0],
        arm_neon::vsha256h2q_u32(
            arm_neon::vld1q_u32(&efgh_w[0]),
            arm_neon::vld1q_u32(&abcd_w[0]),
            arm_neon::vld1q_u32(&wk_w[0]),
        ),
    );
    return [Secret::<u32> { v: o[0] }, Secret::<u32> { v: o[1] }, Secret::<u32> { v: o[2] }, Secret::<u32> { v: o[3] }];
}

/// The first half of four schedule words (`SHA256SU0`): `w[t] + sigma0(w[t + 1])` from `w0_3` and `w4_7`.
@trusted
@constant_time
@arch(aarch64)
@target_feature([cpu::Feature::Sha2])
pub fn sha256su0(w0_3: [Secret<u32>; 4], w4_7: [Secret<u32>; 4]) [Secret<u32>; 4]
    ensures |r| words4(r) == arm_sha256_su0(words4(w0_3), words4(w4_7))
{
    let w0_3_w: [u32; 4] = [w0_3[0].v, w0_3[1].v, w0_3[2].v, w0_3[3].v];
    let w4_7_w: [u32; 4] = [w4_7[0].v, w4_7[1].v, w4_7[2].v, w4_7[3].v];
    let mut o: [u32; 4] = [0; 4];
    unsafe arm_neon::vst1q_u32(
        &mut o[0],
        arm_neon::vsha256su0q_u32(arm_neon::vld1q_u32(&w0_3_w[0]), arm_neon::vld1q_u32(&w4_7_w[0])),
    );
    return [Secret::<u32> { v: o[0] }, Secret::<u32> { v: o[1] }, Secret::<u32> { v: o[2] }, Secret::<u32> { v: o[3] }];
}

/// Four schedule words (`SHA256SU1`) from the first halves `tw0_3`, `w8_11` and `w12_15`.
@trusted
@constant_time
@arch(aarch64)
@target_feature([cpu::Feature::Sha2])
pub fn sha256su1(tw0_3: [Secret<u32>; 4], w8_11: [Secret<u32>; 4], w12_15: [Secret<u32>; 4]) [Secret<u32>; 4]
    ensures |r| words4(r) == arm_sha256_su1(words4(tw0_3), words4(w8_11), words4(w12_15))
{
    let tw0_3_w: [u32; 4] = [tw0_3[0].v, tw0_3[1].v, tw0_3[2].v, tw0_3[3].v];
    let w8_11_w: [u32; 4] = [w8_11[0].v, w8_11[1].v, w8_11[2].v, w8_11[3].v];
    let w12_15_w: [u32; 4] = [w12_15[0].v, w12_15[1].v, w12_15[2].v, w12_15[3].v];
    let mut o: [u32; 4] = [0; 4];
    unsafe arm_neon::vst1q_u32(
        &mut o[0],
        arm_neon::vsha256su1q_u32(
            arm_neon::vld1q_u32(&tw0_3_w[0]),
            arm_neon::vld1q_u32(&w8_11_w[0]),
            arm_neon::vld1q_u32(&w12_15_w[0]),
        ),
    );
    return [Secret::<u32> { v: o[0] }, Secret::<u32> { v: o[1] }, Secret::<u32> { v: o[2] }, Secret::<u32> { v: o[3] }];
}

/// Two SHA-256 rounds (SHA256RNDS2): A, B, E, F after them from `cdgh`, `abef` and `wk`'s lanes 0 and 1.
@trusted
@constant_time
@arch(x86_64)
@target_feature([cpu::Feature::Sha, cpu::Feature::Sse41])
pub fn sha256rnds2(cdgh: [Secret<u32>; 4], abef: [Secret<u32>; 4], wk: [Secret<u32>; 4]) [Secret<u32>; 4]
    ensures |r| words4(r) == intel_sha256_rnds2(words4(cdgh), words4(abef), words4(wk))
{
    let cdgh_w: [u32; 4] = [cdgh[0].v, cdgh[1].v, cdgh[2].v, cdgh[3].v];
    let abef_w: [u32; 4] = [abef[0].v, abef[1].v, abef[2].v, abef[3].v];
    let wk_w: [u32; 4] = [wk[0].v, wk[1].v, wk[2].v, wk[3].v];
    let mut o: [u32; 4] = [0; 4];
    unsafe immintrin::_mm_storeu_si128(
        ((&mut o) as *mut [u32; 4]) as *mut immintrin::__m128i_u,
        immintrin::_mm_sha256rnds2_epu32(
            unsafe immintrin::_mm_loadu_si128(((&cdgh_w) as *const [u32; 4]) as *const immintrin::__m128i_u),
            unsafe immintrin::_mm_loadu_si128(((&abef_w) as *const [u32; 4]) as *const immintrin::__m128i_u),
            unsafe immintrin::_mm_loadu_si128(((&wk_w) as *const [u32; 4]) as *const immintrin::__m128i_u),
        ),
    );
    return [Secret::<u32> { v: o[0] }, Secret::<u32> { v: o[1] }, Secret::<u32> { v: o[2] }, Secret::<u32> { v: o[3] }];
}

/// The first half of four schedule words (SHA256MSG1).
@trusted
@constant_time
@arch(x86_64)
@target_feature([cpu::Feature::Sha, cpu::Feature::Sse41])
pub fn sha256msg1(x: [Secret<u32>; 4], y: [Secret<u32>; 4]) [Secret<u32>; 4]
    ensures |r| words4(r) == intel_sha256_msg1(words4(x), words4(y))
{
    let x_w: [u32; 4] = [x[0].v, x[1].v, x[2].v, x[3].v];
    let y_w: [u32; 4] = [y[0].v, y[1].v, y[2].v, y[3].v];
    let mut o: [u32; 4] = [0; 4];
    unsafe immintrin::_mm_storeu_si128(
        ((&mut o) as *mut [u32; 4]) as *mut immintrin::__m128i_u,
        immintrin::_mm_sha256msg1_epu32(
            unsafe immintrin::_mm_loadu_si128(((&x_w) as *const [u32; 4]) as *const immintrin::__m128i_u),
            unsafe immintrin::_mm_loadu_si128(((&y_w) as *const [u32; 4]) as *const immintrin::__m128i_u),
        ),
    );
    return [Secret::<u32> { v: o[0] }, Secret::<u32> { v: o[1] }, Secret::<u32> { v: o[2] }, Secret::<u32> { v: o[3] }];
}

/// Four schedule words from their sums without sigma1 (SHA256MSG2).
@trusted
@constant_time
@arch(x86_64)
@target_feature([cpu::Feature::Sha, cpu::Feature::Sse41])
pub fn sha256msg2(x: [Secret<u32>; 4], y: [Secret<u32>; 4]) [Secret<u32>; 4]
    ensures |r| words4(r) == intel_sha256_msg2(words4(x), words4(y))
{
    let x_w: [u32; 4] = [x[0].v, x[1].v, x[2].v, x[3].v];
    let y_w: [u32; 4] = [y[0].v, y[1].v, y[2].v, y[3].v];
    let mut o: [u32; 4] = [0; 4];
    unsafe immintrin::_mm_storeu_si128(
        ((&mut o) as *mut [u32; 4]) as *mut immintrin::__m128i_u,
        immintrin::_mm_sha256msg2_epu32(
            unsafe immintrin::_mm_loadu_si128(((&x_w) as *const [u32; 4]) as *const immintrin::__m128i_u),
            unsafe immintrin::_mm_loadu_si128(((&y_w) as *const [u32; 4]) as *const immintrin::__m128i_u),
        ),
    );
    return [Secret::<u32> { v: o[0] }, Secret::<u32> { v: o[1] }, Secret::<u32> { v: o[2] }, Secret::<u32> { v: o[3] }];
}

// ---- SHA-512 and SHA-3 instructions ----
//
// Arm's SHA512H, SHA512H2, SHA512SU0, SHA512SU1 (FEAT_SHA512) and EOR3, RAX1, XAR, BCAX (FEAT_SHA3) take
// and give pairs of secret 64-bit words, a vector register's lanes from lane 0. Each `ensures` is Arm's
// shared pseudocode of the instruction, which the processor computes and no proof checks (`@trusted`);
// Arm lists each as data-independent in time (DIT).

/// The values of two secret words.
pub spec fn words2(x: [Secret<u64>; 2]) [u64; 2] {
    return [x[0].v, x[1].v];
}

// Arm's `SHAmajority` and the sigmas of its SHA-512 pseudocode.
spec fn sha_majority64(x: u64, y: u64, z: u64) u64 {
    return x & y | (x | y) & z;
}

spec fn sha512_sigma0(x: u64) u64 {
    return x.rotate_right(28) ^ x.rotate_right(34) ^ x.rotate_right(39);
}

spec fn sha512_sigma1(x: u64) u64 {
    return x.rotate_right(14) ^ x.rotate_right(18) ^ x.rotate_right(41);
}

spec fn sha512_sched0(x: u64) u64 {
    return x.rotate_right(1) ^ x.rotate_right(8) ^ x >> 7;
}

spec fn sha512_sched1(x: u64) u64 {
    return x.rotate_right(19) ^ x.rotate_right(61) ^ x >> 6;
}

/// Arm's `SHA512H` with operands `w` (Vd), `x` (Vn) and `y` (Vm).
pub spec fn arm_sha512h(w: [u64; 2], x: [u64; 2], y: [u64; 2]) [u64; 2] {
    let v1 = (y[1] & x[0] ^ ~y[1] & x[1]).wrapping_add(sha512_sigma1(y[1])).wrapping_add(w[1]);
    let tmp = v1.wrapping_add(y[0]);
    let v0 = (tmp & y[1] ^ ~tmp & x[0]).wrapping_add(sha512_sigma1(tmp)).wrapping_add(w[0]);
    return [v0, v1];
}

/// Arm's `SHA512H2` with operands `w` (Vd), `x` (Vn) and `y` (Vm).
pub spec fn arm_sha512h2(w: [u64; 2], x: [u64; 2], y: [u64; 2]) [u64; 2] {
    let v1 = sha_majority64(x[0], y[1], y[0]).wrapping_add(sha512_sigma0(y[0])).wrapping_add(w[1]);
    let v0 = sha_majority64(v1, y[0], y[1]).wrapping_add(sha512_sigma0(v1)).wrapping_add(w[0]);
    return [v0, v1];
}

/// Arm's `SHA512SU0` with operands `w` (Vd) and `x` (Vn).
pub spec fn arm_sha512su0(w: [u64; 2], x: [u64; 2]) [u64; 2] {
    return [w[0].wrapping_add(sha512_sched0(w[1])), w[1].wrapping_add(sha512_sched0(x[0]))];
}

/// Arm's `SHA512SU1` with operands `w` (Vd), `x` (Vn) and `y` (Vm).
pub spec fn arm_sha512su1(w: [u64; 2], x: [u64; 2], y: [u64; 2]) [u64; 2] {
    return [
        w[0].wrapping_add(sha512_sched1(x[0])).wrapping_add(y[0]),
        w[1].wrapping_add(sha512_sched1(x[1])).wrapping_add(y[1]),
    ];
}

/// Two SHA-512 rounds' first parts (`SHA512H`): from `w` (Vd), `x` (Vn) and `y` (Vm).
@trusted
@constant_time
@arch(aarch64)
@target_feature([cpu::Feature::Sha512])
pub fn sha512h(w: [Secret<u64>; 2], x: [Secret<u64>; 2], y: [Secret<u64>; 2]) [Secret<u64>; 2]
    ensures |r| words2(r) == arm_sha512h(words2(w), words2(x), words2(y))
{
    let w_w: [u64; 2] = [w[0].v, w[1].v];
    let x_w: [u64; 2] = [x[0].v, x[1].v];
    let y_w: [u64; 2] = [y[0].v, y[1].v];
    let mut o: [u64; 2] = [0; 2];
    unsafe arm_neon::vst1q_u64(
        &mut o[0],
        arm_neon::vsha512hq_u64(
            arm_neon::vld1q_u64(&w_w[0]),
            arm_neon::vld1q_u64(&x_w[0]),
            arm_neon::vld1q_u64(&y_w[0]),
        ),
    );
    return [Secret::<u64> { v: o[0] }, Secret::<u64> { v: o[1] }];
}

/// Two SHA-512 rounds' second parts (`SHA512H2`): from `w` (Vd), `x` (Vn) and `y` (Vm).
@trusted
@constant_time
@arch(aarch64)
@target_feature([cpu::Feature::Sha512])
pub fn sha512h2(w: [Secret<u64>; 2], x: [Secret<u64>; 2], y: [Secret<u64>; 2]) [Secret<u64>; 2]
    ensures |r| words2(r) == arm_sha512h2(words2(w), words2(x), words2(y))
{
    let w_w: [u64; 2] = [w[0].v, w[1].v];
    let x_w: [u64; 2] = [x[0].v, x[1].v];
    let y_w: [u64; 2] = [y[0].v, y[1].v];
    let mut o: [u64; 2] = [0; 2];
    unsafe arm_neon::vst1q_u64(
        &mut o[0],
        arm_neon::vsha512h2q_u64(
            arm_neon::vld1q_u64(&w_w[0]),
            arm_neon::vld1q_u64(&x_w[0]),
            arm_neon::vld1q_u64(&y_w[0]),
        ),
    );
    return [Secret::<u64> { v: o[0] }, Secret::<u64> { v: o[1] }];
}

/// The first half of two schedule words (`SHA512SU0`): from `w` (Vd) and `x` (Vn).
@trusted
@constant_time
@arch(aarch64)
@target_feature([cpu::Feature::Sha512])
pub fn sha512su0(w: [Secret<u64>; 2], x: [Secret<u64>; 2]) [Secret<u64>; 2]
    ensures |r| words2(r) == arm_sha512su0(words2(w), words2(x))
{
    let w_w: [u64; 2] = [w[0].v, w[1].v];
    let x_w: [u64; 2] = [x[0].v, x[1].v];
    let mut o: [u64; 2] = [0; 2];
    unsafe arm_neon::vst1q_u64(
        &mut o[0],
        arm_neon::vsha512su0q_u64(arm_neon::vld1q_u64(&w_w[0]), arm_neon::vld1q_u64(&x_w[0])),
    );
    return [Secret::<u64> { v: o[0] }, Secret::<u64> { v: o[1] }];
}

/// Two schedule words (`SHA512SU1`): from `w` (Vd), `x` (Vn) and `y` (Vm).
@trusted
@constant_time
@arch(aarch64)
@target_feature([cpu::Feature::Sha512])
pub fn sha512su1(w: [Secret<u64>; 2], x: [Secret<u64>; 2], y: [Secret<u64>; 2]) [Secret<u64>; 2]
    ensures |r| words2(r) == arm_sha512su1(words2(w), words2(x), words2(y))
{
    let w_w: [u64; 2] = [w[0].v, w[1].v];
    let x_w: [u64; 2] = [x[0].v, x[1].v];
    let y_w: [u64; 2] = [y[0].v, y[1].v];
    let mut o: [u64; 2] = [0; 2];
    unsafe arm_neon::vst1q_u64(
        &mut o[0],
        arm_neon::vsha512su1q_u64(
            arm_neon::vld1q_u64(&w_w[0]),
            arm_neon::vld1q_u64(&x_w[0]),
            arm_neon::vld1q_u64(&y_w[0]),
        ),
    );
    return [Secret::<u64> { v: o[0] }, Secret::<u64> { v: o[1] }];
}

/// `a ^ b ^ c` per word (`EOR3`).
@trusted
@constant_time
@arch(aarch64)
@target_feature([cpu::Feature::Sha3])
pub fn eor3(a: [Secret<u64>; 2], b: [Secret<u64>; 2], c: [Secret<u64>; 2]) [Secret<u64>; 2]
    ensures |r| words2(r) == [a[0].v ^ b[0].v ^ c[0].v, a[1].v ^ b[1].v ^ c[1].v]
{
    let a_w: [u64; 2] = [a[0].v, a[1].v];
    let b_w: [u64; 2] = [b[0].v, b[1].v];
    let c_w: [u64; 2] = [c[0].v, c[1].v];
    let mut o: [u64; 2] = [0; 2];
    unsafe arm_neon::vst1q_u8(
        ((&mut o) as *mut [u64; 2]) as *mut u8,
        arm_neon::veor3q_u8(
            arm_neon::vld1q_u8(((&a_w) as *const [u64; 2]) as *const u8),
            arm_neon::vld1q_u8(((&b_w) as *const [u64; 2]) as *const u8),
            arm_neon::vld1q_u8(((&c_w) as *const [u64; 2]) as *const u8),
        ),
    );
    return [Secret::<u64> { v: o[0] }, Secret::<u64> { v: o[1] }];
}

/// `a ^ b.rotate_left(1)` per word (`RAX1`).
@trusted
@constant_time
@arch(aarch64)
@target_feature([cpu::Feature::Sha3])
pub fn rax1(a: [Secret<u64>; 2], b: [Secret<u64>; 2]) [Secret<u64>; 2]
    ensures |r| words2(r) == [a[0].v ^ b[0].v.rotate_left(1), a[1].v ^ b[1].v.rotate_left(1)]
{
    let a_w: [u64; 2] = [a[0].v, a[1].v];
    let b_w: [u64; 2] = [b[0].v, b[1].v];
    let mut o: [u64; 2] = [0; 2];
    unsafe arm_neon::vst1q_u64(
        &mut o[0],
        arm_neon::vrax1q_u64(arm_neon::vld1q_u64(&a_w[0]), arm_neon::vld1q_u64(&b_w[0])),
    );
    return [Secret::<u64> { v: o[0] }, Secret::<u64> { v: o[1] }];
}

/// `(a ^ b).rotate_right(N)` per word, `N` below 64 (`XAR`).
@trusted
@constant_time
@arch(aarch64)
@target_feature([cpu::Feature::Sha3])
pub fn xar<const N: i32>(a: [Secret<u64>; 2], b: [Secret<u64>; 2]) [Secret<u64>; 2]
    ensures |r| words2(r) == [(a[0].v ^ b[0].v).rotate_right(N as u32), (a[1].v ^ b[1].v).rotate_right(N as u32)]
{
    static_assert(N >= 0 && N < 64, "xar: the rotation is below 64");
    let a_w: [u64; 2] = [a[0].v, a[1].v];
    let b_w: [u64; 2] = [b[0].v, b[1].v];
    let mut o: [u64; 2] = [0; 2];
    unsafe arm_neon::vst1q_u64(
        &mut o[0],
        arm_neon::vxarq_u64(arm_neon::vld1q_u64(&a_w[0]), arm_neon::vld1q_u64(&b_w[0]), N),
    );
    return [Secret::<u64> { v: o[0] }, Secret::<u64> { v: o[1] }];
}

/// `a ^ (b & ~c)` per word (`BCAX`).
@trusted
@constant_time
@arch(aarch64)
@target_feature([cpu::Feature::Sha3])
pub fn bcax(a: [Secret<u64>; 2], b: [Secret<u64>; 2], c: [Secret<u64>; 2]) [Secret<u64>; 2]
    ensures |r| words2(r) == [a[0].v ^ b[0].v & ~c[0].v, a[1].v ^ b[1].v & ~c[1].v]
{
    let a_w: [u64; 2] = [a[0].v, a[1].v];
    let b_w: [u64; 2] = [b[0].v, b[1].v];
    let c_w: [u64; 2] = [c[0].v, c[1].v];
    let mut o: [u64; 2] = [0; 2];
    unsafe arm_neon::vst1q_u8(
        ((&mut o) as *mut [u64; 2]) as *mut u8,
        arm_neon::vbcaxq_u8(
            arm_neon::vld1q_u8(((&a_w) as *const [u64; 2]) as *const u8),
            arm_neon::vld1q_u8(((&b_w) as *const [u64; 2]) as *const u8),
            arm_neon::vld1q_u8(((&c_w) as *const [u64; 2]) as *const u8),
        ),
    );
    return [Secret::<u64> { v: o[0] }, Secret::<u64> { v: o[1] }];
}

// ---- x86-64's SHA-512 instructions ----
//
// VSHA512RNDS2, VSHA512MSG1 and VSHA512MSG2 (the SHA512 extension) take and give groups of four secret
// 64-bit words, a ymm register's lanes from lane 0, and two in an xmm register. Each `ensures` is Intel's
// pseudocode, which the processor computes and no proof checks (`@trusted`); Intel lists them as
// data-independent in time (DOIT).

/// The values of four secret 64-bit words.
pub spec fn qwords4(x: [Secret<u64>; 4]) [u64; 4] {
    return [x[0].v, x[1].v, x[2].v, x[3].v];
}

// Intel's `CH` and `MAJ` of its SHA-512 pseudocode.
spec fn sha512_ch(e: u64, f: u64, g: u64) u64 {
    return e & f ^ g & ~e;
}

spec fn sha512_maj(a: u64, b: u64, c: u64) u64 {
    return a & b ^ a & c ^ b & c;
}

/// One round of Intel's VSHA512RNDS2 on `A..H` (`s[0]` to `s[7]`) with word plus constant `wk`.
pub spec fn intel_sha512_round(s: [u64; 8], wk: u64) [u64; 8] {
    let t = sha512_ch(s[4], s[5], s[6]).wrapping_add(sha512_sigma1(s[4])).wrapping_add(wk).wrapping_add(s[7]);
    let a = t.wrapping_add(sha512_maj(s[0], s[1], s[2])).wrapping_add(sha512_sigma0(s[0]));
    let e = t.wrapping_add(s[3]);
    return [a, s[0], s[1], s[2], e, s[4], s[5], s[6]];
}

/// Intel's VSHA512RNDS2 with `cdgh` (the destination: C, D, G, H in lanes 3 to 0), `abef` (A, B, E, F)
/// and `wk` (the xmm operand, lanes 0 and 1): A, B, E, F after two rounds, in lanes 3 to 0.
pub spec fn intel_sha512_rnds2(cdgh: [u64; 4], abef: [u64; 4], wk: [u64; 2]) [u64; 4] {
    let s0: [u64; 8] = [abef[3], abef[2], cdgh[3], cdgh[2], abef[1], abef[0], cdgh[1], cdgh[0]];
    let s2 = intel_sha512_round(intel_sha512_round(s0, wk[0]), wk[1]);
    return [s2[5], s2[4], s2[1], s2[0]];
}

/// Intel's VSHA512MSG1: lane `i` is `x[i] + s0(W[i + 1])`, `W` the words of `x` then `y[0]`.
pub spec fn intel_sha512_msg1(x: [u64; 4], y: [u64; 2]) [u64; 4] {
    return [
        x[0].wrapping_add(sha512_sched0(x[1])),
        x[1].wrapping_add(sha512_sched0(x[2])),
        x[2].wrapping_add(sha512_sched0(x[3])),
        x[3].wrapping_add(sha512_sched0(y[0])),
    ];
}

/// Intel's VSHA512MSG2: `W16 = x[0] + s1(y[2])`, `W17 = x[1] + s1(y[3])`, `W18 = x[2] + s1(W16)`, `W19 =
/// x[3] + s1(W17)`.
pub spec fn intel_sha512_msg2(x: [u64; 4], y: [u64; 4]) [u64; 4] {
    let w16 = x[0].wrapping_add(sha512_sched1(y[2]));
    let w17 = x[1].wrapping_add(sha512_sched1(y[3]));
    return [w16, w17, x[2].wrapping_add(sha512_sched1(w16)), x[3].wrapping_add(sha512_sched1(w17))];
}

/// Two SHA-512 rounds (VSHA512RNDS2): A, B, E, F after them from `cdgh`, `abef` and `wk`.
@trusted
@constant_time
@arch(x86_64)
@target_feature([cpu::Feature::Sha512ni])
pub fn sha512rnds2(cdgh: [Secret<u64>; 4], abef: [Secret<u64>; 4], wk: [Secret<u64>; 2]) [Secret<u64>; 4]
    ensures |r| qwords4(r) == intel_sha512_rnds2(qwords4(cdgh), qwords4(abef), words2(wk))
{
    let cdgh_w: [u64; 4] = [cdgh[0].v, cdgh[1].v, cdgh[2].v, cdgh[3].v];
    let abef_w: [u64; 4] = [abef[0].v, abef[1].v, abef[2].v, abef[3].v];
    let wk_w: [u64; 2] = [wk[0].v, wk[1].v];
    let mut o: [u64; 4] = [0; 4];
    unsafe immintrin::_mm256_storeu_si256(
        ((&mut o) as *mut [u64; 4]) as *mut immintrin::__m256i_u,
        immintrin::_mm256_sha512rnds2_epi64(
            unsafe immintrin::_mm256_loadu_si256(((&cdgh_w) as *const [u64; 4]) as *const immintrin::__m256i_u),
            unsafe immintrin::_mm256_loadu_si256(((&abef_w) as *const [u64; 4]) as *const immintrin::__m256i_u),
            unsafe immintrin::_mm_loadu_si128(((&wk_w) as *const [u64; 2]) as *const immintrin::__m128i_u),
        ),
    );
    return [Secret::<u64> { v: o[0] }, Secret::<u64> { v: o[1] }, Secret::<u64> { v: o[2] }, Secret::<u64> { v: o[3] }];
}

/// The first half of four schedule words (VSHA512MSG1).
@trusted
@constant_time
@arch(x86_64)
@target_feature([cpu::Feature::Sha512ni])
pub fn sha512msg1(x: [Secret<u64>; 4], y: [Secret<u64>; 2]) [Secret<u64>; 4]
    ensures |r| qwords4(r) == intel_sha512_msg1(qwords4(x), words2(y))
{
    let x_w: [u64; 4] = [x[0].v, x[1].v, x[2].v, x[3].v];
    let y_w: [u64; 2] = [y[0].v, y[1].v];
    let mut o: [u64; 4] = [0; 4];
    unsafe immintrin::_mm256_storeu_si256(
        ((&mut o) as *mut [u64; 4]) as *mut immintrin::__m256i_u,
        immintrin::_mm256_sha512msg1_epi64(
            unsafe immintrin::_mm256_loadu_si256(((&x_w) as *const [u64; 4]) as *const immintrin::__m256i_u),
            unsafe immintrin::_mm_loadu_si128(((&y_w) as *const [u64; 2]) as *const immintrin::__m128i_u),
        ),
    );
    return [Secret::<u64> { v: o[0] }, Secret::<u64> { v: o[1] }, Secret::<u64> { v: o[2] }, Secret::<u64> { v: o[3] }];
}

/// Four schedule words from their sums without s1 (VSHA512MSG2).
@trusted
@constant_time
@arch(x86_64)
@target_feature([cpu::Feature::Sha512ni])
pub fn sha512msg2(x: [Secret<u64>; 4], y: [Secret<u64>; 4]) [Secret<u64>; 4]
    ensures |r| qwords4(r) == intel_sha512_msg2(qwords4(x), qwords4(y))
{
    let x_w: [u64; 4] = [x[0].v, x[1].v, x[2].v, x[3].v];
    let y_w: [u64; 4] = [y[0].v, y[1].v, y[2].v, y[3].v];
    let mut o: [u64; 4] = [0; 4];
    unsafe immintrin::_mm256_storeu_si256(
        ((&mut o) as *mut [u64; 4]) as *mut immintrin::__m256i_u,
        immintrin::_mm256_sha512msg2_epi64(
            unsafe immintrin::_mm256_loadu_si256(((&x_w) as *const [u64; 4]) as *const immintrin::__m256i_u),
            unsafe immintrin::_mm256_loadu_si256(((&y_w) as *const [u64; 4]) as *const immintrin::__m256i_u),
        ),
    );
    return [Secret::<u64> { v: o[0] }, Secret::<u64> { v: o[1] }, Secret::<u64> { v: o[2] }, Secret::<u64> { v: o[3] }];
}

// ---- AES (FIPS 197) and GHASH (NIST SP 800-38D) instructions ----
//
// Intel AES-NI (`aesenc`, `aesenclast`, `aesdec`, `aesdeclast`, `aesimc`) and PCLMULQDQ (`pclmulqdq`),
// and Arm FEAT_AES (`aese`, `aesmc`, `aesd`, `aesimc`) and FEAT_PMULL (`pmull`), take and give 16-byte
// secret blocks. Each `ensures` states the instruction's FIPS 197 / SP 800-38D semantics, which the
// processor computes (`@trusted`) in data-independent time (`@constant_time`).

/// The values of a 16-byte secret block.
pub spec fn bytes16(x: [Secret<u8>; 16]) [u8; 16] {
    return [
        x[0].v,
        x[1].v,
        x[2].v,
        x[3].v,
        x[4].v,
        x[5].v,
        x[6].v,
        x[7].v,
        x[8].v,
        x[9].v,
        x[10].v,
        x[11].v,
        x[12].v,
        x[13].v,
        x[14].v,
        x[15].v,
    ];
}

/// Multiplication by `x` in GF(2^8) modulo `x^8 + x^4 + x^3 + x + 1` (FIPS 197, 4.2.1).
@opaque
pub spec fn aes_xtime(a: u8) u8 {
    return a << 1 ^ if (a & 0x80) != 0 {
        0x1bu8
    } else {
        0u8
    };
}

// `v` if bit `k` of `b` is 1, else 0.
@opaque
pub spec fn aes_gf_mul_bit(v: u8, b: u8, k: u8) u8
    requires k < 8
{
    return if (b >> k & 1) != 0 {
        v
    } else {
        0u8
    };
}

/// Multiplication in GF(2^8) modulo `x^8 + x^4 + x^3 + x + 1`.
@opaque
pub spec fn aes_gf_mul(a: u8, b: u8) u8 {
    let a1 = aes_xtime(a);
    let a2 = aes_xtime(a1);
    let a3 = aes_xtime(a2);
    let a4 = aes_xtime(a3);
    let a5 = aes_xtime(a4);
    let a6 = aes_xtime(a5);
    let a7 = aes_xtime(a6);
    let p0 = aes_gf_mul_bit(a, b, 0);
    let p1 = aes_gf_mul_bit(a1, b, 1);
    let p2 = aes_gf_mul_bit(a2, b, 2);
    let p3 = aes_gf_mul_bit(a3, b, 3);
    let p4 = aes_gf_mul_bit(a4, b, 4);
    let p5 = aes_gf_mul_bit(a5, b, 5);
    let p6 = aes_gf_mul_bit(a6, b, 6);
    let p7 = aes_gf_mul_bit(a7, b, 7);
    return p0 ^ p1 ^ p2 ^ p3 ^ p4 ^ p5 ^ p6 ^ p7;
}

/// Multiplicative inverse in GF(2^8) (`x^254`, with `0 -> 0`).
@opaque
pub spec fn aes_gf_inv(x: u8) u8 {
    let x2 = aes_gf_mul(x, x);
    let x3 = aes_gf_mul(x2, x);
    let x6 = aes_gf_mul(x3, x3);
    let x12 = aes_gf_mul(x6, x6);
    let x14 = aes_gf_mul(x12, x2);
    let x15 = aes_gf_mul(x14, x);
    let x30 = aes_gf_mul(x15, x15);
    let x60 = aes_gf_mul(x30, x30);
    let x120 = aes_gf_mul(x60, x60);
    let x126 = aes_gf_mul(x120, x6);
    let x252 = aes_gf_mul(x126, x126);
    return aes_gf_mul(x252, x2);
}

/// The AES forward S-box (FIPS 197, 5.1.1).
@opaque
pub spec fn aes_sbox(x: u8) u8 {
    let y = aes_gf_inv(x);
    return y ^ y.rotate_left(1) ^ y.rotate_left(2) ^ y.rotate_left(3) ^ y.rotate_left(4) ^ 0x63u8;
}

/// The AES inverse S-box (FIPS 197, 5.3.2).
@opaque
pub spec fn aes_inv_sbox(x: u8) u8 {
    return aes_gf_inv(x.rotate_left(1) ^ x.rotate_left(3) ^ x.rotate_left(6) ^ 0x05u8);
}

/// FIPS 197 `AddRoundKey`.
pub spec fn aes_add_round_key(s: [u8; 16], rk: [u8; 16]) [u8; 16] {
    return [
        s[0] ^ rk[0],
        s[1] ^ rk[1],
        s[2] ^ rk[2],
        s[3] ^ rk[3],
        s[4] ^ rk[4],
        s[5] ^ rk[5],
        s[6] ^ rk[6],
        s[7] ^ rk[7],
        s[8] ^ rk[8],
        s[9] ^ rk[9],
        s[10] ^ rk[10],
        s[11] ^ rk[11],
        s[12] ^ rk[12],
        s[13] ^ rk[13],
        s[14] ^ rk[14],
        s[15] ^ rk[15],
    ];
}

/// FIPS 197 `SubBytes`.
pub spec fn aes_sub_bytes(s: [u8; 16]) [u8; 16] {
    return [
        aes_sbox(s[0]),
        aes_sbox(s[1]),
        aes_sbox(s[2]),
        aes_sbox(s[3]),
        aes_sbox(s[4]),
        aes_sbox(s[5]),
        aes_sbox(s[6]),
        aes_sbox(s[7]),
        aes_sbox(s[8]),
        aes_sbox(s[9]),
        aes_sbox(s[10]),
        aes_sbox(s[11]),
        aes_sbox(s[12]),
        aes_sbox(s[13]),
        aes_sbox(s[14]),
        aes_sbox(s[15]),
    ];
}

/// FIPS 197 `InvSubBytes`.
pub spec fn aes_inv_sub_bytes(s: [u8; 16]) [u8; 16] {
    return [
        aes_inv_sbox(s[0]),
        aes_inv_sbox(s[1]),
        aes_inv_sbox(s[2]),
        aes_inv_sbox(s[3]),
        aes_inv_sbox(s[4]),
        aes_inv_sbox(s[5]),
        aes_inv_sbox(s[6]),
        aes_inv_sbox(s[7]),
        aes_inv_sbox(s[8]),
        aes_inv_sbox(s[9]),
        aes_inv_sbox(s[10]),
        aes_inv_sbox(s[11]),
        aes_inv_sbox(s[12]),
        aes_inv_sbox(s[13]),
        aes_inv_sbox(s[14]),
        aes_inv_sbox(s[15]),
    ];
}

/// FIPS 197 `ShiftRows`.
pub spec fn aes_shift_rows(s: [u8; 16]) [u8; 16] {
    return [s[0], s[5], s[10], s[15], s[4], s[9], s[14], s[3], s[8], s[13], s[2], s[7], s[12], s[1], s[6], s[11]];
}

/// FIPS 197 `InvShiftRows`.
pub spec fn aes_inv_shift_rows(s: [u8; 16]) [u8; 16] {
    return [s[0], s[13], s[10], s[7], s[4], s[1], s[14], s[11], s[8], s[5], s[2], s[15], s[12], s[9], s[6], s[3]];
}

// One column of `MixColumns` (FIPS 197, 5.1.3).
pub spec fn aes_mix_col(a: u8, b: u8, c: u8, d: u8) [u8; 4] {
    let t = a ^ b ^ c ^ d;
    return [a ^ t ^ aes_xtime(a ^ b), b ^ t ^ aes_xtime(b ^ c), c ^ t ^ aes_xtime(c ^ d), d ^ t ^ aes_xtime(d ^ a)];
}

/// FIPS 197 `MixColumns`.
pub spec fn aes_mix_columns(s: [u8; 16]) [u8; 16] {
    let c0 = aes_mix_col(s[0], s[1], s[2], s[3]);
    let c1 = aes_mix_col(s[4], s[5], s[6], s[7]);
    let c2 = aes_mix_col(s[8], s[9], s[10], s[11]);
    let c3 = aes_mix_col(s[12], s[13], s[14], s[15]);
    return [
        c0[0],
        c0[1],
        c0[2],
        c0[3],
        c1[0],
        c1[1],
        c1[2],
        c1[3],
        c2[0],
        c2[1],
        c2[2],
        c2[3],
        c3[0],
        c3[1],
        c3[2],
        c3[3],
    ];
}

// One column of `InvMixColumns` (FIPS 197, 5.3.3): pre-multiply by (5, 0, 4, 0) then `MixColumns`.
pub spec fn aes_inv_mix_col(a: u8, b: u8, c: u8, d: u8) [u8; 4] {
    let u = aes_xtime(aes_xtime(a ^ c));
    let v = aes_xtime(aes_xtime(b ^ d));
    return aes_mix_col(a ^ u, b ^ v, c ^ u, d ^ v);
}

/// FIPS 197 `InvMixColumns`.
@opaque
pub spec fn aes_inv_mix_columns(s: [u8; 16]) [u8; 16] {
    let c0 = aes_inv_mix_col(s[0], s[1], s[2], s[3]);
    let c1 = aes_inv_mix_col(s[4], s[5], s[6], s[7]);
    let c2 = aes_inv_mix_col(s[8], s[9], s[10], s[11]);
    let c3 = aes_inv_mix_col(s[12], s[13], s[14], s[15]);
    return [
        c0[0],
        c0[1],
        c0[2],
        c0[3],
        c1[0],
        c1[1],
        c1[2],
        c1[3],
        c2[0],
        c2[1],
        c2[2],
        c2[3],
        c3[0],
        c3[1],
        c3[2],
        c3[3],
    ];
}

/// One full AES encryption round (`SubBytes`, `ShiftRows`, `MixColumns`, `AddRoundKey`).
@opaque
pub spec fn aes_enc_round(s: [u8; 16], rk: [u8; 16]) [u8; 16] {
    return aes_add_round_key(aes_mix_columns(aes_shift_rows(aes_sub_bytes(s))), rk);
}

/// The final AES encryption round (`SubBytes`, `ShiftRows`, `AddRoundKey`).
@opaque
pub spec fn aes_enc_last(s: [u8; 16], rk: [u8; 16]) [u8; 16] {
    return aes_add_round_key(aes_shift_rows(aes_sub_bytes(s)), rk);
}

/// One full Equivalent Inverse Cipher round (`InvSubBytes`, `InvShiftRows`, `InvMixColumns`, `AddRoundKey`).
@opaque
pub spec fn aes_dec_round(s: [u8; 16], rk: [u8; 16]) [u8; 16] {
    return aes_add_round_key(aes_inv_mix_columns(aes_inv_shift_rows(aes_inv_sub_bytes(s))), rk);
}

/// The final Equivalent Inverse Cipher round (`InvSubBytes`, `InvShiftRows`, `AddRoundKey`).
@opaque
pub spec fn aes_dec_last(s: [u8; 16], rk: [u8; 16]) [u8; 16] {
    return aes_add_round_key(aes_inv_shift_rows(aes_inv_sub_bytes(s)), rk);
}

/// Arm's `AESE`: `AddRoundKey`, `ShiftRows`, `SubBytes`.
@opaque
pub spec fn arm_aese(s: [u8; 16], rk: [u8; 16]) [u8; 16] {
    return aes_sub_bytes(aes_shift_rows(aes_add_round_key(s, rk)));
}

/// Arm's `AESD`: `AddRoundKey`, `InvShiftRows`, `InvSubBytes`.
@opaque
pub spec fn arm_aesd(s: [u8; 16], rk: [u8; 16]) [u8; 16] {
    return aes_inv_sub_bytes(aes_inv_shift_rows(aes_add_round_key(s, rk)));
}

/// Big-endian u64 from bytes `b[o..o + 8]`.
pub spec fn be_u64_at(b: [u8; 16], o: usize) u64
    requires o <= 8
{
    return b[o] as u64 << 56 | b[o + 1] as u64 << 48 | b[o + 2] as u64 << 40 | b[o + 3] as u64 << 32 | b[o + 4] as u64 << 24 | b[o + 5] as u64 << 16 | b[o + 6] as u64 << 8 | b[o + 7] as u64;
}

/// NIST SP 800-38D Algorithm 1 (steps `i..128`): multiplication in GF(2^128) modulo `x^128 + x^7 + x^2 + x + 1`.
pub spec fn ghash_mul_loop(xhi: u64, xlo: u64, vhi: u64, vlo: u64, zhi: u64, zlo: u64, i: u32) [u64; 2]
    requires i <= 128
    decreases 128 - i
{
    return if i == 128 {
        [zhi, zlo]
    } else {
        let bit = if i < 64 {
            xhi >> (63 - i) as u64 & 1
        } else {
            xlo >> (127 - i) as u64 & 1
        };
        let nzhi = if bit != 0 {
            zhi ^ vhi
        } else {
            zhi
        };
        let nzlo = if bit != 0 {
            zlo ^ vlo
        } else {
            zlo
        };
        let lsb = vlo & 1;
        let nvlo = vlo >> 1 | vhi << 63;
        let nvhi = vhi >> 1 ^ if lsb != 0 {
            0xE100000000000000u64
        } else {
            0u64
        };
        ghash_mul_loop(xhi, xlo, nvhi, nvlo, nzhi, nzlo, i + 1)
    };
}

/// Multiplication in the GCM field GF(2^128) (NIST SP 800-38D, Algorithm 1).
@opaque
pub spec fn ghash_mul_spec(x: [u8; 16], y: [u8; 16]) [u8; 16] {
    let z = ghash_mul_loop(be_u64_at(x, 0), be_u64_at(x, 8), be_u64_at(y, 0), be_u64_at(y, 8), 0, 0, 0);
    return [
        (z[0] >> 56) as u8,
        (z[0] >> 48) as u8,
        (z[0] >> 40) as u8,
        (z[0] >> 32) as u8,
        (z[0] >> 24) as u8,
        (z[0] >> 16) as u8,
        (z[0] >> 8) as u8,
        z[0] as u8,
        (z[1] >> 56) as u8,
        (z[1] >> 48) as u8,
        (z[1] >> 40) as u8,
        (z[1] >> 32) as u8,
        (z[1] >> 24) as u8,
        (z[1] >> 16) as u8,
        (z[1] >> 8) as u8,
        z[1] as u8,
    ];
}

// Unpack `[Secret<u8>; 16]` into raw `[u8; 16]` inside `@trusted` instruction wrappers.
@always_inline
@constant_time
@arch(x86_64 | aarch64)
fn raw16(x: [Secret<u8>; 16]) [u8; 16] {
    return [
        x[0].v,
        x[1].v,
        x[2].v,
        x[3].v,
        x[4].v,
        x[5].v,
        x[6].v,
        x[7].v,
        x[8].v,
        x[9].v,
        x[10].v,
        x[11].v,
        x[12].v,
        x[13].v,
        x[14].v,
        x[15].v,
    ];
}

// Wrap raw `[u8; 16]` back into `[Secret<u8>; 16]` inside `@trusted` instruction wrappers.
@always_inline
@constant_time
@arch(x86_64 | aarch64)
fn sec16(o: [u8; 16]) [Secret<u8>; 16] {
    return [
        Secret::<u8> { v: o[0] },
        Secret::<u8> { v: o[1] },
        Secret::<u8> { v: o[2] },
        Secret::<u8> { v: o[3] },
        Secret::<u8> { v: o[4] },
        Secret::<u8> { v: o[5] },
        Secret::<u8> { v: o[6] },
        Secret::<u8> { v: o[7] },
        Secret::<u8> { v: o[8] },
        Secret::<u8> { v: o[9] },
        Secret::<u8> { v: o[10] },
        Secret::<u8> { v: o[11] },
        Secret::<u8> { v: o[12] },
        Secret::<u8> { v: o[13] },
        Secret::<u8> { v: o[14] },
        Secret::<u8> { v: o[15] },
    ];
}

/// One AES encryption round (x86-64 `AESENC`).
@trusted
@constant_time
@arch(x86_64)
@target_feature([cpu::Feature::Aesni])
pub fn aesenc(s: [Secret<u8>; 16], rk: [Secret<u8>; 16]) [Secret<u8>; 16]
    ensures |r| bytes16(r) == aes_enc_round(bytes16(s), bytes16(rk))
{
    let sw = raw16(s);
    let rkw = raw16(rk);
    let mut o: [u8; 16] = [0; 16];
    unsafe immintrin::_mm_storeu_si128(
        ((&mut o) as *mut [u8; 16]) as *mut immintrin::__m128i_u,
        immintrin::_mm_aesenc_si128(
            unsafe immintrin::_mm_loadu_si128(((&sw) as *const [u8; 16]) as *const immintrin::__m128i_u),
            unsafe immintrin::_mm_loadu_si128(((&rkw) as *const [u8; 16]) as *const immintrin::__m128i_u),
        ),
    );
    return sec16(o);
}

/// The final AES encryption round (x86-64 `AESENCLAST`).
@trusted
@constant_time
@arch(x86_64)
@target_feature([cpu::Feature::Aesni])
pub fn aesenclast(s: [Secret<u8>; 16], rk: [Secret<u8>; 16]) [Secret<u8>; 16]
    ensures |r| bytes16(r) == aes_enc_last(bytes16(s), bytes16(rk))
{
    let sw = raw16(s);
    let rkw = raw16(rk);
    let mut o: [u8; 16] = [0; 16];
    unsafe immintrin::_mm_storeu_si128(
        ((&mut o) as *mut [u8; 16]) as *mut immintrin::__m128i_u,
        immintrin::_mm_aesenclast_si128(
            unsafe immintrin::_mm_loadu_si128(((&sw) as *const [u8; 16]) as *const immintrin::__m128i_u),
            unsafe immintrin::_mm_loadu_si128(((&rkw) as *const [u8; 16]) as *const immintrin::__m128i_u),
        ),
    );
    return sec16(o);
}

/// One AES Equivalent Inverse Cipher round (x86-64 `AESDEC`).
@trusted
@constant_time
@arch(x86_64)
@target_feature([cpu::Feature::Aesni])
pub fn aesdec(s: [Secret<u8>; 16], rk: [Secret<u8>; 16]) [Secret<u8>; 16]
    ensures |r| bytes16(r) == aes_dec_round(bytes16(s), bytes16(rk))
{
    let sw = raw16(s);
    let rkw = raw16(rk);
    let mut o: [u8; 16] = [0; 16];
    unsafe immintrin::_mm_storeu_si128(
        ((&mut o) as *mut [u8; 16]) as *mut immintrin::__m128i_u,
        immintrin::_mm_aesdec_si128(
            unsafe immintrin::_mm_loadu_si128(((&sw) as *const [u8; 16]) as *const immintrin::__m128i_u),
            unsafe immintrin::_mm_loadu_si128(((&rkw) as *const [u8; 16]) as *const immintrin::__m128i_u),
        ),
    );
    return sec16(o);
}

/// The final AES Equivalent Inverse Cipher round (x86-64 `AESDECLAST`).
@trusted
@constant_time
@arch(x86_64)
@target_feature([cpu::Feature::Aesni])
pub fn aesdeclast(s: [Secret<u8>; 16], rk: [Secret<u8>; 16]) [Secret<u8>; 16]
    ensures |r| bytes16(r) == aes_dec_last(bytes16(s), bytes16(rk))
{
    let sw = raw16(s);
    let rkw = raw16(rk);
    let mut o: [u8; 16] = [0; 16];
    unsafe immintrin::_mm_storeu_si128(
        ((&mut o) as *mut [u8; 16]) as *mut immintrin::__m128i_u,
        immintrin::_mm_aesdeclast_si128(
            unsafe immintrin::_mm_loadu_si128(((&sw) as *const [u8; 16]) as *const immintrin::__m128i_u),
            unsafe immintrin::_mm_loadu_si128(((&rkw) as *const [u8; 16]) as *const immintrin::__m128i_u),
        ),
    );
    return sec16(o);
}

/// `InvMixColumns` on a round key (x86-64 `AESIMC`).
@trusted
@constant_time
@arch(x86_64)
@target_feature([cpu::Feature::Aesni])
pub fn aesimc_x64(rk: [Secret<u8>; 16]) [Secret<u8>; 16]
    ensures |r| bytes16(r) == aes_inv_mix_columns(bytes16(rk))
{
    let rkw = raw16(rk);
    let mut o: [u8; 16] = [0; 16];
    unsafe immintrin::_mm_storeu_si128(
        ((&mut o) as *mut [u8; 16]) as *mut immintrin::__m128i_u,
        immintrin::_mm_aesimc_si128(
            unsafe immintrin::_mm_loadu_si128(((&rkw) as *const [u8; 16]) as *const immintrin::__m128i_u),
        ),
    );
    return sec16(o);
}

/// Arm `AESE` (`AddRoundKey`, `ShiftRows`, `SubBytes`).
@trusted
@constant_time
@arch(aarch64)
@target_feature([cpu::Feature::Aes])
pub fn aese(s: [Secret<u8>; 16], rk: [Secret<u8>; 16]) [Secret<u8>; 16]
    ensures |r| bytes16(r) == arm_aese(bytes16(s), bytes16(rk))
{
    let sw = raw16(s);
    let rkw = raw16(rk);
    let mut o: [u8; 16] = [0; 16];
    unsafe arm_neon::vst1q_u8(&mut o[0], arm_neon::vaeseq_u8(arm_neon::vld1q_u8(&sw[0]), arm_neon::vld1q_u8(&rkw[0])));
    return sec16(o);
}

/// Arm `AESMC` (`MixColumns`).
@trusted
@constant_time
@arch(aarch64)
@target_feature([cpu::Feature::Aes])
pub fn aesmc(s: [Secret<u8>; 16]) [Secret<u8>; 16]
    ensures |r| bytes16(r) == aes_mix_columns(bytes16(s))
{
    let sw = raw16(s);
    let mut o: [u8; 16] = [0; 16];
    unsafe arm_neon::vst1q_u8(&mut o[0], arm_neon::vaesmcq_u8(arm_neon::vld1q_u8(&sw[0])));
    return sec16(o);
}

/// Arm `AESD` (`AddRoundKey`, `InvShiftRows`, `InvSubBytes`).
@trusted
@constant_time
@arch(aarch64)
@target_feature([cpu::Feature::Aes])
pub fn aesd(s: [Secret<u8>; 16], rk: [Secret<u8>; 16]) [Secret<u8>; 16]
    ensures |r| bytes16(r) == arm_aesd(bytes16(s), bytes16(rk))
{
    let sw = raw16(s);
    let rkw = raw16(rk);
    let mut o: [u8; 16] = [0; 16];
    unsafe arm_neon::vst1q_u8(&mut o[0], arm_neon::vaesdq_u8(arm_neon::vld1q_u8(&sw[0]), arm_neon::vld1q_u8(&rkw[0])));
    return sec16(o);
}

/// Arm `AESIMC` (`InvMixColumns`).
@trusted
@constant_time
@arch(aarch64)
@target_feature([cpu::Feature::Aes])
pub fn aesimc_a64(rk: [Secret<u8>; 16]) [Secret<u8>; 16]
    ensures |r| bytes16(r) == aes_inv_mix_columns(bytes16(rk))
{
    let rkw = raw16(rk);
    let mut o: [u8; 16] = [0; 16];
    unsafe arm_neon::vst1q_u8(&mut o[0], arm_neon::vaesimcq_u8(arm_neon::vld1q_u8(&rkw[0])));
    return sec16(o);
}

// Big-endian u64 from raw `[u8; 16]` at offset `o` (0 or 8).
@always_inline
@constant_time
@arch(x86_64 | aarch64)
fn load_be64(b: [u8; 16], o: usize) u64
    requires o <= 8
{
    return b[o] as u64 << 56 | b[o + 1] as u64 << 48 | b[o + 2] as u64 << 40 | b[o + 3] as u64 << 32 | b[o + 4] as u64 << 24 | b[o + 5] as u64 << 16 | b[o + 6] as u64 << 8 | b[o + 7] as u64;
}

// Reflected 256-bit product `(p3, p2, p1, p0)` reduced modulo `x^128 + x^7 + x^2 + x + 1` (Gueron-Kounavis).
@always_inline
@constant_time
@arch(x86_64 | aarch64)
fn ghash_reduce(p3: u64, p2: u64, p1: u64, p0: u64) [Secret<u8>; 16] {
    // Shift the 255-bit reflected product left by 1 bit to align `x^0` at bit 255.
    let mut q3 = p3 << 1 | p2 >> 63;
    let mut q2 = p2 << 1 | p1 >> 63;
    let mut q1 = p1 << 1 | p0 >> 63;
    let q0 = p0 << 1;
    // Fold `q0` (x^192..x^255) into `q1` and `q2`, then `q1` (x^128..x^191) into `q2` and `q3`.
    q1 ^= q0 << 63 ^ q0 << 62 ^ q0 << 57;
    q2 ^= q0 ^ q0 >> 1 ^ q0 >> 2 ^ q0 >> 7;
    q2 ^= q1 << 63 ^ q1 << 62 ^ q1 << 57;
    q3 ^= q1 ^ q1 >> 1 ^ q1 >> 2 ^ q1 >> 7;
    return sec16(
        [
            (q3 >> 56) as u8,
            (q3 >> 48) as u8,
            (q3 >> 40) as u8,
            (q3 >> 32) as u8,
            (q3 >> 24) as u8,
            (q3 >> 16) as u8,
            (q3 >> 8) as u8,
            q3 as u8,
            (q2 >> 56) as u8,
            (q2 >> 48) as u8,
            (q2 >> 40) as u8,
            (q2 >> 32) as u8,
            (q2 >> 24) as u8,
            (q2 >> 16) as u8,
            (q2 >> 8) as u8,
            q2 as u8,
        ],
    );
}

/// GCM GF(2^128) multiply using x86-64 `PCLMULQDQ` (`x86-64-v2+` and above).
@trusted
@constant_time
@arch(x86_64)
@target_feature([cpu::Feature::Pclmulqdq])
pub fn ghash_mul_x64(x: [Secret<u8>; 16], y: [Secret<u8>; 16]) [Secret<u8>; 16]
    ensures |r| bytes16(r) == ghash_mul_spec(bytes16(x), bytes16(y))
{
    let xb = raw16(x);
    let yb = raw16(y);
    let aw: [u64; 2] = [load_be64(xb, 8), load_be64(xb, 0)];
    let bw: [u64; 2] = [load_be64(yb, 8), load_be64(yb, 0)];
    let va = unsafe immintrin::_mm_loadu_si128(((&aw) as *const [u64; 2]) as *const immintrin::__m128i_u);
    let vb = unsafe immintrin::_mm_loadu_si128(((&bw) as *const [u64; 2]) as *const immintrin::__m128i_u);
    let mut m00: [u64; 2] = [0; 2];
    let mut m01: [u64; 2] = [0; 2];
    let mut m10: [u64; 2] = [0; 2];
    let mut m11: [u64; 2] = [0; 2];
    unsafe immintrin::_mm_storeu_si128(
        ((&mut m00) as *mut [u64; 2]) as *mut immintrin::__m128i_u,
        immintrin::_mm_clmulepi64_si128(va, vb, 0x00),
    );
    unsafe immintrin::_mm_storeu_si128(
        ((&mut m01) as *mut [u64; 2]) as *mut immintrin::__m128i_u,
        immintrin::_mm_clmulepi64_si128(va, vb, 0x01),
    );
    unsafe immintrin::_mm_storeu_si128(
        ((&mut m10) as *mut [u64; 2]) as *mut immintrin::__m128i_u,
        immintrin::_mm_clmulepi64_si128(va, vb, 0x10),
    );
    unsafe immintrin::_mm_storeu_si128(
        ((&mut m11) as *mut [u64; 2]) as *mut immintrin::__m128i_u,
        immintrin::_mm_clmulepi64_si128(va, vb, 0x11),
    );
    let mid0 = m01[0] ^ m10[0];
    let mid1 = m01[1] ^ m10[1];
    return ghash_reduce(m11[1], m11[0] ^ mid1, m00[1] ^ mid0, m00[0]);
}

/// GCM GF(2^128) multiply using arm64 `PMULL` (FEAT_PMULL).
@trusted
@constant_time
@arch(aarch64)
@target_feature([cpu::Feature::Pmull])
pub fn ghash_mul_a64(x: [Secret<u8>; 16], y: [Secret<u8>; 16]) [Secret<u8>; 16]
    ensures |r| bytes16(r) == ghash_mul_spec(bytes16(x), bytes16(y))
{
    let xb = raw16(x);
    let yb = raw16(y);
    let a0 = load_be64(xb, 8);
    let a1 = load_be64(xb, 0);
    let b0 = load_be64(yb, 8);
    let b1 = load_be64(yb, 0);
    let m00 = arm_neon::vmull_p64(a0, b0);
    let m01 = arm_neon::vmull_p64(a0, b1);
    let m10 = arm_neon::vmull_p64(a1, b0);
    let m11 = arm_neon::vmull_p64(a1, b1);
    let mid = m01 ^ m10;
    let p0 = m00 as u64;
    let p1 = (m00 >> 64) as u64 ^ mid as u64;
    let p2 = m11 as u64 ^ (mid >> 64) as u64;
    let p3 = (m11 >> 64) as u64;
    return ghash_reduce(p3, p2, p1, p0);
}

// `d | (x ^ y)`: `d` where `x` equals `y`; 0 only where `x` equals `y`.
@constant_time
pub(package) const fn differ_u8(d: Secret<u8>, x: Secret<u8>, y: Secret<u8>) Secret<u8>
    ensures |o| o.value() >= d.value()
    ensures |o| o.value() == 0 ==> x.value() == y.value()
    ensures |o| x.value() == y.value() ==> o.value() == d.value()
{
    return d | x ^ y;
}

/// Constant-time equality on 16-byte authentication tags.
@constant_time
pub(package) fn tags_equal_ct(a: [Secret<u8>; 16], b: [Secret<u8>; 16]) Secret<bool>
    ensures |e| e.value() == (bytes16(a) == bytes16(b))
{
    let d0 = Secret::new(0u8);
    let d1 = differ_u8(d0, a[0], b[0]);
    let d2 = differ_u8(d1, a[1], b[1]);
    let d3 = differ_u8(d2, a[2], b[2]);
    let d4 = differ_u8(d3, a[3], b[3]);
    let d5 = differ_u8(d4, a[4], b[4]);
    let d6 = differ_u8(d5, a[5], b[5]);
    let d7 = differ_u8(d6, a[6], b[6]);
    let d8 = differ_u8(d7, a[7], b[7]);
    let d9 = differ_u8(d8, a[8], b[8]);
    let d10 = differ_u8(d9, a[9], b[9]);
    let d11 = differ_u8(d10, a[10], b[10]);
    let d12 = differ_u8(d11, a[11], b[11]);
    let d13 = differ_u8(d12, a[12], b[12]);
    let d14 = differ_u8(d13, a[13], b[13]);
    let d15 = differ_u8(d14, a[14], b[14]);
    let d16 = differ_u8(d15, a[15], b[15]);
    return d16.eq(Secret::new(0u8));
}
