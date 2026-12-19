// Native code generation against clang -O2: each kernel as Super-C compiles it and as clang compiles its C
// form (kernels.c, archived by lib.sh into build/codegen/<arch>/libcodegen.a: run `sh bench/codegen/lib.sh`
// first), timed on the same inputs in one binary. A row gives the median ns per call of each side, their
// ratio and each side's spread (p95 - min); a kernel whose two sides give different results fails the run.
// Inputs come in two modes: `fixed` (one value, predictable branches) and `random` (uniform values). lib.sh
// builds no wasm32 library, so every item is gated to the other targets.
import stdio;
import std::testing::bench as bench;
import std::iter as iter;

@arch(!wasm32)
const CALLS: usize = 4096; // kernel calls per round
@arch(!wasm32)
const ROUNDS: i32 = 30;

@arch(aarch64)
@link("-Lbuild/codegen/aarch64 -lcodegen")
extern "C" {
    fn c_r_sum(n: u32) u32;
    fn c_r_fact(n: u64) u64;
    fn c_r_bits(x: u32) u32;
    fn c_r_pow(b: u64, e: u32) u64;
    fn c_r_fib(n: u32) u32;
    fn c_r_len(n: u32) u32;
    fn c_is_even(i: u32) bool;
    fn c_l_pop(x: u32) u32;
    fn c_l_log2(x: u32) u32;
    fn c_b_bswap(x: u32) u32;
    fn c_c_load32be(b: *const u8) u32;
    fn c_b_lower(c: u8) bool;
    fn c_b_pow2(x: u32) bool;
    fn c_f_and(x: u32, y: u32, z: u32) bool;
    fn c_f_or0(x: u32, y: u32) bool;
    fn c_r_even(n: u32) bool;
    fn c_s_max(a: i32, b: i32) i32;
    fn c_s_clamp(x: i32, lo: i32, hi: i32) i32;
    fn c_s_cmp3(a: i32, b: i32) i32;
    fn c_s_abs(x: i32) i32;
    fn c_s_cinc(a: u32, b: u32, c: u32) u32;
    fn c_s_divmod(a: u32, b: u32) u32;
    fn c_s_srem2(x: i32) bool;
    fn c_s_ctz(x: u32) u32;
    fn c_s_clz16(x: u16) u32;
    fn c_s_shm(x: u32, n: u32) u32;
    fn c_t_call(x: u32, a: u32) u32;
    fn c_o_ref(p: *const u32) u32;
    fn c_s_mulhi(a: u32, b: u32) u32;
    fn c_s_ispow2m(x: u64, a: u64) u64;
    fn c_p_min(a: f64, b: f64) f64;
    fn c_p_abs(x: f64) f64;
    fn c_p_clamp01(x: f32) f32;
    fn c_b_table(x: u32) u32;
    fn c_t_sparse(x: u32) u32;
    fn c_t_jump(x: u32, a: u32) u32;
    fn c_f_space(c: u8) bool;
    fn c_f_class(c: u8) u8;
    fn c_b_bfi(x: u32, v: u32) u32;
    fn c_b_andn(x: u64, y: u64) u64;
    fn c_b_sbfx(x: u32) i32;
    fn c_f_hash(s: *const u8, n: usize) u32;
    fn c_m_count(s: *const u8, n: usize, c: u8) usize;
    fn c_s_eq(s: *const u8, n: usize) bool;
    fn c_s_starts(s: *const u8, n: usize) bool;
    fn c_n_pow(x: u32) u32;
    fn c_q_slsum(s: *const u32, n: usize, acc: u32) u32;
    fn c_h_box(x: u32) u32;
    fn c_i_fold(s: *const u32, n: usize) u32;
    fn c_i_mapsum(s: *const u32, n: usize) u32;
    fn c_i_filter(s: *const u32, n: usize) usize;
    fn c_i_zip(a: *const u32, na: usize, b: *const u32, nb: usize) u32;
    fn c_i_any(s: *const u32, n: usize, c: u32) bool;
    fn c_i_max(s: *const u32, n: usize) u32;
    fn c_f_min(s: *mut f32, n: usize, k: f32);
    fn c_w_fmaxr(s: *const f32, n: usize) f32;
    fn c_m_u8sum(s: *const u8, n: usize) u32;
    fn c_x_aosw(v: *mut V3, n: usize, d: f32);
    fn c_z_fold(s: *const u32, n: usize) u32;
    fn c_w_condsum(s: *const i32, n: usize) i32;
    fn c_w_cmpcount(a: *const u32, b: *const u32, n: usize) usize;
    fn c_w_sad(a: *const u8, b: *const u8, n: usize) u32;
    fn c_w_sat(s: *mut u8, n: usize, k: u8);
    fn c_i_mac128(s: *const u64, n: usize, k: u64) u128;
}

@arch(x86_64)
@link("-Lbuild/codegen/x86_64 -lcodegen")
extern "C" {
    fn c_r_sum(n: u32) u32;
    fn c_r_fact(n: u64) u64;
    fn c_r_bits(x: u32) u32;
    fn c_r_pow(b: u64, e: u32) u64;
    fn c_r_fib(n: u32) u32;
    fn c_r_len(n: u32) u32;
    fn c_is_even(i: u32) bool;
    fn c_l_pop(x: u32) u32;
    fn c_l_log2(x: u32) u32;
    fn c_b_bswap(x: u32) u32;
    fn c_c_load32be(b: *const u8) u32;
    fn c_b_lower(c: u8) bool;
    fn c_b_pow2(x: u32) bool;
    fn c_f_and(x: u32, y: u32, z: u32) bool;
    fn c_f_or0(x: u32, y: u32) bool;
    fn c_r_even(n: u32) bool;
    fn c_s_max(a: i32, b: i32) i32;
    fn c_s_clamp(x: i32, lo: i32, hi: i32) i32;
    fn c_s_cmp3(a: i32, b: i32) i32;
    fn c_s_abs(x: i32) i32;
    fn c_s_cinc(a: u32, b: u32, c: u32) u32;
    fn c_s_divmod(a: u32, b: u32) u32;
    fn c_s_srem2(x: i32) bool;
    fn c_s_ctz(x: u32) u32;
    fn c_s_clz16(x: u16) u32;
    fn c_s_shm(x: u32, n: u32) u32;
    fn c_t_call(x: u32, a: u32) u32;
    fn c_o_ref(p: *const u32) u32;
    fn c_s_mulhi(a: u32, b: u32) u32;
    fn c_s_ispow2m(x: u64, a: u64) u64;
    fn c_p_min(a: f64, b: f64) f64;
    fn c_p_abs(x: f64) f64;
    fn c_p_clamp01(x: f32) f32;
    fn c_b_table(x: u32) u32;
    fn c_t_sparse(x: u32) u32;
    fn c_t_jump(x: u32, a: u32) u32;
    fn c_f_space(c: u8) bool;
    fn c_f_class(c: u8) u8;
    fn c_b_bfi(x: u32, v: u32) u32;
    fn c_b_andn(x: u64, y: u64) u64;
    fn c_b_sbfx(x: u32) i32;
    fn c_f_hash(s: *const u8, n: usize) u32;
    fn c_m_count(s: *const u8, n: usize, c: u8) usize;
    fn c_s_eq(s: *const u8, n: usize) bool;
    fn c_s_starts(s: *const u8, n: usize) bool;
    fn c_n_pow(x: u32) u32;
    fn c_q_slsum(s: *const u32, n: usize, acc: u32) u32;
    fn c_h_box(x: u32) u32;
    fn c_i_fold(s: *const u32, n: usize) u32;
    fn c_i_mapsum(s: *const u32, n: usize) u32;
    fn c_i_filter(s: *const u32, n: usize) usize;
    fn c_i_zip(a: *const u32, na: usize, b: *const u32, nb: usize) u32;
    fn c_i_any(s: *const u32, n: usize, c: u32) bool;
    fn c_i_max(s: *const u32, n: usize) u32;
    fn c_f_min(s: *mut f32, n: usize, k: f32);
    fn c_w_fmaxr(s: *const f32, n: usize) f32;
    fn c_m_u8sum(s: *const u8, n: usize) u32;
    fn c_x_aosw(v: *mut V3, n: usize, d: f32);
    fn c_z_fold(s: *const u32, n: usize) u32;
    fn c_w_condsum(s: *const i32, n: usize) i32;
    fn c_w_cmpcount(a: *const u32, b: *const u32, n: usize) usize;
    fn c_w_sad(a: *const u8, b: *const u8, n: usize) u32;
    fn c_w_sat(s: *mut u8, n: usize, k: u8);
    fn c_i_mac128(s: *const u64, n: usize, k: u64) u128;
}

// Recursion whose result an associative operation combines with the recursive call.
@arch(!wasm32)
@noinline
fn r_sum(n: u32) u32 {
    if n == 0 {
        return 0;
    }
    return n + r_sum(n - 1);
}

@arch(!wasm32)
@noinline
fn r_fact(n: u64) u64 {
    if n == 0 {
        return 1;
    }
    return n.wrapping_mul(r_fact(n - 1));
}

@arch(!wasm32)
@noinline
fn r_bits(x: u32) u32 {
    if x == 0 {
        return 0;
    }
    return (x & 1) + r_bits(x >> 1);
}

@arch(!wasm32)
@noinline
fn r_pow(b: u64, e: u32) u64 {
    if e == 0 {
        return 1;
    }
    return b.wrapping_mul(r_pow(b, e - 1));
}

@arch(!wasm32)
@noinline
fn r_fib(n: u32) u32 {
    if n < 2 {
        return n;
    }
    return r_fib(n - 1) + r_fib(n - 2);
}

@arch(!wasm32)
@noinline
fn r_len(n: u32) u32 {
    if n == 0 {
        return 0;
    }
    return 1 + r_len(n - 1);
}

@arch(!wasm32)
@noinline
fn is_even(i: u32) bool {
    if i == 0 {
        return true;
    }
    return !is_even(i - 1);
}

// Bit counts as loops.
@arch(!wasm32)
@noinline
fn l_pop(x0: u32) u32 {
    let mut x = x0;
    let mut c: u32 = 0;
    while x != 0 {
        x &= x - 1;
        c += 1;
    }
    return c;
}

@arch(!wasm32)
@noinline
fn l_log2(x0: u32) u32 {
    let mut x = x0;
    let mut c: u32 = 0;
    while x != 0 {
        x >>= 1;
        c += 1;
    }
    return c;
}

// Byte swaps.
@arch(!wasm32)
@noinline
fn b_bswap(x: u32) u32 {
    return x >> 24 | x >> 8 & 0xff00 | x << 8 & 0xff0000 | x << 24;
}

@arch(!wasm32)
@noinline
fn c_load32be(b: &[u8; 4]) u32 {
    return b[0] as u32 << 24 | b[1] as u32 << 16 | b[2] as u32 << 8 | b[3] as u32;
}

// `&&` and `||` of comparisons.
@arch(!wasm32)
@noinline
fn b_lower(c: u8) bool {
    return c >= 97 && c <= 122;
}

@arch(!wasm32)
@noinline
fn b_pow2(x: u32) bool {
    return x != 0 && (x & x - 1) == 0;
}

@arch(!wasm32)
@noinline
fn f_and(x: u32, y: u32, z: u32) bool {
    return x == 3 && y < 9 && z != 0;
}

@arch(!wasm32)
@noinline
fn f_or0(x: u32, y: u32) bool {
    return x == 0 || y == 0;
}

// Switches, ranges and sets of constants.
@arch(!wasm32)
@noinline
fn b_table(x: u32) u32 {
    return switch x {
        0 => 10,
        1 => 33,
        2 => 7,
        3 => 99,
        4 => 5,
        _ => 0,
    };
}

@arch(!wasm32)
@noinline
fn t_sparse(x: u32) u32 {
    return switch x {
        1 => 3,
        10 => 9,
        100 => 4,
        1000 => 8,
        5000 => 1,
        9000 => 7,
        20000 => 2,
        77777 => 6,
        _ => 0,
    };
}

@arch(!wasm32)
@noinline
fn t_jump(x: u32, a: u32) u32 {
    return switch x {
        0 => a.wrapping_add(1),
        1 => a.wrapping_mul(3),
        2 => a ^ 7,
        3 => a << 2,
        4 => a.wrapping_sub(9),
        5 => a / 3,
        6 => a | 64,
        7 => a & 5,
        _ => 0,
    };
}

@arch(!wasm32)
@noinline
fn f_space(c: u8) bool {
    return c == 32 || c == 9 || c == 10 || c == 13;
}

@arch(!wasm32)
@noinline
fn f_class(c: u8) u8 {
    return switch c {
        97..=122 => 1,
        65..=90 => 1,
        48..=57 => 2,
        32 | 9 | 10 => 3,
        _ => 0,
    };
}

// Bit fields and inverted operands.
@arch(!wasm32)
@noinline
fn b_bfi(x: u32, v: u32) u32 {
    return x & 0xffff00ff | (v & 0xff) << 8;
}

@arch(!wasm32)
@noinline
fn b_andn(x: u64, y: u64) u64 {
    return ~x & y;
}

@arch(!wasm32)
@noinline
fn b_sbfx(x: u32) i32 {
    return (x << 20) as i32 >> 24;
}

// Loops over bytes, a serial recurrence and a count of matches.
@arch(!wasm32)
@noinline
fn f_hash(s: []u8) u32 {
    let mut h: u32 = 2166136261;
    for k in 0..s.len() {
        h = (h ^ s[k] as u32).wrapping_mul(16777619);
    }
    return h;
}

@arch(!wasm32)
@noinline
fn m_count(s: []u8, c: u8) usize {
    let mut n: usize = 0;
    for k in 0..s.len() {
        if s[k] == c {
            n += 1;
        }
    }
    return n;
}

// Iterator pipelines over slices: a sum, a sum of products by a constant, a count of matches, a dot
// product of two zipped slices, a search that stops at the first match and a maximum.
@arch(!wasm32)
@noinline
fn i_fold(s: []u32) u32 {
    return iter::fold(s.iter(), 0u32, |a: u32, x: &u32| a.wrapping_add(*x));
}

@arch(!wasm32)
@noinline
fn i_mapsum(s: []u32) u32 {
    return iter::fold(iter::map(s.iter(), |x: &u32| x.wrapping_mul(2)), 0u32, |a: u32, x: u32| a.wrapping_add(x));
}

@arch(!wasm32)
@noinline
fn i_filter(s: []u32) usize {
    return iter::count(iter::filter(s.iter(), |x: &&u32| **x > 0x80000000));
}

@arch(!wasm32)
@noinline
fn i_zip(a: []u32, b: []u32) u32 {
    return iter::fold(
        iter::zip(a.iter(), b.iter()),
        0u32,
        |t: u32, p: (&u32, &u32)| t.wrapping_add(p.0.wrapping_mul(*p.1)),
    );
}

@arch(!wasm32)
@noinline
fn i_any(s: []u32, c: u32) bool {
    return iter::any(s.iter(), |x: &&u32| **x == c);
}

@arch(!wasm32)
@noinline
fn i_max(s: []u32) u32 {
    return iter::max(iter::copied(s.iter())).unwrap_or(0);
}

// Compares with constant strings, a constant power, a tail recursion over a slice, a box nothing keeps.
@arch(!wasm32)
@noinline
fn s_eq(s: str) bool {
    return s == "hello";
}

@arch(!wasm32)
@noinline
fn s_starts(s: str) bool {
    return s.starts_with("http");
}

@arch(!wasm32)
@noinline
fn n_pow(x: u32) u32 {
    return x.wrapping_pow(5);
}

@arch(!wasm32)
@noinline
fn q_slsum(s: []u32, acc: u32) u32 {
    if s.len() == 0 {
        return acc;
    }
    return q_slsum(s[1..s.len()], acc.wrapping_add(s[0]));
}

@arch(!wasm32)
@noinline
fn h_box(x: u32) u32 {
    let b = Box::new(x);
    return *b + 1;
}

// Callee-saved registers around sibling calls.
@arch(!wasm32)
@noinline
fn r_even(n: u32) bool {
    if n == 0 {
        return true;
    }
    return r_odd(n - 1);
}

@arch(!wasm32)
@noinline
fn r_odd(n: u32) bool {
    if n == 0 {
        return false;
    }
    return r_even(n - 1);
}

// Return diamonds.
@arch(!wasm32)
@noinline
fn s_max(a: i32, b: i32) i32 {
    if a > b {
        return a;
    }
    return b;
}

@arch(!wasm32)
@noinline
fn s_clamp(x: i32, lo: i32, hi: i32) i32 {
    if x < lo {
        return lo;
    }
    if x > hi {
        return hi;
    }
    return x;
}

@arch(!wasm32)
@noinline
fn s_cmp3(a: i32, b: i32) i32 {
    if a < b {
        return -1;
    }
    if a > b {
        return 1;
    }
    return 0;
}

// Arithmetic idioms.
@arch(!wasm32)
@noinline
fn s_abs(x: i32) i32 {
    return if x < 0 {
        -x
    } else {
        x
    };
}

@arch(!wasm32)
@noinline
fn s_cinc(a: u32, b: u32, c: u32) u32 {
    return if a > b {
        c + 1
    } else {
        c
    };
}

@arch(!wasm32)
@noinline
fn s_divmod(a: u32, b: u32) u32 {
    return a / b + a % b;
}

@arch(!wasm32)
@noinline
fn s_srem2(x: i32) bool {
    return x % 2 == 1;
}

@arch(!wasm32)
@noinline
fn s_ctz(x: u32) u32 {
    return x.trailing_zeros() as u32;
}

@arch(!wasm32)
@noinline
fn s_clz16(x: u16) u32 {
    return x.leading_zeros() as u32;
}

@arch(!wasm32)
@noinline
fn s_mulhi(a: u32, b: u32) u32 {
    return (a as u64 * b as u64 >> 32) as u32;
}

@arch(!wasm32)
@noinline
fn s_ispow2m(x: u64, a: u64) u64 {
    return x % 64 + a / 8;
}

@arch(!wasm32)
@noinline
fn s_shm(x: u32, n: u32) u32 {
    return x << (n & 31);
}

// Arms that return a call.
@arch(!wasm32)
@noinline
fn t_f0(a: u32) u32 {
    return a.wrapping_mul(3).wrapping_add(1);
}

@arch(!wasm32)
@noinline
fn t_f1(a: u32) u32 {
    return a ^ 0x55;
}

@arch(!wasm32)
@noinline
fn t_f2(a: u32) u32 {
    return a << 2;
}

@arch(!wasm32)
@noinline
fn t_call(x: u32, a: u32) u32 {
    return switch x {
        0 => t_f0(a),
        1 => t_f1(a),
        2 => t_f2(a),
        _ => a,
    };
}

@arch(!wasm32)
@noinline
fn o_ref(p: Option<&u32>) u32 {
    return switch p {
        Some(r) => *r,
        None => 0,
    };
}

// Float return diamonds.
@arch(!wasm32)
@noinline
fn p_min(a: f64, b: f64) f64 {
    if a < b {
        return a;
    }
    return b;
}

@arch(!wasm32)
@noinline
fn p_abs(x: f64) f64 {
    if x < 0.0 {
        return -x;
    }
    return x;
}

@arch(!wasm32)
@noinline
fn p_clamp01(x: f32) f32 {
    if x < 0.0 {
        return 0.0;
    }
    if x > 1.0 {
        return 1.0;
    }
    return x;
}

// Vector loops (`codegen_vectors`).

@arch(!wasm32)
@ordered
struct V3 {
    pub x: f32,
    pub y: f32,
    pub z: f32,
}

@arch(!wasm32)
@noinline
fn f_min(s: []mut f32, k: f32) {
    for i in 0..s.len() {
        s[i] = s[i].min(k);
    }
}

@arch(!wasm32)
@noinline
fn w_fmaxr(s: []f32) f32 {
    let mut m: f32 = 0.0;
    for i in 0..s.len() {
        m = m.max(s[i]);
    }
    return m;
}

@arch(!wasm32)
@noinline
fn m_u8sum(s: []u8) u32 {
    let mut t: u32 = 0;
    for k in 0..s.len() {
        t += s[k];
    }
    return t;
}

@arch(!wasm32)
@noinline
fn x_aosw(v: []mut V3, d: f32) {
    for k in 0..v.len() {
        v[k].x += d;
        v[k].y += d;
        v[k].z += d;
    }
}

@arch(!wasm32)
@noinline
fn z_fold(s: []u32) u32 {
    return iter::fold(s.iter(), 0u32, |a: u32, x: &u32| a.wrapping_add(*x));
}

@arch(!wasm32)
@noinline
fn w_condsum(s: []i32) i32 {
    let mut t: i32 = 0;
    for i in 0..s.len() {
        if s[i] > 0 {
            t = t.wrapping_add(s[i]);
        }
    }
    return t;
}

@arch(!wasm32)
@noinline
fn w_cmpcount(a: []u32, b: []u32) usize {
    let mut n: usize = 0;
    for i in 0..a.len() {
        if a[i] == b[i] {
            n += 1;
        }
    }
    return n;
}

@arch(!wasm32)
@noinline
fn w_sad(a: []u8, b: []u8) u32 {
    let mut t: u32 = 0;
    for i in 0..a.len() {
        let x = a[i] as i32 - b[i] as i32;
        t += if x < 0 {
            -x
        } else {
            x
        } as u32;
    }
    return t;
}

@arch(!wasm32)
@noinline
fn w_sat(s: []mut u8, k: u8) {
    for i in 0..s.len() {
        let v = s[i] as u16 + k as u16;
        s[i] = if v > 255 {
            255
        } else {
            v as u8
        };
    }
}

@arch(!wasm32)
@noinline
fn i_mac128(s: []u64, k: u64) u128 {
    let mut t: u128 = 0;
    for i in 0..s.len() {
        t += s[i] as u128 * k;
    }
    return t;
}

// `CALLS` inputs below `max`: all `max - 1` (`fixed`), or uniform (`random`, a fixed seed).
@arch(!wasm32)
fn inputs(max: u32, random: bool) Vector<u32> {
    let mut v = Vector::<u32>::with_capacity(CALLS);
    let mut s: u64 = 0x9E3779B97F4A7C15;
    for _ in 0..CALLS {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        v.push(
            if random {
                (s % max as u64) as u32
            } else {
                max - 1
            },
        );
    }
    return v;
}

// The median and spread (p95 - min) of one call of `f` over `xs`, in ns, and the sum of its results.
@arch(!wasm32)
struct Stat {
    median: f64,
    spread: f64,
    sum: u64,
}

@arch(!wasm32)
fn time<F: fn(u32) u64>(xs: &Vector<u32>, f: F) Stat {
    let mut b = bench::Bencher::new("codegen kernel");
    b.set_diag_rounds(0);
    b.set_rounds(ROUNDS);
    let mut sum: u64 = 0;
    while b.running() {
        sum = 0;
        for i in 0..xs.len() {
            sum = sum.wrapping_add(f(xs[i]));
        }
        bench::black_box(sum);
    }
    let mut s = b.samples().clone();
    let sm = bench::summarize(&mut s);
    let n = xs.len() as f64;
    return Stat { median: sm.median * 1e9 / n, spread: (sm.p95 - sm.min) * 1e9 / n, sum: sum };
}

// About 200 ms of work, so the clock is up before the first row.
@arch(!wasm32)
fn warm() {
    bench::black_box(bench::burn((0.2e9 / bench::burn_ns_per_iter()) as i64));
}

// `time` with each call's input depending on the previous result (`x ^ (r & 1)`): the kernel's latency.
@arch(!wasm32)
fn chain<F: fn(u32) u64>(xs: &Vector<u32>, f: F) Stat {
    let mut b = bench::Bencher::new("codegen kernel");
    b.set_diag_rounds(0);
    b.set_rounds(ROUNDS);
    let mut sum: u64 = 0;
    while b.running() {
        sum = 0;
        let mut r: u64 = 0;
        for i in 0..xs.len() {
            r = f(xs[i] ^ (r & 1) as u32);
            sum = sum.wrapping_add(r);
        }
        bench::black_box(sum);
    }
    let mut s = b.samples().clone();
    let sm = bench::summarize(&mut s);
    let n = xs.len() as f64;
    return Stat { median: sm.median * 1e9 / n, spread: (sm.p95 - sm.min) * 1e9 / n, sum: sum };
}

// `time` of `f` over `xs`, or its `chain` when `latency`.
@arch(!wasm32)
fn measure<F: fn(u32) u64>(xs: &Vector<u32>, latency: bool, f: F) Stat {
    return if latency {
        chain(xs, f)
    } else {
        time(xs, f)
    };
}

// One row: kernel `name` on `xs` (`mode`), Super-C's `sc` against clang's `c`.
@arch(!wasm32)
fn row(name: str, mode: str, sc: Stat, c: Stat) {
    unsafe stdio::printf(
        "codegen %-10.*s %-6.*s  sc %9.2f ns (+%.2f)  c %9.2f ns (+%.2f)  sc/c %.3f\n".ptr() as *const char,
        name.len() as i32,
        name.ptr(),
        mode.len() as i32,
        mode.ptr(),
        sc.median,
        sc.spread,
        c.median,
        c.spread,
        sc.median / c.median,
    );
    // Each row reaches a pipe before the next kernel runs: a crash names the row after the last one.
    unsafe stdio::fflush(null);
    if sc.sum != c.sum {
        bench::fail(format("codegen {} {}: Super-C sums {}, clang {}", name, mode, sc.sum, c.sum).as_str());
    }
}

/// Accumulator recursion: the recursion kernels, each on depths below 64 (`r_fib`: below 20).
@arch(!wasm32)
@bench(log_results = false)
pub fn codegen_recursion(_b: &mut bench::Bencher) {
    warm();
    for m in 0..2 {
        let random = m == 1;
        let mode = if random {
            "random"
        } else {
            "fixed"
        };
        let xs = inputs(64, random);
        row("r_sum", mode, time(&xs, |x: u32| r_sum(x) as u64), time(&xs, |x: u32| (unsafe c_r_sum(x)) as u64));
        row("r_fact", mode, time(&xs, |x: u32| r_fact(x)), time(&xs, |x: u32| unsafe c_r_fact(x)));
        row(
            "r_bits",
            mode,
            time(&xs, |x: u32| r_bits(x * 0x9E3779B9) as u64),
            time(&xs, |x: u32| (unsafe c_r_bits(x * 0x9E3779B9)) as u64),
        );
        row("r_pow", mode, time(&xs, |x: u32| r_pow(3, x)), time(&xs, |x: u32| unsafe c_r_pow(3, x)));
        row("r_len", mode, time(&xs, |x: u32| r_len(x) as u64), time(&xs, |x: u32| (unsafe c_r_len(x)) as u64));
        row("is_even", mode, time(&xs, |x: u32| is_even(x) as u64), time(&xs, |x: u32| (unsafe c_is_even(x)) as u64));
        let fs = inputs(20, random);
        row("r_fib", mode, time(&fs, |x: u32| r_fib(x) as u64), time(&fs, |x: u32| (unsafe c_r_fib(x)) as u64));
    }
}

/// Bit-count loops: `l_pop` and `l_log2` on random words, and on one word of 16 set bits.
@arch(!wasm32)
@bench(log_results = false)
pub fn codegen_bits(_b: &mut bench::Bencher) {
    warm();
    for m in 0..2 {
        let random = m == 1;
        let mode = if random {
            "random"
        } else {
            "fixed"
        };
        let mut xs = inputs(0xFFFFFFFF, random);
        for i in 0..xs.len() {
            xs[i] = if random {
                xs[i].wrapping_mul(0x9E3779B9)
            } else {
                0x5A5A5A5A
            };
        }
        row("l_pop", mode, time(&xs, |x: u32| l_pop(x) as u64), time(&xs, |x: u32| (unsafe c_l_pop(x)) as u64));
        row("l_log2", mode, time(&xs, |x: u32| l_log2(x) as u64), time(&xs, |x: u32| (unsafe c_l_log2(x)) as u64));
    }
}

/// Byte swaps: `b_bswap` on words, `c_load32be` on the 4 bytes of each word.
@arch(!wasm32)
@bench(log_results = false)
pub fn codegen_bswap(_b: &mut bench::Bencher) {
    warm();
    for m in 0..2 {
        let random = m == 1;
        let mode = if random {
            "random"
        } else {
            "fixed"
        };
        let xs = inputs(0xFFFFFFFF, random);
        let mut by = Vector::<[u8; 4]>::with_capacity(xs.len());
        for i in 0..xs.len() {
            by.push(xs[i].to_le_bytes());
        }
        let ix = inputs(CALLS as u32, random);
        row("b_bswap", mode, time(&xs, |x: u32| b_bswap(x) as u64), time(&xs, |x: u32| (unsafe c_b_bswap(x)) as u64));
        row(
            "b_bswap",
            "chain",
            chain(&xs, |x: u32| b_bswap(x) as u64),
            chain(&xs, |x: u32| (unsafe c_b_bswap(x)) as u64),
        );
        row(
            "c_load32be",
            mode,
            time(&ix, |k: u32| c_load32be(&by[k as usize]) as u64),
            time(&ix, |k: u32| (unsafe c_c_load32be(((&by[k as usize]) as *const [u8; 4]) as *const u8)) as u64),
        );
    }
}

/// `&&` and `||` of comparisons: each kernel on bytes or words (`fixed`: all true; `random`), and as a
/// latency chain.
@arch(!wasm32)
@bench(log_results = false)
pub fn codegen_flags(_b: &mut bench::Bencher) {
    warm();
    for m in 0..2 {
        let random = m == 1;
        let mode = if random {
            "random"
        } else {
            "fixed"
        };
        let mut xs = inputs(0xFFFFFFFF, random);
        if !random {
            for i in 0..xs.len() {
                xs[i] = 0x08000863;
            }
        }
        row(
            "b_lower",
            mode,
            time(&xs, |x: u32| b_lower(x as u8) as u64),
            time(&xs, |x: u32| (unsafe c_b_lower(x as u8)) as u64),
        );
        row(
            "b_pow2",
            mode,
            time(&xs, |x: u32| b_pow2(x >> 24) as u64),
            time(&xs, |x: u32| (unsafe c_b_pow2(x >> 24)) as u64),
        );
        row(
            "f_and",
            mode,
            time(&xs, |x: u32| f_and(x & 3, x >> 8 & 15, x >> 16 & 1) as u64),
            time(&xs, |x: u32| (unsafe c_f_and(x & 3, x >> 8 & 15, x >> 16 & 1)) as u64),
        );
        row(
            "f_or0",
            mode,
            time(&xs, |x: u32| f_or0(x & 1, x >> 8 & 1) as u64),
            time(&xs, |x: u32| (unsafe c_f_or0(x & 1, x >> 8 & 1)) as u64),
        );
    }
    let xs = inputs(0xFFFFFFFF, true);
    row(
        "b_lower",
        "chain",
        chain(&xs, |x: u32| b_lower(x as u8) as u64),
        chain(&xs, |x: u32| (unsafe c_b_lower(x as u8)) as u64),
    );
    row(
        "f_and",
        "chain",
        chain(&xs, |x: u32| f_and(x & 3, x >> 8 & 15, x >> 16 & 1) as u64),
        chain(&xs, |x: u32| (unsafe c_f_and(x & 3, x >> 8 & 15, x >> 16 & 1)) as u64),
    );
}

/// Callee-saved registers in a body whose only call is a sibling one: `r_even` on depths below 64.
@arch(!wasm32)
@bench(log_results = false)
pub fn codegen_sibling(_b: &mut bench::Bencher) {
    warm();
    for m in 0..2 {
        let random = m == 1;
        let mode = if random {
            "random"
        } else {
            "fixed"
        };
        let xs = inputs(64, random);
        row("r_even", mode, time(&xs, |x: u32| r_even(x) as u64), time(&xs, |x: u32| (unsafe c_r_even(x)) as u64));
    }
}

/// Return diamonds: `s_max`, `s_clamp`, `s_cmp3` on words (`fixed`: one value, predictable;
/// `random`: unpredictable), and as latency chains.
@arch(!wasm32)
@bench(log_results = false)
pub fn codegen_select(_b: &mut bench::Bencher) {
    warm();
    for m in 0..3 {
        let random = m != 0;
        let mode = if m == 0 {
            "fixed"
        } else if m == 1 {
            "random"
        } else {
            "chain"
        };
        let xs = inputs(0xFFFFFFFF, random);
        if m < 2 {
            row(
                "s_max",
                mode,
                time(&xs, |x: u32| s_max(x as i32, (x << 7) as i32) as u64),
                time(&xs, |x: u32| (unsafe c_s_max(x as i32, (x << 7) as i32)) as u64),
            );
            row(
                "s_clamp",
                mode,
                time(&xs, |x: u32| s_clamp(x as i32, -1000000, 1000000) as u64),
                time(&xs, |x: u32| (unsafe c_s_clamp(x as i32, -1000000, 1000000)) as u64),
            );
            row(
                "s_cmp3",
                mode,
                time(&xs, |x: u32| s_cmp3(x as i32, (x << 7) as i32) as u64),
                time(&xs, |x: u32| (unsafe c_s_cmp3(x as i32, (x << 7) as i32)) as u64),
            );
        } else {
            row(
                "s_max",
                mode,
                chain(&xs, |x: u32| s_max(x as i32, (x << 7) as i32) as u64),
                chain(&xs, |x: u32| (unsafe c_s_max(x as i32, (x << 7) as i32)) as u64),
            );
            row(
                "s_clamp",
                mode,
                chain(&xs, |x: u32| s_clamp(x as i32, -1000000, 1000000) as u64),
                chain(&xs, |x: u32| (unsafe c_s_clamp(x as i32, -1000000, 1000000)) as u64),
            );
            row(
                "s_cmp3",
                mode,
                chain(&xs, |x: u32| s_cmp3(x as i32, (x << 7) as i32) as u64),
                chain(&xs, |x: u32| (unsafe c_s_cmp3(x as i32, (x << 7) as i32)) as u64),
            );
        }
    }
}

/// Arithmetic idioms: conditional negation and increment, quotient and remainder, a signed
/// remainder test, 32- and 16-bit bit counts, a masked shift, a widening product's high half, a shifted
/// operand; on unpredictable words and as latency chains.
@arch(!wasm32)
@bench(log_results = false)
pub fn codegen_arith(_b: &mut bench::Bencher) {
    warm();
    let xs = inputs(0xFFFFFFFF, true);
    for m in 0..2 {
        let mode = if m == 0 {
            "random"
        } else {
            "chain"
        };
        row(
            "s_abs",
            mode,
            measure(&xs, m == 1, |x: u32| s_abs(x as i32) as u64),
            measure(&xs, m == 1, |x: u32| (unsafe c_s_abs(x as i32)) as u64),
        );
        row(
            "s_cinc",
            mode,
            measure(&xs, m == 1, |x: u32| s_cinc(x, x << 3, x) as u64),
            measure(&xs, m == 1, |x: u32| (unsafe c_s_cinc(x, x << 3, x)) as u64),
        );
        row(
            "s_divmod",
            mode,
            measure(&xs, m == 1, |x: u32| s_divmod(x, x >> 20 | 1) as u64),
            measure(&xs, m == 1, |x: u32| (unsafe c_s_divmod(x, x >> 20 | 1)) as u64),
        );
        row(
            "s_srem2",
            mode,
            measure(&xs, m == 1, |x: u32| s_srem2(x as i32) as u64),
            measure(&xs, m == 1, |x: u32| (unsafe c_s_srem2(x as i32)) as u64),
        );
        row(
            "s_ctz",
            mode,
            measure(&xs, m == 1, |x: u32| s_ctz(x >> (x & 31)) as u64),
            measure(&xs, m == 1, |x: u32| (unsafe c_s_ctz(x >> (x & 31))) as u64),
        );
        row(
            "s_clz16",
            mode,
            measure(&xs, m == 1, |x: u32| s_clz16(x as u16) as u64),
            measure(&xs, m == 1, |x: u32| (unsafe c_s_clz16(x as u16)) as u64),
        );
        row(
            "s_shm",
            mode,
            measure(&xs, m == 1, |x: u32| s_shm(x, x >> 7) as u64),
            measure(&xs, m == 1, |x: u32| (unsafe c_s_shm(x, x >> 7)) as u64),
        );
        row(
            "s_mulhi",
            mode,
            measure(&xs, m == 1, |x: u32| s_mulhi(x, x ^ 0x9E3779B9) as u64),
            measure(&xs, m == 1, |x: u32| (unsafe c_s_mulhi(x, x ^ 0x9E3779B9)) as u64),
        );
        row(
            "s_ispow2m",
            mode,
            measure(&xs, m == 1, |x: u32| s_ispow2m(x, x as u64 << 9)),
            measure(&xs, m == 1, |x: u32| unsafe c_s_ispow2m(x, x as u64 << 9)),
        );
    }
}

/// Arms that return a call or a load: `t_call` on 4 arms (`fixed`: one arm; `random`: any), and
/// `o_ref` on present and absent references.
@arch(!wasm32)
@bench(log_results = false)
pub fn codegen_tail(_b: &mut bench::Bencher) {
    warm();
    let v: u32 = 7;
    for m in 0..2 {
        let random = m == 1;
        let mode = if random {
            "random"
        } else {
            "fixed"
        };
        let xs = inputs(0xFFFFFFFF, random);
        row(
            "t_call",
            mode,
            time(&xs, |x: u32| t_call(x & 3, x) as u64),
            time(&xs, |x: u32| (unsafe c_t_call(x & 3, x)) as u64),
        );
        row(
            "o_ref",
            mode,
            time(
                &xs,
                |x: u32| o_ref(
                    if (x & 1) != 0 {
                        Some(&v)
                    } else {
                        None
                    },
                ) as u64,
            ),
            time(
                &xs,
                |x: u32| (unsafe c_o_ref(
                    if (x & 1) != 0 {
                        &v
                    } else {
                        0 as *const u32
                    },
                )) as u64,
            ),
        );
    }
}

/// Float return diamonds: `p_min`, `p_abs`, `p_clamp01` on signed values from the words, on
/// unpredictable inputs and as latency chains (the result's bits feed the next input).
@arch(!wasm32)
@bench(log_results = false)
pub fn codegen_float(_b: &mut bench::Bencher) {
    warm();
    let xs = inputs(0xFFFFFFFF, true);
    for m in 0..2 {
        let mode = if m == 0 {
            "random"
        } else {
            "chain"
        };
        row(
            "p_min",
            mode,
            measure(&xs, m == 1, |x: u32| p_min((x as i32) as f64, ((x << 7) as i32) as f64).to_bits()),
            measure(&xs, m == 1, |x: u32| (unsafe c_p_min((x as i32) as f64, ((x << 7) as i32) as f64)).to_bits()),
        );
        row(
            "p_abs",
            mode,
            measure(&xs, m == 1, |x: u32| p_abs((x as i32) as f64).to_bits()),
            measure(&xs, m == 1, |x: u32| (unsafe c_p_abs((x as i32) as f64)).to_bits()),
        );
        row(
            "p_clamp01",
            mode,
            measure(&xs, m == 1, |x: u32| p_clamp01((x as i32) as f32 * 1.0e-9).to_bits() as u64),
            measure(&xs, m == 1, |x: u32| (unsafe c_p_clamp01((x as i32) as f32 * 1.0e-9)).to_bits() as u64),
        );
    }
}

/// Switches, ranges, sets and bit fields: each kernel on unpredictable inputs (the
/// switches' values mostly among their cases) and as a latency chain.
@arch(!wasm32)
@bench(log_results = false)
pub fn codegen_switch(_b: &mut bench::Bencher) {
    warm();
    let xs = inputs(0xFFFFFFFF, true);
    let sparse: [u32; 9] = [1, 10, 100, 1000, 5000, 9000, 20000, 77777, 3];
    for m in 0..2 {
        let mode = if m == 0 {
            "random"
        } else {
            "chain"
        };
        let l = m == 1;
        row(
            "b_table",
            mode,
            measure(&xs, l, |x: u32| b_table(x % 6) as u64),
            measure(&xs, l, |x: u32| (unsafe c_b_table(x % 6)) as u64),
        );
        row(
            "t_sparse",
            mode,
            measure(&xs, l, |x: u32| t_sparse(sparse[(x % 9) as usize]) as u64),
            measure(&xs, l, |x: u32| (unsafe c_t_sparse(sparse[(x % 9) as usize])) as u64),
        );
        row(
            "t_jump",
            mode,
            measure(&xs, l, |x: u32| t_jump(x % 9, x) as u64),
            measure(&xs, l, |x: u32| (unsafe c_t_jump(x % 9, x)) as u64),
        );
        row(
            "f_space",
            mode,
            measure(&xs, l, |x: u32| f_space((x % 40) as u8) as u64),
            measure(&xs, l, |x: u32| (unsafe c_f_space((x % 40) as u8)) as u64),
        );
        row(
            "f_class",
            mode,
            measure(&xs, l, |x: u32| f_class(x as u8 & 0x7f) as u64),
            measure(&xs, l, |x: u32| (unsafe c_f_class(x as u8 & 0x7f)) as u64),
        );
        row(
            "b_bfi",
            mode,
            measure(&xs, l, |x: u32| b_bfi(x, x >> 5) as u64),
            measure(&xs, l, |x: u32| (unsafe c_b_bfi(x, x >> 5)) as u64),
        );
        row(
            "b_andn",
            mode,
            measure(&xs, l, |x: u32| b_andn(x, x as u64 * 0x9E3779B9)),
            measure(&xs, l, |x: u32| unsafe c_b_andn(x, x as u64 * 0x9E3779B9)),
        );
        row(
            "b_sbfx",
            mode,
            measure(&xs, l, |x: u32| b_sbfx(x) as u64),
            measure(&xs, l, |x: u32| (unsafe c_b_sbfx(x)) as u64),
        );
    }
}

/// Byte loops: `f_hash` and `m_count` on the first 1 to 64 bytes of a buffer.
@arch(!wasm32)
@bench(log_results = false)
pub fn codegen_loops(_b: &mut bench::Bencher) {
    warm();
    let xs = inputs(0xFFFFFFFF, true);
    let mut buf: [u8; 64] = [0; 64];
    for i in 0..64 {
        buf[i] = (i * 37 + 11) as u8;
    }
    row(
        "f_hash",
        "random",
        time(&xs, |x: u32| f_hash(buf[0..(x % 64 + 1) as usize]) as u64),
        time(&xs, |x: u32| (unsafe c_f_hash(&buf[0], (x % 64 + 1) as usize)) as u64),
    );
    row(
        "m_count",
        "random",
        time(&xs, |x: u32| m_count(buf[0..(x % 64 + 1) as usize], x as u8) as u64),
        time(&xs, |x: u32| (unsafe c_m_count(&buf[0], (x % 64 + 1) as usize, x as u8)) as u64),
    );
}

/// Constant strings, powers, slices and boxes: `s_eq` and `s_starts` on strings of 4 to 7 bytes, `n_pow`, `q_slsum` on
/// the first 0 to 63 elements of an array, `h_box`.
@arch(!wasm32)
@bench(log_results = false)
pub fn codegen_misc(_b: &mut bench::Bencher) {
    warm();
    let xs = inputs(0xFFFFFFFF, true);
    let words: [str; 4] = ["hell", "hello", "https", "hello!!"];
    let mut nums: [u32; 64] = [0; 64];
    for i in 0..64 {
        nums[i] = (i as u64 * 2654435761) as u32;
    }
    row(
        "s_eq",
        "random",
        time(&xs, |x: u32| s_eq(words[(x % 4) as usize]) as u64),
        time(&xs, |x: u32| (unsafe c_s_eq(words[(x % 4) as usize].ptr(), words[(x % 4) as usize].len())) as u64),
    );
    row(
        "s_starts",
        "random",
        time(&xs, |x: u32| s_starts(words[(x % 4) as usize]) as u64),
        time(&xs, |x: u32| (unsafe c_s_starts(words[(x % 4) as usize].ptr(), words[(x % 4) as usize].len())) as u64),
    );
    row("n_pow", "random", time(&xs, |x: u32| n_pow(x) as u64), time(&xs, |x: u32| (unsafe c_n_pow(x)) as u64));
    row(
        "q_slsum",
        "random",
        time(&xs, |x: u32| q_slsum(nums[0..(x % 64) as usize], 0) as u64),
        time(&xs, |x: u32| (unsafe c_q_slsum(&nums[0], (x % 64) as usize, 0)) as u64),
    );
    row("h_box", "random", time(&xs, |x: u32| h_box(x) as u64), time(&xs, |x: u32| (unsafe c_h_box(x)) as u64));
}

/// Iterator pipelines: `i_fold`, `i_mapsum`, `i_filter`, `i_any` and `i_max` on the first 0 to 255 elements of
/// an array, `i_zip` on two such prefixes of different lengths.
@arch(!wasm32)
@bench(log_results = false)
pub fn codegen_iters(_b: &mut bench::Bencher) {
    warm();
    let xs = inputs(0xFFFFFFFF, true);
    let mut nums: [u32; 256] = [0; 256];
    for i in 0..256 {
        nums[i] = (i as u64 * 2654435761) as u32;
    }
    row(
        "i_fold",
        "random",
        time(&xs, |x: u32| i_fold(nums[0..(x % 256) as usize]) as u64),
        time(&xs, |x: u32| (unsafe c_i_fold(&nums[0], (x % 256) as usize)) as u64),
    );
    row(
        "i_mapsum",
        "random",
        time(&xs, |x: u32| i_mapsum(nums[0..(x % 256) as usize]) as u64),
        time(&xs, |x: u32| (unsafe c_i_mapsum(&nums[0], (x % 256) as usize)) as u64),
    );
    row(
        "i_filter",
        "random",
        time(&xs, |x: u32| i_filter(nums[0..(x % 256) as usize]) as u64),
        time(&xs, |x: u32| (unsafe c_i_filter(&nums[0], (x % 256) as usize)) as u64),
    );
    row(
        "i_zip",
        "random",
        time(&xs, |x: u32| i_zip(nums[0..(x % 256) as usize], nums[0..(x >> 8 & 255) as usize]) as u64),
        time(&xs, |x: u32| (unsafe c_i_zip(&nums[0], (x % 256) as usize, &nums[0], (x >> 8 & 255) as usize)) as u64),
    );
    row(
        "i_any",
        "random",
        time(&xs, |x: u32| i_any(nums[0..(x % 256) as usize], nums[(x >> 8 & 255) as usize]) as u64),
        time(&xs, |x: u32| (unsafe c_i_any(&nums[0], (x % 256) as usize, nums[(x >> 8 & 255) as usize])) as u64),
    );
    row(
        "i_max",
        "random",
        time(&xs, |x: u32| i_max(nums[0..(x % 256) as usize]) as u64),
        time(&xs, |x: u32| (unsafe c_i_max(&nums[0], (x % 256) as usize)) as u64),
    );
}

/// Vector loops: each kernel on the first 512 to 1023 elements of a 1024-element array (so the vector loop
/// and its remainders both run). A kernel that writes its array returns 0, so the two sides' sums agree
/// whatever count of rounds each runs.
@arch(!wasm32)
@bench(log_results = false)
pub fn codegen_vectors(_b: &mut bench::Bencher) {
    warm();
    let xs = inputs(0xFFFFFFFF, true);
    let mut fl = Vector::<f32>::with_capacity(1024);
    let mut fc: [f32; 1024] = [0.0; 1024];
    let mut bytes: [u8; 1024] = [0; 1024];
    let mut bytes2: [u8; 1024] = [0; 1024];
    let mut sat = Vector::<u8>::with_capacity(1024);
    let mut satc: [u8; 1024] = [0; 1024];
    let mut words: [u32; 1024] = [0; 1024];
    let mut words2: [u32; 1024] = [0; 1024];
    let mut ints: [i32; 1024] = [0; 1024];
    let mut wide: [u64; 1024] = [0; 1024];
    let mut vs = Vector::<V3>::with_capacity(1024);
    let mut vc = Vector::<V3>::with_capacity(1024);
    for i in 0..1024usize {
        let h = (i as u64 * 2654435761) as u32;
        fl.push((h % 1000) as f32 * 0.25);
        fc[i] = fl[i];
        bytes[i] = h as u8;
        bytes2[i] = (h >> 8) as u8;
        sat.push((h >> 16) as u8);
        satc[i] = sat[i];
        words[i] = h % 7;
        words2[i] = (h >> 3) % 7;
        ints[i] = h as i32;
        wide[i] = (h as u64).wrapping_mul(0x9E3779B97F4A7C15);
        vs.push(V3 { x: fl[i], y: 1.0, z: 2.0 });
        vc.push(V3 { x: fl[i], y: 1.0, z: 2.0 });
    }
    row(
        "f_min",
        "random",
        time(
            &xs,
            |x: u32| {
                f_min(fl.index_range_mut(0..(512 + x % 512) as usize), 100.0);
                return 0;
            },
        ),
        time(
            &xs,
            |x: u32| {
                unsafe c_f_min(&mut fc[0], (512 + x % 512) as usize, 100.0);
                return 0;
            },
        ),
    );
    row(
        "w_fmaxr",
        "random",
        time(&xs, |x: u32| w_fmaxr(fl[0..(512 + x % 512) as usize]).to_bits() as u64),
        time(&xs, |x: u32| (unsafe c_w_fmaxr(&fl[0], (512 + x % 512) as usize)).to_bits() as u64),
    );
    row(
        "m_u8sum",
        "random",
        time(&xs, |x: u32| m_u8sum(bytes[0..(512 + x % 512) as usize]) as u64),
        time(&xs, |x: u32| (unsafe c_m_u8sum(&bytes[0], (512 + x % 512) as usize)) as u64),
    );
    row(
        "x_aosw",
        "random",
        time(
            &xs,
            |x: u32| {
                x_aosw(vs.index_range_mut(0..(512 + x % 512) as usize), 0.5);
                return 0;
            },
        ),
        time(
            &xs,
            |x: u32| {
                unsafe c_x_aosw(vc.as_mut_ptr(), (512 + x % 512) as usize, 0.5);
                return 0;
            },
        ),
    );
    row(
        "z_fold",
        "random",
        time(&xs, |x: u32| z_fold(words[0..(512 + x % 512) as usize]) as u64),
        time(&xs, |x: u32| (unsafe c_z_fold(&words[0], (512 + x % 512) as usize)) as u64),
    );
    row(
        "w_condsum",
        "random",
        time(&xs, |x: u32| (w_condsum(ints[0..(512 + x % 512) as usize]) as u32) as u64),
        time(&xs, |x: u32| ((unsafe c_w_condsum(&ints[0], (512 + x % 512) as usize)) as u32) as u64),
    );
    row(
        "w_cmpcount",
        "random",
        time(&xs, |x: u32| w_cmpcount(words[0..(512 + x % 512) as usize], words2[0..1024]) as u64),
        time(&xs, |x: u32| (unsafe c_w_cmpcount(&words[0], &words2[0], (512 + x % 512) as usize)) as u64),
    );
    row(
        "w_sad",
        "random",
        time(&xs, |x: u32| w_sad(bytes[0..(512 + x % 512) as usize], bytes2[0..1024]) as u64),
        time(&xs, |x: u32| (unsafe c_w_sad(&bytes[0], &bytes2[0], (512 + x % 512) as usize)) as u64),
    );
    row(
        "w_sat",
        "random",
        time(
            &xs,
            |x: u32| {
                w_sat(sat.index_range_mut(0..(512 + x % 512) as usize), 3);
                return 0;
            },
        ),
        time(
            &xs,
            |x: u32| {
                unsafe c_w_sat(&mut satc[0], (512 + x % 512) as usize, 3);
                return 0;
            },
        ),
    );
    row(
        "i_mac128",
        "random",
        time(
            &xs,
            |x: u32| {
                let r = i_mac128(wide[0..(512 + x % 512) as usize], 0xFFFFFFFB);
                return (r ^ r >> 64) as u64;
            },
        ),
        time(
            &xs,
            |x: u32| {
                let r = unsafe c_i_mac128(&wide[0], (512 + x % 512) as usize, 0xFFFFFFFB);
                return (r ^ r >> 64) as u64;
            },
        ),
    );
}
