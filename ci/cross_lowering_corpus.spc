// Cross-target lowering, LIR optimization (-O2), and native codegen stress corpus.
// Compiled without foreign sysroots under SC_CG_VERIFY=1 for linux/x86_64 (baseline, x86-64-v3,
// x86-64-v4), windows/x86_64 (baseline, x86-64-v3), linux/aarch64, and wasm/wasm32 (+relaxed-simd),
// and executed natively and under wasmtime when available.

import atomic;

struct Big {
    a: i64,
    b: i64,
    c: i64,
    d: i64,
    e: f64,
}

interface Accum {
    fn step(self: &mut Self, x: i64) i64;
}

struct Linear {
    acc: i64,
    mul: i64,
}

extend Linear as Accum {
    fn step(self: &mut Self, x: i64) i64 {
        self.acc = self.acc * self.mul + x;
        return self.acc;
    }
}

struct XorAcc {
    acc: i64,
}

extend XorAcc as Accum {
    fn step(self: &mut Self, x: i64) i64 {
        self.acc = (self.acc ^ x) + (x & 15);
        return self.acc;
    }
}

// Many integer and float arguments: exercises SysV, Win64, AAPCS64, and wasm32 register + stack args.
@noinline
const fn many_args(
    a0: i64,
    a1: i64,
    a2: i64,
    a3: i64,
    a4: i64,
    a5: i64,
    a6: i64,
    a7: i64,
    a8: i64,
    f0: f64,
    f1: f64,
    f2: f64,
    f3: f64,
    f4: f64,
    f5: f64,
    f6: f64,
    f7: f64,
    f8: f64,
    f9: f64,
) Big {
    let s0 = a0 + a1 * 2 + a2 * 3 + a3 * 4 + a4 * 5;
    let s1 = a5 * 6 + a6 * 7 + a7 * 8 + a8 * 9;
    let sf = f0 + f1 + f2 + f3 + f4 + f5 + f6 + f7 + f8 + f9;
    return Big { a: s0, b: s1, c: s0 ^ s1, d: s0 - s1, e: sf };
}

// Dense switch (jump-table lowering in x64gen/a64gen/wasmgen) plus bit-manipulation ops.
@noinline
const fn dense_switch(x: u32) u32 {
    let base = switch x & 15u32 {
        0 => x.rotate_left(3) ^ 0x11u32,
        1 => x.rotate_right(5) + 0x22u32,
        2 => x.count_ones() as u32 * 17u32,
        3 => x.leading_zeros() as u32 + 31u32,
        4 => x.trailing_zeros() as u32 + 41u32,
        5 => x.swap_bytes() ^ 0x55u32,
        6 => x * 3u32 ^ x >> 2,
        7 => (x + 7u32) * 13u32,
        8 => x ^ 0xA5A5u32,
        9 => (x >> 1) + (x << 2),
        10 => (x.count_ones() + x.leading_zeros()) as u32,
        11 => x.swap_bytes() + 99u32,
        12 => x.rotate_left(7) + 123u32,
        13 => x.rotate_right(9) ^ 0x333u32,
        14 => x * 5u32 + 19u32,
        _ => x ^ 0xFFFFu32,
    };
    return base;
}

// Two loops in one function where the second pushes into a reserved Vector (`prove_nofull` + block growth).
@noinline
fn loops_and_vector_push(n: usize) i64 {
    let mut pre: u64 = 0;
    for i in 0..16usize {
        pre += i as u64 * 3 + 1;
    }
    let mut v = Vector::<u64>::new();
    v.reserve(n);
    for i in 0..n {
        v.push(pre + i as u64 * 7);
    }
    let mut sum: i64 = 0;
    for i in 0..v.len() {
        sum += v[i] as i64;
    }
    return sum;
}

// Runtime unsigned div/rem loop (`hoist_div_reciprocal` for u32 and u64).
@noinline
const fn divmod_loop(n: u32, d32: u32, d64: u64) u64 {
    let mut acc32: u32 = 1;
    let mut acc64: u64 = 1;
    for i in 0..n {
        let x = i.wrapping_mul(1664525u32).wrapping_add(1013904223u32);
        acc32 = acc32 ^ (x / d32).wrapping_add(x % d32);
        let y = (i as u64).wrapping_mul(6364136223846793005u64).wrapping_add(1442695040888963407u64);
        acc64 = acc64 ^ (y / d64).wrapping_add(y % d64);
    }
    return acc64 ^ acc32 as u64;
}

// SIMD vector operations across f32x4, f64x2, i32x4, u8x16 (SSE2/AVX2/AVX-512/NEON/simd128).
@noinline
const fn simd_stress(n: usize) i64 {
    let mut vf = f32x4::splat(1.0);
    let step_f = f32x4::from_array([0.25f32, 0.5, 0.75, 1.0]);
    let mut vd = f64x2::from_array([1.5f64, 2.5]);
    let step_d = f64x2::from_array([0.5f64, 0.25]);
    let mut vi = i32x4::from_array([1i32, 2, 3, 4]);
    let step_i = i32x4::from_array([3i32, 5, 7, 11]);
    let mut vb = u8x16::splat(1);
    let step_b = u8x16::splat(3);
    for _ in 0..n {
        vf = vf + step_f;
        vd = vd + step_d;
        vi = vi + step_i;
        vb = vb + step_b;
    }
    let sf = (vf.get(0) + vf.get(1) + vf.get(2) + vf.get(3)) as i64;
    let sd = (vd.get(0) + vd.get(1)) as i64;
    let si = (vi.get(0) + vi.get(1) + vi.get(2) + vi.get(3)) as i64;
    let sb = vb.get(0) as i64 + vb.get(15) as i64;
    return sf + sd + si + sb;
}

// High register pressure across calls (spilling + CSR save/restore on SysV and Win64).
@noinline
const fn pressure_leaf(x: i64) i64 {
    return (x ^ 0x5A5A) + 13;
}

@noinline
const fn register_pressure(seed: i64) i64 {
    let a0 = seed + 1;
    let a1 = seed + 2;
    let a2 = seed + 3;
    let a3 = seed + 4;
    let a4 = seed + 5;
    let a5 = seed + 6;
    let a6 = seed + 7;
    let a7 = seed + 8;
    let a8 = seed + 9;
    let a9 = seed + 10;
    let a10 = seed + 11;
    let a11 = seed + 12;
    let a12 = seed + 13;
    let a13 = seed + 14;
    let a14 = seed + 15;
    let a15 = seed + 16;
    let c0 = pressure_leaf(a0 ^ a8);
    let c1 = pressure_leaf(a1 ^ a9);
    let c2 = pressure_leaf(a2 ^ a10);
    return a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14 + a15 + c0 + c1 + c2;
}

// 128-bit integer ops + dynamic dispatch + closure + atomics.
@noinline
fn run_dyn(a: &mut dyn Accum, n: i64) i64 {
    let mut out: i64 = 0;
    for i in 1..n + 1 {
        out = a.step(i);
    }
    return out;
}

@noinline
fn apply_closure<F: fn(i64) i64>(f: F, n: i64) i64 {
    let mut s: i64 = 0;
    for i in 0..n {
        s += f(i);
    }
    return s;
}

@noinline
fn u128_and_atomics() i64 {
    let mut x = u128::from_u64(0x1234_5678_9ABC_DEF0u64);
    let y = u128::from_u64(97u64);
    x = x * y + u128::from_u64(13u64);
    let q = x / y;
    let r = x % y;
    let mut cell: u64 = 10;
    let prev = unsafe atomic::add_u64(&mut cell, 32, 4);
    let cur = unsafe atomic::load_u64(&cell, 1);
    return q.to_u64() as i64 ^ r.to_u64() as i64 ^ (prev + cur) as i64;
}

fn main() i32 {
    let b = many_args(1, 2, 3, 4, 5, 6, 7, 8, 9, 1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0, 9.0, 10.0);
    if b.a != 55 || b.b != 230 || b.c != (55 ^ 230) || b.d != 55 - 230 || b.e as i64 != 55 {
        return 1;
    }
    let mut sw: u32 = 0;
    for i in 0..32u32 {
        sw = sw ^ dense_switch(i + 100u32);
    }
    if sw == 0 {
        return 2;
    }
    let vp = loops_and_vector_push(32);
    if vp != 15504 {
        return 3;
    }
    let dm = divmod_loop(64, 7, 13);
    if dm == 0 {
        return 4;
    }
    let sv = simd_stress(16);
    if sv == 0 {
        return 5;
    }
    let rp = register_pressure(10);
    if rp == 0 {
        return 6;
    }
    let mut lin = Linear { acc: 1, mul: 3 };
    let mut xr = XorAcc { acc: 7 };
    let d1 = run_dyn(&mut lin, 5);
    let d2 = run_dyn(&mut xr, 5);
    if d1 == 0 || d2 == 0 {
        return 7;
    }
    let bias: i64 = 5;
    let cl = apply_closure(
        |x: i64| {
            return x * 2 + bias;
        },
        10,
    );
    if cl != 140 {
        return 8;
    }
    let ua = u128_and_atomics();
    if ua == 0 {
        return 9;
    }
    return 0;
}
