// native-benchmarks port: nqueens (bitmask backtracking N-queens solution counter).
import std::platform::clock as clock;

const DIG0: u64 = 0xcbf29ce484222325u64;

const fn dig(h: u64, v: u64) u64 {
    return (h ^ v).wrapping_mul(0x100000001b3u64);
}

const fn parse_u64(s: str, def: u64) u64 {
    return s.parse_u64_radix(10).unwrap_or(def);
}

fn solve(all: u32, cols: u32, d1: u32, d2: u32) u64 {
    if cols == all {
        return 1;
    }
    let mut avail = all & ~(cols | d1 | d2);
    let mut acc: u64 = 0;
    while avail != 0 {
        let bit = avail & avail.wrapping_neg();
        avail ^= bit;
        acc += solve(all, cols | bit, (d1 | bit) << 1, (d2 | bit) >> 1);
    }
    return acc;
}

@noinline
fn nqueens(n: u64) u64 {
    let all = (1u32 << n as u32) - 1;
    return solve(all, 0, 0, 0);
}

fn main(args: Vector<str>) i32 {
    let n = if args.len() >= 2 {
        parse_u64(args[1], 8)
    } else {
        8u64
    };
    let iters = if args.len() >= 3 {
        parse_u64(args[2], 3)
    } else {
        3u64
    };
    let mut h = DIG0;
    let mut ns: u64 = 0;
    for k in 0..iters {
        let t0 = clock::monotonic_ns();
        let out = nqueens(n);
        ns += clock::monotonic_ns() - t0;
        h = dig(h, out);
        if k == 0 && iters > 1 {
            ns = 0;
        }
    }
    println("# kernel_ns={}", ns);
    println("{} 0 {}", n * iters, h);
    return 0;
}
