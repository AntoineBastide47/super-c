// native-benchmarks port: divisor_sum (sum of all divisors of N+k).
import std::platform::clock as clock;

const DIG0: u64 = 0xcbf29ce484222325u64;

const fn dig(h: u64, v: u64) u64 {
    return (h ^ v).wrapping_mul(0x100000001b3u64);
}

const fn parse_u64(s: str, def: u64) u64 {
    return s.parse_u64_radix(10).unwrap_or(def);
}

@noinline
const fn divisor_sum(n: u64) u64 {
    let mut acc: u64 = 0;
    let mut d: u64 = 1;
    while d * d < n {
        if n % d == 0 {
            acc = acc.wrapping_add(d).wrapping_add(n / d);
        }
        d += 1;
    }
    if d * d == n {
        acc = acc.wrapping_add(d);
    }
    return acc;
}

fn main(args: Vector<str>) i32 {
    let n = if args.len() >= 2 {
        parse_u64(args[1], 100000000)
    } else {
        100000000u64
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
        let out = divisor_sum(n + k);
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
