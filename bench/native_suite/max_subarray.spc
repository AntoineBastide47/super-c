// native-benchmarks port: max_subarray (Kadane's O(N) maximum subarray sum over i32).
import std::platform::clock as clock;

const DIG0: u64 = 0xcbf29ce484222325u64;

const fn mix(x: u64) u64 {
    let mut z = x.wrapping_add(0x9e3779b97f4a7c15u64);
    z = (z ^ z >> 30).wrapping_mul(0xbf58476d1ce4e5b9u64);
    z = (z ^ z >> 27).wrapping_mul(0x94d049bb133111ebu64);
    return z ^ z >> 31;
}

const fn rnd(seed: u64, i: u64) u64 {
    return mix((seed << 40).wrapping_add(i));
}

const fn dig(h: u64, v: u64) u64 {
    return (h ^ v).wrapping_mul(0x100000001b3u64);
}

const fn parse_u64(s: str, def: u64) u64 {
    return s.parse_u64_radix(10).unwrap_or(def);
}

@noinline
const fn max_subarray(xs: []i32) i64 {
    let mut cur: i64 = 0;
    let mut best: i64 = 0;
    for i in 0..xs.len() {
        cur += xs[i];
        if cur < 0 {
            cur = 0;
        }
        if cur > best {
            best = cur;
        }
    }
    return best;
}

fn main(args: Vector<str>) i32 {
    let n = if args.len() >= 2 {
        parse_u64(args[1], 2000)
    } else {
        2000u64
    };
    let iters = if args.len() >= 3 {
        parse_u64(args[2], 3)
    } else {
        3u64
    };
    let mut h = DIG0;
    let mut ns: u64 = 0;
    for k in 0..iters {
        let mut inp = Vector::<i32>::with_capacity(n as usize);
        for i in 0..n {
            inp.push((rnd(k, i) % 2001) as i32 - 1000);
        }
        let t0 = clock::monotonic_ns();
        let out = max_subarray(&inp);
        ns += clock::monotonic_ns() - t0;
        h = dig(h, out as u64);
        if k == 0 && iters > 1 {
            ns = 0;
        }
    }
    println("# kernel_ns={}", ns);
    println("{} 0 {}", n * iters, h);
    return 0;
}
