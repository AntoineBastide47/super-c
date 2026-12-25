// native-benchmarks port: pipeline (fused map -> filter -> map -> fold u32 -> u64).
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
const fn run_pipeline(xs: []u32) u64 {
    let mut acc: u64 = 0;
    for i in 0..xs.len() {
        let a = xs[i].wrapping_mul(3).wrapping_add(1);
        if (a & 5) != 0 {
            let c = a ^ a >> 7;
            acc = acc.wrapping_add(c);
        }
    }
    return acc;
}

fn main(args: Vector<str>) i32 {
    let n = if args.len() >= 2 {
        parse_u64(args[1], 16384)
    } else {
        16384u64
    };
    let iters = if args.len() >= 3 {
        parse_u64(args[2], 3)
    } else {
        3u64
    };
    let mut h = DIG0;
    let mut ns: u64 = 0;
    for k in 0..iters {
        let mut inp = Vector::<u32>::with_capacity(n as usize);
        for i in 0..n {
            inp.push(rnd(k, i) as u32);
        }
        let t0 = clock::monotonic_ns();
        let out = run_pipeline(&inp);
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
