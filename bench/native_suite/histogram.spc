// native-benchmarks port: histogram (256-bin byte histogram over skewed input, 4-way unrolled).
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
const fn histogram_256(inp: []u8) [u32; 256] {
    let mut b0: [u32; 256] = [0; 256];
    let mut b1: [u32; 256] = [0; 256];
    let mut b2: [u32; 256] = [0; 256];
    let mut b3: [u32; 256] = [0; 256];
    let n = inp.len();
    let mut i: usize = 0;
    while i + 4 <= n {
        b0[inp[i] as usize] += 1;
        b1[inp[i + 1] as usize] += 1;
        b2[inp[i + 2] as usize] += 1;
        b3[inp[i + 3] as usize] += 1;
        i += 4;
    }
    while i < n {
        b0[inp[i] as usize] += 1;
        i += 1;
    }
    for k in 0..256usize {
        b0[k] = b0[k].wrapping_add(b1[k]).wrapping_add(b2[k]).wrapping_add(b3[k]);
    }
    return b0;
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
        let mut inp = Vector::<u8>::with_capacity(n as usize);
        for i in 0..n {
            let r = rnd(k, i);
            inp.push(((r & 255) * (r >> 8 & 255) >> 8) as u8);
        }
        let t0 = clock::monotonic_ns();
        let out = histogram_256(&inp);
        ns += clock::monotonic_ns() - t0;
        let mut dh = DIG0;
        for i in 0..256usize {
            dh = dig(dh, out[i]);
        }
        h = dig(h, dh);
        if k == 0 && iters > 1 {
            ns = 0;
        }
    }
    println("# kernel_ns={}", ns);
    println("{} 0 {}", n * iters, h);
    return 0;
}
