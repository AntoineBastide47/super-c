// native-benchmarks port: walsh_hadamard (Fast Walsh-Hadamard Transform over u32, length power of 2).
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
fn fwht(input: []u32) Vector<u32> {
    let n = input.len();
    let mut out = Vector::<u32>::with_capacity(n);
    for i in 0..n {
        out.push(input[i]);
    }
    let mut len: usize = 1;
    while len < n {
        let step = len << 1;
        let mut i: usize = 0;
        while i < n {
            for j in 0..len {
                let u = out[i + j];
                let v = out[i + j + len];
                out[i + j] = u.wrapping_add(v);
                out[i + j + len] = u.wrapping_sub(v);
            }
            i += step;
        }
        len = step;
    }
    return out;
}

fn main(args: Vector<str>) i32 {
    let n = if args.len() >= 2 {
        parse_u64(args[1], 4096)
    } else {
        4096u64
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
        let out = fwht(&inp);
        ns += clock::monotonic_ns() - t0;
        let mut dh = DIG0;
        for i in 0..out.len() {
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
