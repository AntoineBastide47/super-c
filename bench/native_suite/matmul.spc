// native-benchmarks port: matmul (N x N u32 wrapping matrix multiplication, ikj cache-friendly order).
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
fn matmul_u32(a: []u32, b: []u32, n: usize) Vector<u32> {
    let mut out = Vector::<u32>::with_capacity(n * n);
    for _ in 0..n * n {
        out.push(0);
    }
    for i in 0..n {
        let row_o = i * n;
        for k in 0..n {
            let aik = a[row_o + k];
            let row_b = k * n;
            for j in 0..n {
                out[row_o + j] = out[row_o + j].wrapping_add(aik.wrapping_mul(b[row_b + j]));
            }
        }
    }
    return out;
}

fn main(args: Vector<str>) i32 {
    let n = if args.len() >= 2 {
        parse_u64(args[1], 64)
    } else {
        64u64
    };
    let iters = if args.len() >= 3 {
        parse_u64(args[2], 3)
    } else {
        3u64
    };
    let nn = (n * n) as usize;
    let mut h = DIG0;
    let mut ns: u64 = 0;
    for k in 0..iters {
        let mut a = Vector::<u32>::with_capacity(nn);
        let mut b = Vector::<u32>::with_capacity(nn);
        for i in 0..nn {
            a.push(rnd(2 * k, i as u64) as u32);
            b.push(rnd(2 * k + 1, i as u64) as u32);
        }
        let t0 = clock::monotonic_ns();
        let out = matmul_u32(&a, &b, n as usize);
        ns += clock::monotonic_ns() - t0;
        let mut dh = DIG0;
        for i in 0..nn {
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
