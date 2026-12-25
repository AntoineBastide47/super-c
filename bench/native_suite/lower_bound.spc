// native-benchmarks port: lower_bound (branchless binary search for N/4 queries over N sorted u32 keys).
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
fn run_lower_bound(keys: []u32, qs: []u32) Vector<u32> {
    let n = keys.len();
    let qn = qs.len();
    let mut out = Vector::<u32>::with_capacity(qn);
    for qi in 0..qn {
        let q = qs[qi];
        let mut base: usize = 0;
        let mut len = n;
        while len > 1 {
            let half = len >> 1;
            let mid = base + half;
            if keys[mid] < q {
                base = mid;
            }
            len -= half;
        }
        if base < n && keys[base] < q {
            base += 1;
        }
        out.push(base as u32);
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
    let qn = (n / 4) as usize;
    let mut h = DIG0;
    let mut ns: u64 = 0;
    for k in 0..iters {
        let mut keys = Vector::<u32>::with_capacity(n as usize);
        let gap = 4000000000u64 / n;
        let mut acc: u32 = 0;
        for i in 0..n {
            acc = acc.wrapping_add((rnd(k, i) % gap) as u32);
            keys.push(acc);
        }
        let mut qs = Vector::<u32>::with_capacity(qn);
        let span = acc as u64 + 2;
        for i in 0..qn {
            qs.push((rnd(k + 1000, i as u64) % span) as u32);
        }
        let t0 = clock::monotonic_ns();
        let out = run_lower_bound(&keys, &qs);
        ns += clock::monotonic_ns() - t0;
        let mut dh = DIG0;
        for i in 0..qn {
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
