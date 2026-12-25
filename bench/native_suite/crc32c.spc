// native-benchmarks port: crc32c (Castagnoli CRC-32C using 4-way slicing-by-4 lookup tables).
import std::platform::clock as clock;

const DIG0: u64 = 0xcbf29ce484222325u64;
const POLY: u32 = 0x82f63b78u32;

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

const fn make_tables() [[u32; 256]; 4] {
    let mut tbl: [[u32; 256]; 4] = [[0; 256]; 4];
    for i in 0..256usize {
        let mut c = i as u32;
        for _ in 0..8 {
            c = if (c & 1) != 0 {
                c >> 1 ^ POLY
            } else {
                c >> 1
            };
        }
        tbl[0][i] = c;
    }
    for t in 1..4usize {
        for i in 0..256usize {
            let prev = tbl[t - 1][i];
            tbl[t][i] = prev >> 8 ^ tbl[0][(prev & 0xFF) as usize];
        }
    }
    return tbl;
}

@noinline
const fn crc32c_slice4(inp: []u8, tbl: &[[u32; 256]; 4]) u32 {
    let mut c: u32 = 0xffffffffu32;
    let n = inp.len();
    let mut i: usize = 0;
    while i + 4 <= n {
        let w = inp[i] as u32 | inp[i + 1] as u32 << 8 | inp[i + 2] as u32 << 16 | inp[i + 3] as u32 << 24;
        let x = c ^ w;
        c = tbl[3][(x & 0xFF) as usize] ^ tbl[2][(x >> 8 & 0xFF) as usize] ^ tbl[1][(x >> 16 & 0xFF) as usize] ^ tbl[0][(x >> 24 & 0xFF) as usize];
        i += 4;
    }
    while i < n {
        c = c >> 8 ^ tbl[0][((c ^ inp[i]) & 0xFF) as usize];
        i += 1;
    }
    return ~c;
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
    let tbl = make_tables();
    let mut h = DIG0;
    let mut ns: u64 = 0;
    for k in 0..iters {
        let mut inp = Vector::<u8>::with_capacity(n as usize);
        for i in 0..n {
            inp.push(rnd(k, i) as u8);
        }
        let t0 = clock::monotonic_ns();
        let out = crc32c_slice4(&inp, &tbl);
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
