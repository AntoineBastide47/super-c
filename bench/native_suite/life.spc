// native-benchmarks port: life (Conway's Game of Life, N x N torus, 8 generations).
import std::platform::clock as clock;

const DIG0: u64 = 0xcbf29ce484222325u64;
const GENS: usize = 8;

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
const fn life_step(cur: []u8, nxt: &mut Vector<u8>, n: usize) {
    for y in 0..n {
        let ym = if y == 0 {
            n - 1
        } else {
            y - 1
        };
        let yp = if y + 1 == n {
            0
        } else {
            y + 1
        };
        let r0 = ym * n;
        let r1 = y * n;
        let r2 = yp * n;
        for x in 0..n {
            let xm = if x == 0 {
                n - 1
            } else {
                x - 1
            };
            let xp = if x + 1 == n {
                0
            } else {
                x + 1
            };
            let c = cur[r0 + xm] + cur[r0 + x] + cur[r0 + xp] + cur[r1 + xm] + cur[r1 + xp] + cur[r2 + xm] + cur[r2 + x] + cur[r2 + xp];
            let alive = cur[r1 + x];
            nxt[r1 + x] = (c == 3 || c == 2 && alive == 1) as u8;
        }
    }
}

@noinline
fn run_life(inp: []u8, n: usize) Vector<u8> {
    let nn = n * n;
    let mut cur = Vector::<u8>::with_capacity(nn);
    for i in 0..nn {
        cur.push(inp[i]);
    }
    let mut nxt = Vector::<u8>::with_capacity(nn);
    for _ in 0..nn {
        nxt.push(0);
    }
    for _ in 0..GENS {
        life_step(&cur, &mut nxt, n);
        let tmp = cur;
        cur = nxt;
        nxt = tmp;
    }
    return cur;
}

fn main(args: Vector<str>) i32 {
    let n = if args.len() >= 2 {
        parse_u64(args[1], 32)
    } else {
        32u64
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
        let mut inp = Vector::<u8>::with_capacity(nn);
        for i in 0..nn {
            inp.push((rnd(k, i as u64) & 1) as u8);
        }
        let t0 = clock::monotonic_ns();
        let out = run_life(&inp, n as usize);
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
