// native-benchmarks port: chacha20 (RFC 8439 ChaCha20 stream cipher, counter starts at 1).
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

@always_inline
const fn rotl32(x: u32, r: u32) u32 {
    return x << r | x >> 32 - r;
}

@always_inline
const fn qr(s: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize) {
    s[a] = s[a].wrapping_add(s[b]);
    s[d] = rotl32(s[d] ^ s[a], 16);
    s[c] = s[c].wrapping_add(s[d]);
    s[b] = rotl32(s[b] ^ s[c], 12);
    s[a] = s[a].wrapping_add(s[b]);
    s[d] = rotl32(s[d] ^ s[a], 8);
    s[c] = s[c].wrapping_add(s[d]);
    s[b] = rotl32(s[b] ^ s[c], 7);
}

@noinline
fn chacha20_xor(inp: []u8, key: [u32; 8], nonce: [u32; 3]) Vector<u8> {
    let n = inp.len();
    let mut out = Vector::<u8>::with_capacity(n);
    for _ in 0..n {
        out.push(0);
    }
    let nblocks = n / 64;
    for b in 0..nblocks {
        let init: [u32; 16] = [
            0x61707865u32,
            0x3320646eu32,
            0x79622d32u32,
            0x6b206574u32,
            key[0],
            key[1],
            key[2],
            key[3],
            key[4],
            key[5],
            key[6],
            key[7],
            (b + 1) as u32,
            nonce[0],
            nonce[1],
            nonce[2],
        ];
        let mut s = init;
        for _ in 0..10 {
            qr(&mut s, 0, 4, 8, 12);
            qr(&mut s, 1, 5, 9, 13);
            qr(&mut s, 2, 6, 10, 14);
            qr(&mut s, 3, 7, 11, 15);
            qr(&mut s, 0, 5, 10, 15);
            qr(&mut s, 1, 6, 11, 12);
            qr(&mut s, 2, 7, 8, 13);
            qr(&mut s, 3, 4, 9, 14);
        }
        let base = b * 64;
        for w in 0..16usize {
            let v = s[w].wrapping_add(init[w]);
            let off = base + w * 4;
            out[off] = inp[off] ^ v as u8;
            out[off + 1] = inp[off + 1] ^ (v >> 8) as u8;
            out[off + 2] = inp[off + 2] ^ (v >> 16) as u8;
            out[off + 3] = inp[off + 3] ^ (v >> 24) as u8;
        }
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
        let mut inp = Vector::<u8>::with_capacity(n as usize);
        for i in 0..n {
            inp.push(rnd(k, i) as u8);
        }
        let mut key: [u32; 8] = [0; 8];
        for i in 0..8usize {
            key[i] = rnd(k + 1000, i as u64) as u32;
        }
        let mut nonce: [u32; 3] = [0; 3];
        for i in 0..3usize {
            nonce[i] = rnd(k + 2000, i as u64) as u32;
        }
        let t0 = clock::monotonic_ns();
        let out = chacha20_xor(&inp, key, nonce);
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
