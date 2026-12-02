// The native lowerings of portable vector operations in the test binary itself (opt-level 1), each against
// a scalar lane loop: an entry of fewer lanes per chunk (`min_num` of 16 lanes as four of 4), a choice, a
// count and the bits of a comparison's mask between lane widths (`lir::opt` `mask_choose`, `mask_count`,
// `mask_sum`), `compress_store` by whole steps with room for the vector after the start and by the lane
// loop without it, every element outside the vector's from the start unchanged (`lir::lower`
// `compress_chunks`), an unchecked gather of a constant mask lane by lane (`gather_lanes`, `lane_load`), a
// checked gather with one range test (`gather_checked`), a float sum by halves in registers (`a64gen`
// `reduce_reg`), and the lane arithmetic a backend computes by one intrinsic (`lir::opt` `lane_call`).
import std::simd;

// A deterministic sequence: the next value of a 64-bit linear congruential generator.
const fn next(s: &mut u64) u64 {
    *s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    return *s >> 33;
}

@noinline
const fn min_max16(x: []f32) (f32, f32) {
    let mut lo = Simd::<f32, 16>::splat(1.0 / 0.0);
    let mut hi = Simd::<f32, 16>::splat(-1.0 / 0.0);
    let mut i: usize = 0;
    while i + 16 <= x.len() {
        let v = simd::load::<f32, 16>(x, i);
        lo = lo.min_num(v);
        hi = hi.max_num(v);
        i += 16;
    }
    let mut a: f32 = 1.0 / 0.0;
    let mut b: f32 = -1.0 / 0.0;
    for k in 0..16usize {
        a = a.min(lo[k]);
        b = b.max(hi[k]);
    }
    return (a, b);
}

@test
fn split_entries_skip_nan_lanes() {
    let mut x = Vector::<f32>::new();
    for k in 0..64usize {
        x.push(
            if k % 5 == 0 {
                0.0 / 0.0
            } else {
                k as f32 * 1.5 - 20.0
            },
        );
    }
    let (a, b) = min_max16(x[0..64]);
    assert(a == -18.5 && b == 74.5, "min_num and max_num by chunks");
    // Signed zeros across chunk boundaries: min_num picks -0.0 and max_num picks +0.0.
    let mut z = Vector::<f32>::new();
    for k in 0..32usize {
        z.push(
            if k % 2 == 0 {
                0.0f32
            } else {
                -0.0f32
            },
        );
    }
    let (zlo, zhi) = min_max16(z[0..32]);
    assert(zlo.to_bits() == 0x80000000 && zhi.to_bits() == 0, "signed zeros in chunked min_num/max_num");
}

// The bits, the count and a choice of bytes by a comparison of 16 floats, and the bits of 32 bytes and of 8
// halves, folded into one value.
@noinline
const fn mask_mix(f: []f32, u: []u8, h: []i16, p: []u8, q: []u8, out: []mut u8) u64 {
    let mut acc: u64 = 0;
    let mut i: usize = 0;
    while i + 32 <= u.len() {
        let m = simd::load::<f32, 16>(f, i).greater_than(Simd::<f32, 16>::splat(50.0));
        simd::store(out, i, m.choose(simd::load::<u8, 16>(p, i), simd::load::<u8, 16>(q, i)));
        let mb = simd::load::<u8, 32>(u, i).less_than(Simd::<u8, 32>::splat(120));
        let mh = simd::load::<i16, 8>(h, i).greater_equal(Simd::<i16, 8>::splat(3));
        acc = acc.wrapping_mul(31).wrapping_add(
            m.to_bits() + m.count() as u64 * 65537 + mb.to_bits() * 3 + mh.to_bits() * 5,
        );
        i += 32;
    }
    return acc;
}

@test
fn mask_bits_counts_and_choices_match_the_lanes() {
    let mut s: u64 = 7;
    let (mut f, mut u, mut h, mut p, mut q, mut o) = (
        Vector::<f32>::new(),
        Vector::<u8>::new(),
        Vector::<i16>::new(),
        Vector::<u8>::new(),
        Vector::<u8>::new(),
        Vector::<u8>::new()
    );
    for _ in 0..256usize {
        f.push((next(&mut s) % 101) as f32);
        u.push((next(&mut s) % 251) as u8);
        h.push((next(&mut s) % 199) as i16 - 100);
        p.push((next(&mut s) % 256) as u8);
        q.push((next(&mut s) % 256) as u8);
        o.push(0);
    }
    let got = mask_mix(f[0..256], u[0..256], h[0..256], p[0..256], q[0..256], o[0..256]);
    let mut want: u64 = 0;
    let mut i: usize = 0;
    while i + 32 <= 256 {
        let (mut bf, mut cf, mut bu, mut bh) = (0u64, 0u64, 0u64, 0u64);
        for k in 0..32usize {
            if k < 16 && f[i + k] > 50.0 {
                bf |= 1u64 << k as u64;
                cf += 1;
            }
            if k < 16 {
                let w = if f[i + k] > 50.0 {
                    p[i + k]
                } else {
                    q[i + k]
                };
                assert(o[i + k] == w, "a choice of bytes by a float comparison");
            }
            if u[i + k] < 120 {
                bu |= 1u64 << k as u64;
            }
            if k < 8 && h[i + k] >= 3 {
                bh |= 1u64 << k as u64;
            }
        }
        want = want.wrapping_mul(31).wrapping_add(bf + cf * 65537 + bu * 3 + bh * 5);
        i += 32;
    }
    assert(got == want, "mask bits and counts");
}

// The packed count and one past the last element a `compress_store` of the loop may write: the greatest
// start plus the vector's lanes.
@noinline
const fn filter16(x: []f32, t: f32, out: []mut f32) (usize, usize) {
    let tv = Simd::<f32, 16>::splat(t);
    let mut k: usize = 0;
    let mut hi: usize = 0;
    let mut i: usize = 0;
    while i + 16 <= x.len() {
        let v = simd::load::<f32, 16>(x, i);
        hi = k + 16;
        k += simd::compress_store(out, k, v.greater_than(tv), v);
        i += 16;
    }
    return (k, hi);
}

@noinline
const fn filter_u8(x: []u8, t: u8, out: []mut u8) (usize, usize) {
    let tv = Simd::<u8, 32>::splat(t);
    let mut k: usize = 0;
    let mut hi: usize = 0;
    let mut i: usize = 0;
    while i + 32 <= x.len() {
        let v = simd::load::<u8, 32>(x, i);
        hi = k + 32;
        k += simd::compress_store(out, k, v.greater_than(tv), v);
        i += 32;
    }
    return (k, hi);
}

@noinline
const fn filter_i64(x: []i64, t: i64, out: []mut i64) (usize, usize) {
    let tv = Simd::<i64, 8>::splat(t);
    let mut k: usize = 0;
    let mut hi: usize = 0;
    let mut i: usize = 0;
    while i + 8 <= x.len() {
        let v = simd::load::<i64, 8>(x, i);
        hi = k + 8;
        k += simd::compress_store(out, k, v.less_than(tv), v);
        i += 8;
    }
    return (k, hi);
}

// A loop of `compress_store` writes the active lanes in order, with room for whole vectors after the
// packed lanes (the steps) and without it (the output exactly as long: the last stores run the lane
// loop). The elements after the packed ones may hold any value up to the last store's vector from its
// start; those past it, and all those past the output, keep theirs.
@test
fn compress_store_by_chunks_writes_its_count_inside_its_window() {
    let mut s: u64 = 11;
    let mut x = Vector::<f32>::new();
    let mut b = Vector::<u8>::new();
    let mut w = Vector::<i64>::new();
    for _ in 0..256usize {
        x.push((next(&mut s) % 101) as f32);
        b.push((next(&mut s) % 256) as u8);
        w.push((next(&mut s) % 1000) as i64 - 500);
    }
    let mut fx = Vector::<f32>::new();
    let mut fb = Vector::<u8>::new();
    let mut fw = Vector::<i64>::new();
    for k in 0..256usize {
        if x[k] > 50.0 {
            fx.push(x[k]);
        }
        if b[k] > 100 {
            fb.push(b[k]);
        }
        if w[k] < 0 {
            fw.push(w[k]);
        }
    }
    for exact in [false, true] {
        let mut o = Vector::<f32>::new();
        let mut ob = Vector::<u8>::new();
        let mut ow = Vector::<i64>::new();
        for _ in 0..300usize {
            o.push(-1.0);
            ob.push(7);
            ow.push(9999);
        }
        let (nx, nb, nw) = if exact {
            (fx.len(), fb.len(), fw.len())
        } else {
            (300usize, 300usize, 300usize)
        };
        let (cx, hx) = filter16(x[0..256], 50.0, o[0..nx]);
        let (cb, hb) = filter_u8(b[0..256], 100, ob[0..nb]);
        let (cw, hw) = filter_i64(w[0..256], 0, ow[0..nw]);
        assert(cx == fx.len(), "the f32 count");
        assert(cb == fb.len(), "the u8 count");
        assert(cw == fw.len(), "the i64 count");
        for k in 0..300usize {
            if k < fx.len() {
                assert(o[k] == fx[k], "the f32 lanes in order");
            } else if k >= hx.min(nx) {
                assert(o[k] == -1.0, "no f32 element past the last vector or the output changes");
            }
            if k < fb.len() {
                assert(ob[k] == fb[k], "the u8 lanes in order");
            } else if k >= hb.min(nb) {
                assert(ob[k] == 7, "no u8 element past the last vector or the output changes");
            }
            if k < fw.len() {
                assert(ow[k] == fw[k], "the i64 lanes in order");
            } else if k >= hw.min(nw) {
                assert(ow[k] == 9999, "no i64 element past the last vector or the output changes");
            }
        }
    }
}

// One `compress_store` of lanes 1 to `N` under mask bits `m` at `start` into the first `len` of 40 elements
// that hold 50 and up: whether it returns the active lane count, the active lanes follow `start` in order,
// and every element before `start`, from `start + N` on or from `len` on keeps its value (the others after
// the stored ones may hold any).
@noinline
const fn stored<T: SimdElement, const N: usize>(m: u64, start: usize, len: usize) bool {
    let v = (simd::iota::<i32, N>() + Simd::<i32, N>::splat(1)).cast::<T>();
    let mut o = [v[0]; 40];
    for c in 0..5usize {
        simd::store(o, 8 * c, (simd::iota::<i32, 8>() + Simd::<i32, 8>::splat(50 + 8 * c as i32)).cast::<T>());
    }
    let n = simd::compress_store(o[0..len], start, Mask::<N>::from_bits_truncate(m), v);
    let mut got = [0i32; 40];
    for c in 0..5usize {
        let a = simd::load::<T, 8>(o, 8 * c).cast::<i32>().to_array();
        for j in 0..8usize {
            got[8 * c + j] = a[j];
        }
    }
    let mut k: usize = 0;
    for i in 0..N {
        if (m >> i as u64 & 1) != 0 {
            if got[start + k] != i as i32 + 1 {
                return false;
            }
            k += 1;
        }
    }
    if n != k {
        return false;
    }
    for i in 0..40usize {
        if (i < start || i >= start + N || i >= len) && got[i] != 50 + i as i32 {
            return false;
        }
    }
    return true;
}

// `stored` of `N` lanes of 1, 2 and 4 bytes at `start`, into a slice that ends at the stored lanes (the lane
// loop stores exactly), one element before the vector's lanes from the start, at them (whole steps), and
// after them.
fn stored_all<const N: usize>(m: u64, start: usize) {
    let count = (m & (1u64 << N as u64) - 1).count_ones();
    for len in [start + count, start + N - 1, start + N, 24usize] {
        if len < start + count {
            continue;
        }
        assert(stored::<u8, N>(m, start, len), "lanes of 1 byte");
        assert(stored::<u16, N>(m, start, len), "lanes of 2 bytes");
        assert(stored::<i32, N>(m, start, len), "lanes of 4 bytes");
        assert(stored::<f32, N>(m, start, len), "float lanes of 4 bytes");
    }
}

// `stored_all` for lanes of 8 bytes, of at most 8 lanes.
fn stored_wide<const N: usize>(m: u64, start: usize) {
    let count = (m & (1u64 << N as u64) - 1).count_ones();
    for len in [start + count, start + N - 1, start + N, 24usize] {
        if len < start + count {
            continue;
        }
        assert(stored::<i64, N>(m, start, len), "lanes of 8 bytes");
        assert(stored::<f64, N>(m, start, len), "float lanes of 8 bytes");
    }
}

// Every mask of 2, 4 and 8 lanes and 256 masks of 16, from the slice's start and inside it.
@test
fn compress_store_of_every_mask_changes_nothing_outside_its_window() {
    for m in 0..256u64 {
        for start in [0usize, 1, 5] {
            if m < 4 {
                stored_all::<2>(m, start);
                stored_wide::<2>(m, start);
            }
            if m < 16 {
                stored_all::<4>(m, start);
                stored_wide::<4>(m, start);
            }
            stored_all::<8>(m, start);
            stored_wide::<8>(m, start);
            stored_all::<16>(m | (m * 73 & 255 ^ 0xA5) << 8, start);
        }
    }
}

// Mask bits `m` of `n` lanes without their highest set bits past `room` of them.
const fn fitted(m: u64, n: usize, room: usize) u64 {
    let mut r = m & (1u64 << n as u64) - 1;
    for i in 0..n {
        if r.count_ones() <= room {
            break;
        }
        r &= ~(1u64 << (n - 1 - i) as u64);
    }
    return r;
}

// `stored` of `N` lanes of `T` into every destination of 0 to `2 * N` elements from every start in it,
// under masks whose count fits: none, the lowest and the highest lanes that fill the destination exactly
// (or every lane), and every second lane from lane 0 and from lane 1.
const fn stored_everywhere<T: SimdElement, const N: usize>() bool {
    let all = (1u64 << N as u64) - 1;
    for len in 0..2 * N + 1 {
        for start in 0..len + 1 {
            let room = (len - start).min(N);
            let high = all & ~((1u64 << (N - room) as u64) - 1);
            for m in [0u64, fitted(all, N, room), high, fitted(0x5555, N, room), fitted(0xAAAA, N, room)] {
                if !stored::<T, N>(m, start, len) {
                    return false;
                }
            }
        }
    }
    return true;
}

// The end of the slice and slices shorter than the vector: whole steps where a step's lanes follow the
// packed ones, the halves of 32-byte steps, the lane loop where the packed lanes end the slice.
@test
fn compress_store_fits_every_destination_and_start() {
    assert(
        stored_everywhere::<f32, 16>() && stored_everywhere::<i32, 8>() && stored_everywhere::<f32, 4>(),
        "lanes of 4 bytes",
    );
    assert(
        stored_everywhere::<i64, 4>() && stored_everywhere::<f64, 8>() && stored_everywhere::<i64, 2>(),
        "lanes of 8 bytes",
    );
    assert(stored_everywhere::<u16, 16>() && stored_everywhere::<u16, 8>(), "lanes of 2 bytes");
    assert(stored_everywhere::<u8, 16>() && stored_everywhere::<u8, 8>(), "lanes of 1 byte");
}

@noinline
const fn gather_mix(x: []f32, idx: []u32) [f32; 16] {
    let all = Mask::<16>::splat(true);
    let some = Mask::<16>::from_bits(0x0F0F).unwrap();
    let mut acc = Simd::<f32, 16>::splat(0.0);
    let mut i: usize = 0;
    while i + 16 <= idx.len() {
        let ix = simd::load::<u32, 16>(idx, i);
        acc = acc + unsafe simd::gather_unchecked(x, ix, all, Simd::<f32, 16>::splat(0.0));
        acc = acc + unsafe simd::gather_unchecked(x, ix, some, Simd::<f32, 16>::splat(1000.0));
        i += 16;
    }
    return acc.to_array();
}

@test
fn unchecked_gathers_load_each_active_lane() {
    let mut x = Vector::<f32>::new();
    let mut ix = Vector::<u32>::new();
    for k in 0..256usize {
        x.push((k % 13) as f32);
        ix.push((k * 97 % 256) as u32);
    }
    let mut want: [f32; 16] = [0.0; 16];
    for k in 0..256usize {
        let lane = k % 16;
        let e = x[ix[k] as usize];
        want[lane] += e + if (0x0F0Fu32 >> lane as u32 & 1) != 0 {
            e
        } else {
            1000.0
        };
    }
    let got = gather_mix(x[0..256], ix[0..256]);
    for lane in 0..16usize {
        assert(got[lane] == want[lane], "each gathered lane matches");
    }
}

// Whether lane `j` of `g` is element `(7j + 3) % 32` of the gathered slice (3 times its place plus 1) where
// `m` has it, else the fallback's `100 + j`.
const fn lanes_are<T: SimdElement, const N: usize>(g: Simd<T, N>, m: u64) bool {
    let a = g.cast::<i32>().to_array();
    for j in 0..N {
        let want = if (m >> j as u64 & 1) != 0 {
            3 * (j as i32 * 7 + 3 & 31) + 1
        } else {
            100 + j as i32
        };
        if a[j] != want {
            return false;
        }
    }
    return true;
}

// Gathers of `N` lanes of `T` from 32 elements by 4-byte indices: unchecked under the masks of every lane
// and of some lanes (constants: the lanes load, `lir::opt` `gather_lanes`) and under the run-time mask `rt`
// (lanes and indices of different widths split into different numbers of registers: `lir::wide` keeps
// that gather whole), checked under the mask of every lane and under `rt` (one range test, `lir::lower`
// `gather_checked`).
@noinline
const fn gathered<T: SimdElement, const N: usize>(rt: u64) bool {
    let mut x = [simd::iota::<T, 2>()[0]; 32];
    for c in 0..4usize {
        simd::store(
            x,
            8 * c,
            (simd::iota::<i32, 8>() * Simd::<i32, 8>::splat(3) + Simd::<i32, 8>::splat(24 * c as i32 + 1)).cast::<T>(),
        );
    }
    let ix = simd::iota::<u32, N>() * Simd::<u32, N>::splat(7) + Simd::<u32, N>::splat(3) & Simd::<u32, N>::splat(31);
    let fb = (simd::iota::<i32, N>() + Simd::<i32, N>::splat(100)).cast::<T>();
    let some: u64 = 0xA5A5A5A5A5A5A5A5 & (1u64 << N as u64) - 1;
    let all = (1u64 << N as u64) - 1;
    let ga = unsafe simd::gather_unchecked(x, ix, Mask::<N>::splat(true), fb);
    let gs = unsafe simd::gather_unchecked(x, ix, Mask::<N>::from_bits_truncate(0xA5A5A5A5A5A5A5A5), fb);
    let gc = simd::gather(x, ix, Mask::<N>::splat(true), fb);
    let gr = simd::gather(x, ix, Mask::<N>::from_bits_truncate(rt), fb);
    let gu = unsafe simd::gather_unchecked(x, ix, Mask::<N>::from_bits_truncate(rt), fb);
    let consts = lanes_are(ga, all) && lanes_are(gs, some) && lanes_are(gc, all);
    return consts && lanes_are(gr, rt & all) && lanes_are(gu, rt & all);
}

// `gathered` through 8-byte indices, of at most 8 lanes.
@noinline
const fn gathered_wide<T: SimdElement, const N: usize>(rt: u64) bool {
    let mut x = [simd::iota::<T, 2>()[0]; 32];
    for c in 0..4usize {
        simd::store(
            x,
            8 * c,
            (simd::iota::<i32, 8>() * Simd::<i32, 8>::splat(3) + Simd::<i32, 8>::splat(24 * c as i32 + 1)).cast::<T>(),
        );
    }
    let ix = (simd::iota::<u32, N>() * Simd::<u32, N>::splat(7) + Simd::<u32, N>::splat(3) & Simd::<u32, N>::splat(31)).cast::<
        u64
    >();
    let fb = (simd::iota::<i32, N>() + Simd::<i32, N>::splat(100)).cast::<T>();
    let all = (1u64 << N as u64) - 1;
    let ga = unsafe simd::gather_unchecked(x, ix, Mask::<N>::splat(true), fb);
    let gr = simd::gather(x, ix, Mask::<N>::from_bits_truncate(rt), fb);
    return lanes_are(ga, all) && lanes_are(gr, rt & all);
}

// Every lane size, integer and float, from 2 to 16 lanes: one to four chunks of 16 bytes, and a chunk of
// fewer.
@test
fn gathers_of_every_lane_size_give_their_lanes() {
    for rt in [0u64, 0xFFFF, 0x1234, 0x8421] {
        assert(gathered::<u8, 16>(rt) && gathered::<u8, 4>(rt), "lanes of 1 byte");
        assert(gathered::<u16, 8>(rt) && gathered::<u16, 16>(rt) && gathered::<u16, 2>(rt), "lanes of 2 bytes");
        assert(gathered::<i32, 4>(rt) && gathered::<i32, 16>(rt) && gathered::<i32, 2>(rt), "lanes of 4 bytes");
        assert(gathered::<f32, 4>(rt) && gathered::<f32, 8>(rt) && gathered::<f32, 16>(rt), "float lanes of 4 bytes");
        assert(gathered::<i64, 2>(rt) && gathered::<i64, 8>(rt), "lanes of 8 bytes");
        assert(gathered::<f64, 2>(rt) && gathered::<f64, 4>(rt), "float lanes of 8 bytes");
        assert(
            gathered_wide::<f32, 4>(rt) && gathered_wide::<i64, 8>(rt) && gathered_wide::<u16, 8>(rt),
            "8-byte indices",
        );
    }
}

@noinline
const fn tree16(x: []f32) f32 {
    return simd::reduce_add_tree(simd::load::<f32, 16>(x, 0));
}

@noinline
const fn tree2(x: []f64) f64 {
    return simd::reduce_add_tree(simd::load::<f64, 2>(x, 0));
}

// A float sum by halves in registers (arm64 EXT, FADD and FADDP): the lanes pair as the halving defines
// (12.0), separating halving from left-to-right ordered summation (3.0) and adjacent-pair summation (0.0).
@test
fn a_tree_sum_adds_by_halves() {
    let x: [f32; 16] = [1.0e8, 1.0, 1.0, 1.0, -1.0e8, 1.0, 1.0, 1.0, -1.0e8, 1.0, 1.0, 1.0, 1.0e8, 1.0, 1.0, 1.0];
    let mut w: [f32; 16] = x;
    let mut h: usize = 8;
    while h >= 1 {
        for k in 0..h {
            w[k] = w[k] + w[k + h];
        }
        h /= 2;
    }
    let mut ord: f32 = -0.0;
    for k in 0..16usize {
        ord = ord + x[k];
    }
    let mut pairs: [f32; 16] = x;
    let mut plen: usize = 16;
    while plen > 1 {
        for k in 0..plen / 2 {
            pairs[k] = pairs[2 * k] + pairs[2 * k + 1];
        }
        plen /= 2;
    }
    assert(w[0] == 12.0 && ord == 3.0 && pairs[0] == 0.0, "the input separates halving, ordered, and pair sums");
    assert(tree16(x[0..16]).to_bits() == w[0].to_bits(), "16 f32 lanes by halves");
    let d: [f64; 2] = [0.1, 0.2];
    assert(tree2(d[0..2]).to_bits() == (0.1f64 + 0.2f64).to_bits(), "2 f64 lanes");
}

// The lane operations each backend computes by one intrinsic, which the optimizer makes the vector
// operation (`lir::opt` `lane_call`): `out` takes the sum, difference, product, `and`, `or` and `xor` of
// the first lanes of `a` and `b`, one vector after the other.
@noinline
const fn int_lanes_u8(a: []u8, b: []u8, out: []mut u8) {
    let (x, y) = (simd::load::<u8, 16>(a, 0), simd::load::<u8, 16>(b, 0));
    simd::store(out, 0, x.wrapping_add(y));
    simd::store(out, 16, x.wrapping_sub(y));
    simd::store(out, 32, x.wrapping_mul(y));
    simd::store(out, 48, x & y);
    simd::store(out, 64, x | y);
    simd::store(out, 80, x ^ y);
}

@noinline
const fn int_lanes_u16(a: []u16, b: []u16, out: []mut u16) {
    let (x, y) = (simd::load::<u16, 4>(a, 0), simd::load::<u16, 4>(b, 0));
    simd::store(out, 0, x.wrapping_add(y));
    simd::store(out, 4, x.wrapping_sub(y));
    simd::store(out, 8, x.wrapping_mul(y));
    simd::store(out, 12, x & y);
    simd::store(out, 16, x | y);
    simd::store(out, 20, x ^ y);
}

@noinline
const fn int_lanes_u32(a: []u32, b: []u32, out: []mut u32) {
    let (x, y) = (simd::load::<u32, 4>(a, 0), simd::load::<u32, 4>(b, 0));
    simd::store(out, 0, x.wrapping_add(y));
    simd::store(out, 4, x.wrapping_sub(y));
    simd::store(out, 8, x.wrapping_mul(y));
    simd::store(out, 12, x & y);
    simd::store(out, 16, x | y);
    simd::store(out, 20, x ^ y);
}

@noinline
const fn int_lanes_u64(a: []u64, b: []u64, out: []mut u64) {
    let (x, y) = (simd::load::<u64, 2>(a, 0), simd::load::<u64, 2>(b, 0));
    simd::store(out, 0, x.wrapping_add(y));
    simd::store(out, 2, x.wrapping_sub(y));
    simd::store(out, 4, x.wrapping_mul(y));
    simd::store(out, 6, x & y);
    simd::store(out, 8, x | y);
    simd::store(out, 10, x ^ y);
}

// The sum, difference, product and quotient of the first 4 lanes of `a` and `b` and the square root of
// those of `b`.
@noinline
const fn float_lanes(a: []f32, b: []f32, out: []mut f32) {
    let (x, y) = (simd::load::<f32, 4>(a, 0), simd::load::<f32, 4>(b, 0));
    simd::store(out, 0, x + y);
    simd::store(out, 4, x - y);
    simd::store(out, 8, x * y);
    simd::store(out, 12, x / y);
    simd::store(out, 16, y.sqrt());
}

// Lane arithmetic at the edges of each lane type: an integer sum, difference and product wrap in their
// own lane (16 lanes of a byte, 4 of 16 bits in a vector of 8 bytes, 4 of 32 bits, 2 of 64), the bitwise
// operations take every bit, and the float operations round, overflow to an infinity and keep a zero's
// sign as the scalar ones do.
@test
fn lane_arithmetic_wraps_and_rounds_as_scalars_do() {
    let edges: [u64; 8] = [0, 1, 0x7F, 0x80, 0xFF, 0x7FFF, 0xFFFF_FFFF, 0xFFFF_FFFF_FFFF_FFFF];
    let mut s: u64 = 5;
    let (mut a8, mut b8, mut o8) = (Vector::<u8>::new(), Vector::<u8>::new(), Vector::<u8>::new());
    let (mut a16, mut b16, mut o16) = (Vector::<u16>::new(), Vector::<u16>::new(), Vector::<u16>::new());
    let (mut a32, mut b32, mut o32) = (Vector::<u32>::new(), Vector::<u32>::new(), Vector::<u32>::new());
    let (mut a64, mut b64, mut o64) = (Vector::<u64>::new(), Vector::<u64>::new(), Vector::<u64>::new());
    for k in 0..16usize {
        // An edge value with a random one, in both orders.
        let (e, r) = (edges[k % 8], next(&mut s) << 31 ^ next(&mut s));
        let (p, q) = if k < 8 {
            (e, r)
        } else {
            (r, e << k as u64 % 5 * 8)
        };
        a8.push(p as u8);
        b8.push(q as u8);
        a16.push((p >> k as u64 % 2 * 8) as u16);
        b16.push(q as u16);
        a32.push((p >> k as u64 % 4 * 8) as u32);
        b32.push(q as u32);
        a64.push(p);
        b64.push(q);
    }
    for _ in 0..96usize {
        o8.push(0);
        o16.push(0);
        o32.push(0);
        o64.push(0);
    }
    int_lanes_u8(a8[0..16], b8[0..16], o8[0..96]);
    for k in 0..16usize {
        let (p, q) = (a8[k], b8[k]);
        let want: [u8; 6] = [p.wrapping_add(q), p.wrapping_sub(q), p.wrapping_mul(q), p & q, p | q, p ^ q];
        for j in 0..6usize {
            assert(o8[j * 16 + k] == want[j], "8-bit lanes");
        }
    }
    // Each window of the edge values.
    for at in 0..13usize {
        int_lanes_u16(a16[at..at + 4], b16[at..at + 4], o16[0..24]);
        int_lanes_u32(a32[at..at + 4], b32[at..at + 4], o32[0..24]);
        int_lanes_u64(a64[at..at + 2], b64[at..at + 2], o64[0..12]);
        for k in 0..4usize {
            let (p, q) = (a16[at + k], b16[at + k]);
            let want: [u16; 6] = [p.wrapping_add(q), p.wrapping_sub(q), p.wrapping_mul(q), p & q, p | q, p ^ q];
            let (u, v) = (a32[at + k], b32[at + k]);
            let wide: [u32; 6] = [u.wrapping_add(v), u.wrapping_sub(v), u.wrapping_mul(v), u & v, u | v, u ^ v];
            for j in 0..6usize {
                assert(o16[j * 4 + k] == want[j], "16-bit lanes");
                assert(o32[j * 4 + k] == wide[j], "32-bit lanes");
            }
        }
        for k in 0..2usize {
            let (p, q) = (a64[at + k], b64[at + k]);
            let want: [u64; 6] = [p.wrapping_add(q), p.wrapping_sub(q), p.wrapping_mul(q), p & q, p | q, p ^ q];
            for j in 0..6usize {
                assert(o64[j * 2 + k] == want[j], "64-bit lanes");
            }
        }
    }
    let fa: [f32; 8] = [1.5, -0.0, 3.0e38, 1.0e-40, -7.25, 0.1, 16777217.0, -3.0e38];
    let fb: [f32; 8] = [3.0, 7.0, 3.0e38, 2.0, 0.1, 0.2, 1.0e-30, 3.0e38];
    let mut of: [f32; 20] = [0.0; 20];
    for at in 0..5usize {
        float_lanes(fa[at..at + 4], fb[at..at + 4], of[0..20]);
        for k in 0..4usize {
            let (p, q) = (fa[at + k], fb[at + k]);
            let want: [f32; 5] = [p + q, p - q, p * q, p / q, q.sqrt()];
            for j in 0..5usize {
                assert(of[j * 4 + k].to_bits() == want[j].to_bits(), "float lanes");
            }
        }
    }
}
