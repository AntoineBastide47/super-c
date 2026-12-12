// Runtime tests for `Distinct<T>`, `DisjointRanges<T>`, and provably disjoint `parallel for` writes.
import std::parallel::disjoint as dj;
import std::parallel::runtime as rt;

struct Pair {
    x: i64,
    y: i64,
}

fn fill_via_ref_param(out: &mut Vector<i64>, base: usize, count: usize) {
    parallel for i in 0..count {
        out[base + i] = i as i64 * 3 + 7;
    }
}

@test
fn distinct_and_disjoint_ranges_constructors() {
    let mut good = Vector::<usize>::new();
    good.push(5);
    good.push(1);
    good.push(3);
    good.push(0);
    let d_opt = dj::Distinct::<usize>::check(good);
    assert(d_opt.is_some(), "distinct elements accepted");
    let d = d_opt.unwrap();
    assert(d.len() == 4, "distinct len");
    assert(!d.is_empty(), "distinct non-empty");
    // Must preserve caller order.
    assert(d[0] == 5 && d[1] == 1 && d[2] == 3 && d[3] == 0, "distinct preserves order");

    let mut dup = Vector::<usize>::new();
    dup.push(2);
    dup.push(7);
    dup.push(2);
    assert(dj::Distinct::<usize>::check(dup).is_none(), "duplicates rejected");

    let mut rgood = Vector::<(usize, usize)>::new();
    rgood.push((8, 12));
    rgood.push((0, 4));
    rgood.push((4, 4)); // empty range overlaps nothing
    rgood.push((4, 8)); // adjacent [0,4) and [4,8) are disjoint
    let r_opt = dj::DisjointRanges::<usize>::check(rgood);
    assert(r_opt.is_some(), "disjoint and adjacent ranges accepted");
    let r = r_opt.unwrap();
    assert(r.len() == 4, "ranges len");
    assert(r[0].0 == 8 && r[0].1 == 12, "ranges preserve order");

    let mut roverlap = Vector::<(usize, usize)>::new();
    roverlap.push((0, 5));
    roverlap.push((4, 8));
    assert(dj::DisjointRanges::<usize>::check(roverlap).is_none(), "overlapping ranges rejected");

    let mut rinv = Vector::<(usize, usize)>::new();
    rinv.push((5, 3));
    assert(dj::DisjointRanges::<usize>::check(rinv).is_none(), "inverted range rejected");
}

@test
fn parfor_affine_and_strided_writes() {
    let n: usize = 256;
    let mut v = Vector::<i64>::new();
    for _ in 0..n {
        v.push(1);
    }

    // Direct `out[i]`, read-modify-write, and compound assignment.
    parallel for i in 0..n {
        v[i] = v[i] + i as i64 * 2;
        v[i] += 10;
    }
    for i in 0..n {
        assert(v[i] == 11 + i as i64 * 2, "affine r/m/w mismatch");
    }

    // Strided writes: `2*i` and `2*i + 1` inside same iteration.
    let pairs: usize = 128;
    let mut strided = Vector::<i64>::new();
    for _ in 0..pairs * 2 {
        strided.push(0);
    }
    parallel for i in 0..pairs {
        strided[2 * i] = i as i64 * 10;
        strided[2 * i + 1] = i as i64 * 10 + 1;
    }
    for i in 0..pairs {
        assert(strided[2 * i] == i as i64 * 10, "even stride mismatch");
        assert(strided[2 * i + 1] == i as i64 * 10 + 1, "odd stride mismatch");
    }

    // Reverse affine writes `n - 1 - i` into `Array<i64, 64>`.
    let mut arr = Array::<i64, 64>::filled(&0i64);
    let len_a: usize = 64;
    parallel for i in 0..len_a {
        arr[len_a - 1 - i] = i as i64;
    }
    for i in 0..len_a {
        assert(arr[len_a - 1 - i] == i as i64, "reverse affine array mismatch");
    }

    // Struct field writes `pts[i].x = ...`.
    let mut pts = Vector::<Pair>::new();
    for _ in 0..128 {
        pts.push(Pair { x: 0, y: 0 });
    }
    parallel for i in 0..128usize {
        pts[i].x = i as i64;
        pts[i].y = -(i as i64);
    }
    for i in 0..128usize {
        assert(pts[i].x == i as i64 && pts[i].y == -(i as i64), "struct field write mismatch");
    }

    // SliceMut and `&mut Vector<i64>` parameter writes with invariant base offset.
    let mut slice_buf = Vector::<i64>::new();
    for _ in 0..100 {
        slice_buf.push(0);
    }
    {
        let mut s = slice_buf.as_mut_slice();
        parallel for i in 0..50usize {
            s[i] = i as i64 + 100;
        }
    }
    fill_via_ref_param(&mut slice_buf, 50, 50);
    for i in 0..50usize {
        assert(slice_buf[i] == i as i64 + 100, "SliceMut write mismatch");
        assert(slice_buf[50 + i] == i as i64 * 3 + 7, "ref param offset write mismatch");
    }
    rt::shutdown();
}

@test
fn parfor_tiled_distinct_and_disjoint_ranges() {
    // 1. Tiled with literal stride == width and width < stride.
    let tiles: usize = 32;
    let mut buf = Vector::<i64>::new();
    for _ in 0..tiles * 4 {
        buf.push(-1);
    }
    parallel for i in 0..tiles {
        for j in 0..3usize {
            buf[i * 4 + j] = i as i64 * 100 + j as i64;
        }
    }
    for i in 0..tiles {
        for j in 0..3usize {
            assert(buf[i * 4 + j] == i as i64 * 100 + j as i64, "tiled literal write mismatch");
        }
        assert(buf[i * 4 + 3] == -1, "untouched lane stayed -1");
    }

    // 2. Tiled with loop-invariant variable stride == width.
    let tile_w: usize = 8;
    let mut vbuf = Vector::<i64>::new();
    for _ in 0..tiles * tile_w {
        vbuf.push(0);
    }
    parallel for i in 0..tiles {
        for j in 0..tile_w {
            vbuf[i * tile_w + j] = i as i64 * 10 + j as i64;
        }
    }
    for i in 0..tiles {
        for j in 0..tile_w {
            assert(vbuf[i * tile_w + j] == i as i64 * 10 + j as i64, "tiled var write mismatch");
        }
    }

    // 3. `Distinct<usize>` scatter in `parallel for` (direct `out[d[i]]` and `let k = d[i]; out[k]`).
    let m: usize = 64;
    let mut perm = Vector::<usize>::new();
    for i in 0..m {
        perm.push((i * 17 + 5) % m); // gcd(17, 64) == 1 -> permutation
    }
    let dist = dj::Distinct::<usize>::check(perm).unwrap();
    let mut out1 = Vector::<i64>::new();
    let mut out2 = Vector::<i64>::new();
    for _ in 0..m {
        out1.push(0);
        out2.push(0);
    }
    parallel for i in 0..dist.len() {
        out1[dist[i]] = i as i64 + 1;
        let k = dist[i];
        out2[k] = i as i64 * 2 + 3;
    }
    for i in 0..m {
        assert(out1[dist[i]] == i as i64 + 1, "distinct direct scatter mismatch");
        assert(out2[dist[i]] == i as i64 * 2 + 3, "distinct local scatter mismatch");
    }

    // 4. `DisjointRanges<usize>` in `parallel for` (tuple destructure, tuple var, and direct `.0..r.1`).
    let mut rvec = Vector::<(usize, usize)>::new();
    rvec.push((0, 10));
    rvec.push((15, 35));
    rvec.push((35, 50));
    rvec.push((60, 64));
    let ranges = dj::DisjointRanges::<usize>::check(rvec).unwrap();
    let mut rbuf1 = Vector::<i64>::new();
    let mut rbuf2 = Vector::<i64>::new();
    let mut rbuf3 = Vector::<i64>::new();
    for _ in 0..64 {
        rbuf1.push(-1);
        rbuf2.push(-1);
        rbuf3.push(-1);
    }
    parallel for i in 0..ranges.len() {
        let (lo, hi) = ranges[i];
        for j in lo..hi {
            rbuf1[j] = i as i64 + 10;
        }
        let r = ranges[i];
        for j in r.0..r.1 {
            rbuf2[j] = i as i64 + 20;
        }
        for j in ranges[i].0..ranges[i].1 {
            rbuf3[j] = i as i64 + 30;
        }
    }
    for i in 0..ranges.len() {
        let (lo, hi) = ranges[i];
        for j in lo..hi {
            assert(rbuf1[j] == i as i64 + 10, "ranges destructure mismatch");
            assert(rbuf2[j] == i as i64 + 20, "ranges tuple var mismatch");
            assert(rbuf3[j] == i as i64 + 30, "ranges field access mismatch");
        }
    }
    assert(rbuf1[12] == -1 && rbuf2[55] == -1, "gaps between ranges untouched");

    // 5. High-level combinators `scatter`, `for_ranges`, `for_tiles`.
    let mut cbuf = Vector::<i64>::new();
    for _ in 0..m {
        cbuf.push(0);
    }
    {
        let mut s = cbuf.as_mut_slice();
        dj::scatter(&mut s, &dist, |i| i as i64 + 50);
    }
    for i in 0..m {
        assert(cbuf[dist[i]] == i as i64 + 50, "scatter combinator mismatch");
    }
    {
        let mut s = cbuf.as_mut_slice();
        dj::for_ranges(
            &mut s,
            &ranges,
            |i, sub| {
                let msub = sub;
                for j in 0..msub.len() {
                    msub[j] = i as i64 + 100;
                }
            },
        );
    }
    for i in 0..ranges.len() {
        let (lo, hi) = ranges[i];
        for j in lo..hi {
            assert(cbuf[j] == i as i64 + 100, "for_ranges combinator mismatch");
        }
    }
    {
        let mut s = cbuf.as_mut_slice();
        dj::for_tiles(
            &mut s,
            8,
            8,
            4,
            |tile, sub| {
                let msub = sub;
                for j in 0..msub.len() {
                    msub[j] = tile as i64 * 1000 + j as i64;
                }
            },
        );
    }
    for tile in 0..8usize {
        for j in 0..4usize {
            assert(cbuf[tile * 8 + j] == tile as i64 * 1000 + j as i64, "for_tiles combinator mismatch");
        }
    }
    rt::shutdown();
}
