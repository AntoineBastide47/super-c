// Head-to-head compression benchmark (Super-C std::compress): checksums, LZ4, DEFLATE, zlib, gzip, Zstd.
import std::compress::checksum as ck;
import std::compress::deflate as deflate;
import std::compress::error as cerr;
import std::compress::gzip as gzip;
import std::compress::lz4 as lz4;
import std::compress::zlib as zlib;
import std::compress::zstd as zstd;
import std::platform::clock as clock;
import stdio;
import stdlib;

const fn fnv64(data: []u8) u64 {
    let mut h: u64 = 0xCBF29CE484222325;
    for i in 0..data.len() {
        h ^= data[i];
        h = h.wrapping_mul(0x100000001B3);
    }
    return h;
}

const fn sort_f64(a: &mut Vector<f64>) {
    let n = a.len();
    for i in 1..n {
        let key = a[i];
        let mut j = i;
        while j > 0 && a[j - 1] > key {
            a[j] = a[j - 1];
            j -= 1;
        }
        a[j] = key;
    }
}

fn report(algo: str, raw_len: usize, comp_len: usize, times: &mut Vector<f64>, ck_val: u64) {
    sort_f64(times);
    let med_ns = times[times.len() / 2];
    let min_ns = times[0];
    let mb = raw_len as f64 / (1024.0 * 1024.0);
    let med_mbs = mb / (med_ns * 1e-9);
    let peak_mbs = mb / (min_ns * 1e-9);
    let ratio = if comp_len != 0 {
        raw_len as f64 / comp_len as f64
    } else {
        0.0
    };
    println("ROW\tSuper-C\t{}\t{:.3}\t{:.3}\t{:.4}\t{:016x}", algo, med_mbs, peak_mbs, ratio, ck_val);
}

fn read_file_bytes(path: str) Vector<u8> {
    let f = stdio::fopen(path, "rb");
    if f == null {
        eprintln("failed to open input file");
        unsafe stdlib::exit(1);
    }
    let _ = unsafe stdio::fseek(f, 0, stdio::SEEK_END);
    let sz = unsafe stdio::ftell(f);
    let _ = unsafe stdio::fseek(f, 0, stdio::SEEK_SET);
    let n = sz as usize;
    let mut buf = Vector::<u8>::new();
    buf.resize_default(n);
    if n > 0 {
        let got = unsafe stdio::fread(buf.as_mut_ptr(), 1, n, f);
        if got != n {
            eprintln("short read on input file");
            unsafe stdlib::exit(1);
        }
    }
    let _ = unsafe stdio::fclose(f);
    return buf;
}

fn run_mem_lane(lane: str, raw: []u8, want_ck: u64) i32 {
    let n = raw.len();
    if lane == "lz4-block-fast comp" || lane == "lz4-block-fast decomp" {
        let mut lz4_comp = lz4::Lz4Compressor::new();
        let mut comp = Vector::<u8>::with_capacity(lz4::compress_block_bound(n) + 64);
        lz4_comp.compress_block_into(raw, &mut comp);
        if lane == "lz4-block-fast decomp" {
            let mut dec = Vector::<u8>::with_capacity(n + 64);
            let _ = lz4::decompress_block_into(&comp, n, &mut dec).unwrap();
            if fnv64(&dec) != want_ck {
                return 1;
            }
        }
        return 0;
    }
    if lane == "lz4-frame comp" || lane == "lz4-frame decomp" {
        let fopts = lz4::FrameOptions::default();
        let mut fbuf = Vector::<u8>::with_capacity(n + 65536);
        lz4::compress_frame_into(raw, &fopts, &mut fbuf);
        if lane == "lz4-frame decomp" {
            let mut dec = Vector::<u8>::with_capacity(n + 64);
            let _ = lz4::decompress_frame_into(&fbuf, cerr::DecodeLimits::unlimited(), &mut dec).unwrap();
            if fnv64(&dec) != want_ck {
                return 1;
            }
        }
        return 0;
    }
    if lane == "deflate-L6 comp" || lane == "deflate-L6 inflate" {
        let mut dcomp = deflate::DeflateCompressor::new();
        let mut comp = Vector::<u8>::with_capacity(n + 65536);
        dcomp.compress_into(raw, 6, &mut comp);
        if lane == "deflate-L6 inflate" {
            let mut ddec = deflate::InflateDecompressor::new();
            let mut dec = Vector::<u8>::with_capacity(n + 64);
            let _ = ddec.decompress_into(&comp, &mut dec, cerr::DecodeLimits::unlimited()).unwrap();
            if fnv64(&dec) != want_ck {
                return 1;
            }
        }
        return 0;
    }
    if lane == "gzip-L6 comp" || lane == "gzip-L6 decomp" {
        let mut gcomp = gzip::GzipCompressor::new();
        let mut comp = Vector::<u8>::with_capacity(n + 65536);
        gcomp.compress_into(raw, 6, &mut comp);
        if lane == "gzip-L6 decomp" {
            let mut gdec = gzip::GzipDecompressor::new();
            let mut dec = Vector::<u8>::with_capacity(n + 64);
            let _ = gdec.decompress_into(&comp, &mut dec, cerr::DecodeLimits::unlimited()).unwrap();
            if fnv64(&dec) != want_ck {
                return 1;
            }
        }
        return 0;
    }
    if lane == "zlib-L6 comp" || lane == "zlib-L6 decomp" {
        let mut zcomp = zlib::ZlibCompressor::new();
        let mut comp = Vector::<u8>::with_capacity(n + 65536);
        zcomp.compress_into(raw, 6, &mut comp);
        if lane == "zlib-L6 decomp" {
            let mut zdec = zlib::ZlibDecompressor::new();
            let mut dec = Vector::<u8>::with_capacity(n + 64);
            let _ = zdec.decompress_into(&comp, &mut dec, cerr::DecodeLimits::unlimited()).unwrap();
            if fnv64(&dec) != want_ck {
                return 1;
            }
        }
        return 0;
    }
    if lane == "zstd-L1 comp" || lane == "zstd-L1 decomp" || lane == "zstd-L3 comp" || lane == "zstd-L3 decomp" || lane == "zstd-L6 comp" || lane == "zstd-L6 decomp" {
        let lv: u32 = if lane.starts_with("zstd-L1") {
            1u32
        } else if lane.starts_with("zstd-L6") {
            6u32
        } else {
            3u32
        };
        let mut zcomp = zstd::ZstdCompressor::new();
        let mut comp = Vector::<u8>::with_capacity(n + 65536);
        let _ = zcomp.compress_into(raw, zstd::ZstdOptions::with_level(lv), None, &mut comp);
        if lane.ends_with("decomp") {
            let mut zdec = zstd::ZstdDecompressor::new();
            let mut dec = Vector::<u8>::with_capacity(n + 64);
            let _ = zdec.decompress_into(&comp, None, cerr::DecodeLimits::unlimited(), &mut dec).unwrap();
            if fnv64(&dec) != want_ck {
                return 1;
            }
        }
        return 0;
    }
    if lane == "zstd-parallel-L1 comp" || lane == "zstd-parallel-L3 comp" {
        let lv: u32 = if lane == "zstd-parallel-L1 comp" {
            1u32
        } else {
            3u32
        };
        let pz = zstd::compress_parallel(raw, zstd::ZstdOptions::with_level(lv), 0);
        if pz.len() == 0 {
            return 1;
        }
        return 0;
    }
    return 0;
}

fn main(args: Vector<str>) i32 {
    if args.len() < 2 {
        eprintln("usage: super_c <input-file> [iters]");
        return 1;
    }
    let raw = read_file_bytes(args[1]);
    let n = raw.len();
    let want_ck = fnv64(&raw);

    let mem_p = stdlib::getenv("SC_MEM_LANE");
    if mem_p != null {
        let lane = unsafe str::from_cstr(mem_p);
        if lane.len() > 0 {
            return run_mem_lane(lane, &raw, want_ck);
        }
    }

    let iters: usize = if args.len() >= 3 {
        args[2].parse_u64_radix(10).unwrap_or(15) as usize
    } else {
        15usize
    };
    let slow_iters: usize = if iters > 5 {
        5usize
    } else {
        iters
    };
    let mut times = Vector::<f64>::with_capacity(iters);

    // Checksums
    let mut sink: u32 = 0;
    times.clear();
    for i in 0..iters + 2 {
        let t0 = clock::monotonic_ns();
        let c = ck::crc32(0, &raw);
        let t1 = clock::monotonic_ns();
        sink ^= c;
        if i >= 2 {
            times.push((t1 - t0) as f64);
        }
    }
    report("crc32", n, n, &mut times, sink);

    sink = 0;
    times.clear();
    for i in 0..iters + 2 {
        let t0 = clock::monotonic_ns();
        let a = ck::adler32(1, &raw);
        let t1 = clock::monotonic_ns();
        sink ^= a;
        if i >= 2 {
            times.push((t1 - t0) as f64);
        }
    }
    report("adler32", n, n, &mut times, sink);

    sink = 0;
    times.clear();
    for i in 0..iters + 2 {
        let t0 = clock::monotonic_ns();
        let x = ck::xxh32(0, &raw);
        let t1 = clock::monotonic_ns();
        sink ^= x;
        if i >= 2 {
            times.push((t1 - t0) as f64);
        }
    }
    report("xxh32", n, n, &mut times, sink);

    let mut sink64: u64 = 0;
    times.clear();
    for i in 0..iters + 2 {
        let t0 = clock::monotonic_ns();
        let x = ck::xxh64(0, &raw);
        let t1 = clock::monotonic_ns();
        sink64 ^= x;
        if i >= 2 {
            times.push((t1 - t0) as f64);
        }
    }
    report("xxh64", n, n, &mut times, sink64);

    // LZ4 block fast (reusable compressor)
    let mut lz4_comp = lz4::Lz4Compressor::new();
    let mut comp = Vector::<u8>::with_capacity(lz4::compress_block_bound(n) + 64);
    let mut dec = Vector::<u8>::with_capacity(n + 64);
    times.clear();
    for i in 0..iters + 2 {
        comp.clear();
        let t0 = clock::monotonic_ns();
        lz4_comp.compress_block_into(&raw, &mut comp);
        let t1 = clock::monotonic_ns();
        if i >= 2 {
            times.push((t1 - t0) as f64);
        }
    }
    let lz4_sz = comp.len();
    let _ = lz4::decompress_block_into(&comp, n, &mut dec).unwrap();
    let ckv = fnv64(&dec);
    if ckv != want_ck {
        eprintln("FAILED: lz4 block fast checksum mismatch");
        return 1;
    }
    report("lz4-block-fast comp", n, lz4_sz, &mut times, ckv);

    times.clear();
    for i in 0..iters + 2 {
        dec.clear();
        let t0 = clock::monotonic_ns();
        let _ = lz4::decompress_block_into(&comp, n, &mut dec).unwrap();
        let t1 = clock::monotonic_ns();
        if i >= 2 {
            times.push((t1 - t0) as f64);
        }
    }
    report("lz4-block-fast decomp", n, lz4_sz, &mut times, fnv64(&dec));

    // LZ4 HC -9
    times.clear();
    for i in 0..slow_iters + 1 {
        comp.clear();
        let t0 = clock::monotonic_ns();
        lz4_comp.compress_block_hc_into(&raw, 9, &mut comp);
        let t1 = clock::monotonic_ns();
        if i >= 1 {
            times.push((t1 - t0) as f64);
        }
    }
    let hc9_sz = comp.len();
    dec.clear();
    let _ = lz4::decompress_block_into(&comp, n, &mut dec).unwrap();
    let hc9_ck = fnv64(&dec);
    if hc9_ck != want_ck {
        eprintln("FAILED: lz4 block hc9 checksum mismatch");
        return 1;
    }
    report("lz4-block-hc9 comp", n, hc9_sz, &mut times, hc9_ck);

    times.clear();
    for i in 0..iters + 2 {
        dec.clear();
        let t0 = clock::monotonic_ns();
        let _ = lz4::decompress_block_into(&comp, n, &mut dec).unwrap();
        let t1 = clock::monotonic_ns();
        if i >= 2 {
            times.push((t1 - t0) as f64);
        }
    }
    report("lz4-block-hc9 decomp", n, hc9_sz, &mut times, fnv64(&dec));

    // LZ4 frame serial, decomp & parallel
    let fopts = lz4::FrameOptions::default();
    let mut fbuf = Vector::<u8>::with_capacity(n + 65536);
    times.clear();
    for i in 0..iters + 2 {
        fbuf.clear();
        let t0 = clock::monotonic_ns();
        lz4::compress_frame_into(&raw, &fopts, &mut fbuf);
        let t1 = clock::monotonic_ns();
        if i >= 2 {
            times.push((t1 - t0) as f64);
        }
    }
    dec.clear();
    let _ = lz4::decompress_frame_into(&fbuf, cerr::DecodeLimits::unlimited(), &mut dec).unwrap();
    report("lz4-frame comp", n, fbuf.len(), &mut times, fnv64(&dec));

    times.clear();
    for i in 0..iters + 2 {
        dec.clear();
        let t0 = clock::monotonic_ns();
        let _ = lz4::decompress_frame_into(&fbuf, cerr::DecodeLimits::unlimited(), &mut dec).unwrap();
        let t1 = clock::monotonic_ns();
        if i >= 2 {
            times.push((t1 - t0) as f64);
        }
    }
    report("lz4-frame decomp", n, fbuf.len(), &mut times, fnv64(&dec));

    let mut pfbuf = Vector::<u8>::new();
    times.clear();
    for i in 0..iters + 2 {
        let t0 = clock::monotonic_ns();
        pfbuf = lz4::compress_frame_parallel(&raw, &fopts);
        let t1 = clock::monotonic_ns();
        if i >= 2 {
            times.push((t1 - t0) as f64);
        }
    }
    let pfdec = lz4::decompress_frame(&pfbuf).unwrap();
    report("lz4-frame-parallel comp", n, pfbuf.len(), &mut times, fnv64(&pfdec));

    let mut fopts256 = lz4::FrameOptions::default();
    fopts256.block_max_size = lz4::BlockMaxSize::Kb256;
    times.clear();
    for i in 0..iters + 2 {
        let t0 = clock::monotonic_ns();
        pfbuf = lz4::compress_frame_parallel(&raw, &fopts256);
        let t1 = clock::monotonic_ns();
        if i >= 2 {
            times.push((t1 - t0) as f64);
        }
    }
    let pfdec256 = lz4::decompress_frame(&pfbuf).unwrap();
    report("lz4-frame-par-256k comp", n, pfbuf.len(), &mut times, fnv64(&pfdec256));

    // DEFLATE L1, L6, L9, L12 + inflate
    let mut dcomp = deflate::DeflateCompressor::new();
    let mut ddec = deflate::InflateDecompressor::new();
    let levels: [u32; 4] = [1, 6, 9, 12];
    let lnames: [str; 4] = ["deflate-L1 comp", "deflate-L6 comp", "deflate-L9 comp", "deflate-L12 comp"];
    let mut d6_buf = Vector::<u8>::new();
    for li in 0..4usize {
        let lv = levels[li];
        let cnt = if lv >= 12 {
            3usize
        } else if lv >= 6 {
            slow_iters
        } else {
            iters
        };
        times.clear();
        for i in 0..cnt + 1 {
            comp.clear();
            let t0 = clock::monotonic_ns();
            dcomp.compress_into(&raw, lv, &mut comp);
            let t1 = clock::monotonic_ns();
            if i >= 1 {
                times.push((t1 - t0) as f64);
            }
        }
        dec.clear();
        let _ = ddec.decompress_into(&comp, &mut dec, cerr::DecodeLimits::unlimited()).unwrap();
        report(lnames[li], n, comp.len(), &mut times, fnv64(&dec));
        if lv == 6 {
            d6_buf.clear();
            d6_buf.extend_from_slice(&comp);
        }
    }

    times.clear();
    for i in 0..iters + 2 {
        dec.clear();
        let t0 = clock::monotonic_ns();
        let _ = ddec.decompress_into(&d6_buf, &mut dec, cerr::DecodeLimits::unlimited()).unwrap();
        let t1 = clock::monotonic_ns();
        if i >= 2 {
            times.push((t1 - t0) as f64);
        }
    }
    report("deflate-L6 inflate", n, d6_buf.len(), &mut times, fnv64(&dec));

    // gzip L6 + parallel L1 & L6
    let mut gz_comp = gzip::GzipCompressor::new();
    let mut gz_dec = gzip::GzipDecompressor::new();
    times.clear();
    for i in 0..slow_iters + 1 {
        comp.clear();
        let t0 = clock::monotonic_ns();
        gz_comp.compress_into(&raw, 6, &mut comp);
        let t1 = clock::monotonic_ns();
        if i >= 1 {
            times.push((t1 - t0) as f64);
        }
    }
    dec.clear();
    let _ = gz_dec.decompress_into(&comp, &mut dec, cerr::DecodeLimits::unlimited()).unwrap();
    report("gzip-L6 comp", n, comp.len(), &mut times, fnv64(&dec));

    times.clear();
    for i in 0..iters + 2 {
        dec.clear();
        let t0 = clock::monotonic_ns();
        let _ = gz_dec.decompress_into(&comp, &mut dec, cerr::DecodeLimits::unlimited()).unwrap();
        let t1 = clock::monotonic_ns();
        if i >= 2 {
            times.push((t1 - t0) as f64);
        }
    }
    report("gzip-L6 decomp", n, comp.len(), &mut times, fnv64(&dec));

    let mut pgz = Vector::<u8>::new();
    times.clear();
    for i in 0..iters + 2 {
        let t0 = clock::monotonic_ns();
        pgz = gzip::compress_parallel(&raw, 1);
        let t1 = clock::monotonic_ns();
        if i >= 2 {
            times.push((t1 - t0) as f64);
        }
    }
    dec.clear();
    let _ = gz_dec.decompress_into(&pgz, &mut dec, cerr::DecodeLimits::unlimited()).unwrap();
    report("gzip-parallel-L1 comp", n, pgz.len(), &mut times, fnv64(&dec));

    times.clear();
    for i in 0..slow_iters + 1 {
        let t0 = clock::monotonic_ns();
        pgz = gzip::compress_parallel(&raw, 6);
        let t1 = clock::monotonic_ns();
        if i >= 1 {
            times.push((t1 - t0) as f64);
        }
    }
    dec.clear();
    let _ = gz_dec.decompress_into(&pgz, &mut dec, cerr::DecodeLimits::unlimited()).unwrap();
    report("gzip-parallel-L6 comp", n, pgz.len(), &mut times, fnv64(&dec));

    // zlib L6
    let mut zl_comp = zlib::ZlibCompressor::new();
    let mut zl_dec = zlib::ZlibDecompressor::new();
    times.clear();
    for i in 0..slow_iters + 1 {
        comp.clear();
        let t0 = clock::monotonic_ns();
        zl_comp.compress_into(&raw, 6, &mut comp);
        let t1 = clock::monotonic_ns();
        if i >= 1 {
            times.push((t1 - t0) as f64);
        }
    }
    dec.clear();
    let _ = zl_dec.decompress_into(&comp, &mut dec, cerr::DecodeLimits::unlimited()).unwrap();
    report("zlib-L6 comp", n, comp.len(), &mut times, fnv64(&dec));

    times.clear();
    for i in 0..iters + 2 {
        dec.clear();
        let t0 = clock::monotonic_ns();
        let _ = zl_dec.decompress_into(&comp, &mut dec, cerr::DecodeLimits::unlimited()).unwrap();
        let t1 = clock::monotonic_ns();
        if i >= 2 {
            times.push((t1 - t0) as f64);
        }
    }
    report("zlib-L6 decomp", n, comp.len(), &mut times, fnv64(&dec));

    // Zstd L1, L3, L6, L9, L19 (comp + decomp) + parallel L1 & L3
    let mut zcomp = zstd::ZstdCompressor::new();
    let mut zdec = zstd::ZstdDecompressor::new();
    let zlevels: [u32; 5] = [1, 3, 6, 9, 19];
    let zcnames: [str; 5] = ["zstd-L1 comp", "zstd-L3 comp", "zstd-L6 comp", "zstd-L9 comp", "zstd-L19 comp"];
    let zdnames: [str; 5] = ["zstd-L1 decomp", "zstd-L3 decomp", "zstd-L6 decomp", "zstd-L9 decomp", "zstd-L19 decomp"];
    for li in 0..5usize {
        let lv = zlevels[li];
        let cnt: usize = if lv >= 19 {
            1usize
        } else if lv >= 6 {
            slow_iters
        } else {
            iters
        };
        let warm: usize = if lv >= 19 {
            0usize
        } else if lv >= 6 {
            1usize
        } else {
            2usize
        };
        let zopts = zstd::ZstdOptions::with_level(lv);
        times.clear();
        for i in 0..cnt + warm {
            comp.clear();
            let t0 = clock::monotonic_ns();
            let _ = zcomp.compress_into(&raw, zopts, None, &mut comp);
            let t1 = clock::monotonic_ns();
            if i >= warm {
                times.push((t1 - t0) as f64);
            }
        }
        dec.clear();
        let _ = zdec.decompress_into(&comp, None, cerr::DecodeLimits::unlimited(), &mut dec).unwrap();
        let zck = fnv64(&dec);
        if zck != want_ck {
            eprintln("FAILED: zstd checksum mismatch");
            return 1;
        }
        report(zcnames[li], n, comp.len(), &mut times, zck);

        times.clear();
        for i in 0..iters + 2 {
            dec.clear();
            let t0 = clock::monotonic_ns();
            let _ = zdec.decompress_into(&comp, None, cerr::DecodeLimits::unlimited(), &mut dec).unwrap();
            let t1 = clock::monotonic_ns();
            if i >= 2 {
                times.push((t1 - t0) as f64);
            }
        }
        report(zdnames[li], n, comp.len(), &mut times, fnv64(&dec));
    }

    let mut pz = Vector::<u8>::new();
    let pz_l1 = zstd::ZstdOptions::with_level(1);
    times.clear();
    for i in 0..iters + 2 {
        let t0 = clock::monotonic_ns();
        pz = zstd::compress_parallel(&raw, pz_l1, 0);
        let t1 = clock::monotonic_ns();
        if i >= 2 {
            times.push((t1 - t0) as f64);
        }
    }
    dec.clear();
    let _ = zdec.decompress_into(&pz, None, cerr::DecodeLimits::unlimited(), &mut dec).unwrap();
    report("zstd-parallel-L1 comp", n, pz.len(), &mut times, fnv64(&dec));

    let pz_l3 = zstd::ZstdOptions::with_level(3);
    times.clear();
    for i in 0..iters + 2 {
        let t0 = clock::monotonic_ns();
        pz = zstd::compress_parallel(&raw, pz_l3, 0);
        let t1 = clock::monotonic_ns();
        if i >= 2 {
            times.push((t1 - t0) as f64);
        }
    }
    dec.clear();
    let _ = zdec.decompress_into(&pz, None, cerr::DecodeLimits::unlimited(), &mut dec).unwrap();
    report("zstd-parallel-L3 comp", n, pz.len(), &mut times, fnv64(&dec));

    return 0;
}
