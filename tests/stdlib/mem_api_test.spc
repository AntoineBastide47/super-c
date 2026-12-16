// Pure stdlib tests for memory-hierarchy APIs (CTFE and LIR-evaluator compatible):
// 1. std::mem::cache (`CACHE_LINE_SIZE`, `DESTRUCTIVE_INTERFERENCE_SIZE`, `CachePadded<T>`)
// 2. std::mem::volatile (`Locality`, `prefetch_read`/`prefetch_write`, `copy_non_temporal`/`fill_non_temporal`)
// 3. std::simd (`load_nt`/`store_nt` 128-bit and 256-bit, runtime + CTFE)
// 4. std::cpu::topology pure sysfs parsers (`parse_size_text`, `parse_cpu_list`)

import std::mem::cache as cache;
import std::mem::volatile as vol;
import std::simd as simd;
import std::cpu::topology as topo;

@align(32)
struct AlignedF32x8 {
    pub data: [f32; 8],
}

const fn ctfe_simd_nt_roundtrip() f32 {
    let src: [f32; 4] = [1.5, 2.5, 3.5, 4.5];
    let mut dst: [f32; 4] = [0.0; 4];
    vol::prefetch_read(&src[0], vol::Locality::T0);
    vol::prefetch_write(&mut dst[0], vol::Locality::Nta);
    let v = unsafe simd::load_nt::<f32, 4>(&src[0]);
    let w = v + Simd::<f32, 4>::splat(10.0);
    unsafe simd::store_nt::<f32, 4>(&mut dst[0], w);
    simd::sfence();
    vol::sfence();
    return dst[0] + dst[1] + dst[2] + dst[3];
}

const CTFE_NT_SUM: f32 = ctfe_simd_nt_roundtrip();

@test
fn cache_line_constants_and_cache_padded() {
    assert_eq(cache::DESTRUCTIVE_INTERFERENCE_SIZE, cache::CACHE_LINE_SIZE);
    assert_eq(cache::CONSTRUCTIVE_INTERFERENCE_SIZE, cache::CACHE_LINE_SIZE);
    assert(cache::CACHE_LINE_SIZE == 64 || cache::CACHE_LINE_SIZE == 128, "cache line is 64 or 128");
    assert_eq(alignof(cache::CachePadded<u64>), cache::CACHE_LINE_SIZE);
    assert_eq(sizeof(cache::CachePadded<u64>), cache::CACHE_LINE_SIZE);

    let mut arr: [cache::CachePadded<u64>; 4] = [
        cache::CachePadded::<u64>::new(10),
        cache::CachePadded::<u64>::new(20),
        cache::CachePadded::<u64>::new(30),
        cache::CachePadded::<u64>::new(40),
    ];
    let p0 = arr[0].as_ptr() as usize;
    let p1 = arr[1].as_ptr() as usize;
    let p2 = arr[2].as_ptr() as usize;
    assert_eq(p1 - p0, cache::CACHE_LINE_SIZE);
    assert_eq(p2 - p1, cache::CACHE_LINE_SIZE);
    assert_eq(*arr[0].get(), 10u64);
    *arr[1].get_mut() = 25;
    assert_eq(*arr[1].deref(), 25u64);
    *arr[2].deref_mut() = 35;
    assert_eq(*arr[2].get(), 35u64);

    let def = cache::CachePadded::<u64>::default();
    assert_eq(*def.get(), 0u64);
    let cl = arr[0].clone();
    assert(cl == arr[0], "CachePadded Eq and Clone");
    assert_eq(cl.fmt().as_str(), "10");

    // Non-Copy owning payload (`Vector<i32>`) through `into_inner` (verified leak-free under SC_LEAK_CHECK).
    let mut v = Vector::<i32>::new();
    v.push(7);
    v.push(9);
    let padded = cache::CachePadded::<Vector<i32>>::new(v);
    assert_eq(padded.get().len(), 2usize);
    let back = padded.into_inner();
    assert_eq(back[0], 7);
    assert_eq(back[1], 9);
}

@test
fn prefetch_locality_const_and_runtime() {
    let mut data: [u64; 32] = [0; 32];
    for i in 0..32usize {
        data[i] = i as u64 * 3;
    }
    let locs: [vol::Locality; 4] = [vol::Locality::Nta, vol::Locality::T2, vol::Locality::T1, vol::Locality::T0];
    // Constant locality arguments.
    vol::prefetch_read(&data[0], vol::Locality::T0);
    vol::prefetch_read(&data[8], vol::Locality::T1);
    vol::prefetch_read(&data[16], vol::Locality::T2);
    vol::prefetch_read(&data[24], vol::Locality::Nta);
    vol::prefetch_write(&mut data[0], vol::Locality::T0);
    vol::prefetch_write(&mut data[8], vol::Locality::T1);
    vol::prefetch_write(&mut data[16], vol::Locality::T2);
    vol::prefetch_write(&mut data[24], vol::Locality::Nta);

    // Runtime locality variable.
    for i in 0..4usize {
        vol::prefetch_read(&data[i * 4], locs[i]);
        vol::prefetch_write(&mut data[i * 4], locs[i]);
    }
    assert_eq(data[31], 93u64);
}

@test
fn simd_nontemporal_and_bulk_streaming() {
    static_assert(CTFE_NT_SUM == 52.0, "CTFE simd load_nt/store_nt roundtrip");
    assert_eq(CTFE_NT_SUM, ctfe_simd_nt_roundtrip());

    // 128-bit and 256-bit SIMD non-temporal load/store.
    let src = AlignedF32x8 { data: [1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0] };
    let mut dst = AlignedF32x8 { data: [0.0; 8] };

    let v4 = unsafe simd::load_nt::<f32, 4>(&src.data[0]);
    unsafe simd::store_nt::<f32, 4>(&mut dst.data[0], v4 * Simd::<f32, 4>::splat(2.0));
    let v8 = unsafe simd::load_nt::<f32, 8>(&src.data[0]);
    unsafe simd::store_nt::<f32, 8>(&mut dst.data[0], v8 + Simd::<f32, 8>::splat(10.0));
    vol::sfence();
    for i in 0..8usize {
        assert_eq(dst.data[i], src.data[i] + 10.0);
    }

    // Bulk streaming copy/fill across aligned and misaligned pointers and edge lengths.
    let lens: [usize; 7] = [0, 1, 15, 16, 63, 64, 131];
    let mut src_buf: [u8; 160] = [0; 160];
    let mut dst_buf: [u8; 160] = [0; 160];
    for i in 0..160usize {
        src_buf[i] = (i * 7 + 3 & 0xFF) as u8;
    }
    for off in 0..5usize {
        for li in 0..7usize {
            let n = lens[li];
            vol::fill_non_temporal_slice(&mut dst_buf[off..off + n], 0xCC);
            for k in 0..n {
                assert_eq(dst_buf[off + k], 0xCCu8);
            }
            vol::copy_non_temporal_slice(&mut dst_buf[off..off + n], &src_buf[off..off + n]);
            for k in 0..n {
                assert_eq(dst_buf[off + k], src_buf[off + k]);
            }
        }
    }
}

@test
fn cpu_topology_and_sysfs_parsers() {
    // Pure sysfs parsers (compile-time and runtime).
    static_assert(topo::parse_size_text("32K\n") == 32768, "32K");
    static_assert(topo::parse_size_text("16M") == 16777216, "16M");
    static_assert(topo::parse_size_text("1G") == 1073741824, "1G");
    static_assert(topo::parse_size_text("65536\n") == 65536, "plain bytes");
    static_assert(topo::parse_size_text("") == 0, "empty");

    let g = topo::parse_cpu_list("0-3,8-11,65\n");
    assert_eq(g.cpu_count, 9usize);
    assert_eq(g.first_cpu(), 0);
    assert(
        g.contains(0) && g.contains(3) && !g.contains(4) && g.contains(8) && g.contains(11) && g.contains(65),
        "cpu list mask",
    );
}
