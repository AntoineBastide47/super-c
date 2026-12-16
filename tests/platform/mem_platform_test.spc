// OS and platform tests for memory-hierarchy APIs:
// - std::cpu::topology and std::platform::cpu (host cache hierarchy, core counts, sibling groups)
// - std::platform::vm (`Advice`, `advise`, `reserve_with` prefault, `commit_prefault`, `reserve_huge`)
// - std::numa (`copy_non_temporal`/`fill_non_temporal`, `MemPolicy`, `NumaBuffer::new_with_policy`,
//   `current_cpu`/`current_node`, CPU affinity, `Replicated<T>`)

import std::cpu::topology as topo;
import std::platform::cpu as pcpu;
import std::platform::vm as vm;
import std::numa as numa;
import std::parallel::data as pdata;
import std::parallel::runtime as prt;
import std::simd::matrix as mat;
import std::collections::btree as btree;
import tests::platform::platform_harness as ph;

@test
fn cpu_topology_host_query() {
    let t = topo::topology();
    let pt = pcpu::topology();
    assert_eq(t.logical_cores, pt.logical_cores);
    assert_eq(t.physical_cores, pt.physical_cores);
    assert_eq(t.cache_line_size, pcpu::cache_line_size());
    assert_eq(t.physical_cores, pcpu::physical_count());
    assert(t.logical_cores >= 1 && t.physical_cores >= 1 && t.physical_cores <= t.logical_cores, "valid core counts");
    assert(t.smt_threads_per_core() >= 1, "smt >= 1");
    assert(t.cache_line_size >= 64, "cache line >= 64");
    assert(t.llc_group_count >= 1, "at least 1 sibling group");
    assert(t.groups()[0].cpu_count >= 1, "first sibling group non-empty");
}

@platform(!wasm)
@test
fn cpu_topology_reports_host_caches() {
    let t = topo::topology();
    assert(t.l1d.size_bytes > 0, "host L1d reported");
    assert(t.l2.size_bytes > 0, "host L2 reported");
    assert(t.llc_bytes() > 0, "host LLC reported");
    assert(t.llc_bytes_per_core() > 0 && t.llc_bytes_per_core() <= t.llc_bytes(), "host LLC per core");
}

@platform(!wasm)
@test
fn vm_advise_prefault_and_huge_pages() {
    let page = vm::page_size().unwrap();
    assert(vm::huge_page_size() >= 2 * 1024 * 1024, "huge_page_size >= 2 MiB");

    // reserve_with(prefault: true) commits and prefaults pages immediately.
    let m = vm::reserve_with(page * 2, vm::ReserveOptions { prefault: true, huge_pages: false }).unwrap();
    assert_eq(m.len(), page * 2);
    assert_eq(unsafe *m.as_ptr(), 0u8);
    assert_eq(unsafe *(m.as_ptr() + page), 0u8);
    unsafe {
        *m.as_ptr() = 42;
        *(m.as_ptr() + page * 2 - 1) = 99;
    }
    assert_eq(unsafe *m.as_ptr(), 42u8);
    assert_eq(unsafe *(m.as_ptr() + page * 2 - 1), 99u8);

    // commit_prefault and Mapping::advise / raw advise.
    let mut m2 = vm::reserve(page * 2).unwrap();
    m2.commit_prefault(0, page * 2).unwrap();
    unsafe {
        *m2.as_ptr() = 7;
    }
    m2.advise(0, page * 2, vm::Advice::Sequential).unwrap();
    m2.advise(0, page * 2, vm::Advice::Random).unwrap();
    m2.advise(0, page * 2, vm::Advice::WillNeed).unwrap();
    m2.advise(0, page * 2, vm::Advice::Normal).unwrap();
    m2.advise(page, page, vm::Advice::DontNeed).unwrap();
    assert_eq(unsafe *m2.as_ptr(), 7u8);

    // Raw advise validation.
    assert_eq(unsafe vm::advise(null, page, vm::Advice::Normal).unwrap_err().kind, InvalidInput);
    assert_eq(unsafe vm::advise(m2.as_ptr(), 0, vm::Advice::Normal).unwrap_err().kind, InvalidInput);

    // Explicit huge-page reservation: succeeds if OS grants superpages, or returns a clean IoError without panicking.
    switch vm::reserve_huge(vm::huge_page_size()) {
        Ok(hm) => {
            assert(hm.len() >= vm::huge_page_size(), "huge mapping rounded to huge_page_size");
            unsafe {
                *hm.as_ptr() = 0x5A;
                *(hm.as_ptr() + hm.len() - 1) = 0xA5;
                assert_eq(*hm.as_ptr(), 0x5Au8);
                assert_eq(*(hm.as_ptr() + hm.len() - 1), 0xA5u8);
            }
        },
        Err(e) => {
            assert_eq(e.op, Reserve);
        },
    }
}

@test
fn numa_streaming_copy_and_fill() {
    let big_n: usize = 200000;
    let mut big_src = Vector::<u8>::new();
    let mut big_dst = Vector::<u8>::new();
    big_src.resize_default(big_n);
    big_dst.resize_default(big_n);
    numa::fill_non_temporal(&mut big_src, 0x3C);
    assert_eq(big_src[0], 0x3Cu8);
    assert_eq(big_src[65536], 0x3Cu8);
    assert_eq(big_src[big_n - 1], 0x3Cu8);
    big_src[0] = 0x11;
    big_src[65535] = 0x22;
    big_src[65536] = 0x33;
    big_src[big_n - 1] = 0x44;
    numa::copy_non_temporal(&mut big_dst, &big_src);
    assert_eq(big_dst[0], 0x11u8);
    assert_eq(big_dst[65535], 0x22u8);
    assert_eq(big_dst[65536], 0x33u8);
    assert_eq(big_dst[12345], 0x3Cu8);
    assert_eq(big_dst[big_n - 1], 0x44u8);
}

@test
fn numa_policies_cpu_query_affinity_and_replicated() {
    let cpu = numa::current_cpu();
    let nd = numa::current_node();
    assert(cpu >= 0, "current_cpu non-negative");
    assert(nd < numa::node_count(), "current_node in range");

    // Invalid affinity requests fail cleanly.
    assert(!numa::pin_thread_to_cpu(999999), "out-of-range cpu fails");
    let empty_mask: []u64 = [];
    let zero_mask: [u64; 1] = [0u64];
    assert(!numa::pin_thread_to_cpus(empty_mask), "empty mask fails");
    assert(!numa::pin_thread_to_cpus(&zero_mask[0..1]), "zero mask fails");

    // MemPolicy variants via NumaBuffer::new_with_policy / new_zeroed_with_policy.
    let b_def = numa::NumaBuffer::<u64>::new_zeroed_with_policy(numa::MemPolicy::Default, 1024);
    assert(b_def.policy() == numa::MemPolicy::Default && b_def.len() == 1024, "Default policy");

    let b_pref = numa::NumaBuffer::<u64>::new_with_policy(numa::MemPolicy::Preferred(0), 1024, 77);
    assert(b_pref.policy() == numa::MemPolicy::Preferred(0), "Preferred policy");
    assert_eq(b_pref.as_slice()[0], 77u64);
    assert_eq(b_pref.as_slice()[1023], 77u64);

    let b_ilv = numa::NumaBuffer::<u64>::new_with_policy(numa::MemPolicy::Interleave(0), 1024, 99);
    assert(b_ilv.policy() == numa::MemPolicy::Interleave(0), "Interleave policy");
    assert_eq(b_ilv.as_slice()[512], 99u64);

    // Raw alloc_with_policy + set_memory_policy + free_with_policy.
    let raw = unsafe numa::alloc_with_policy(numa::MemPolicy::Interleave(1), 8192, 64);
    assert(raw != null, "alloc_with_policy succeeds");
    assert(unsafe numa::set_memory_policy(raw, 8192, numa::MemPolicy::Preferred(0)), "set_memory_policy");
    unsafe {
        *raw = 123;
        assert_eq(*raw, 123u8);
        numa::free_with_policy(raw, 8192, 64);
    }

    // Replicated<T>: per-node read-only table replication.
    let table: [u64; 8] = [11, 22, 33, 44, 55, 66, 77, 88];
    let rep = numa::Replicated::<u64>::from_slice(&table[0..8]);
    assert_eq(rep.node_count(), numa::node_count());
    assert_eq(rep.len(), 8usize);
    assert(!rep.is_empty(), "non-empty replicated");
    let loc = rep.local();
    assert_eq(loc.len(), 8usize);
    for i in 0..8usize {
        assert_eq(loc[i], table[i]);
    }
    let n0 = rep.for_node(0);
    assert_eq(n0[0], 11u64);
    assert_eq(n0[7], 88u64);
    // Out-of-range node falls back safely to node 0.
    assert_eq(rep.for_node(9999)[3], 44u64);

    let empty_src: []u64 = [];
    let empty_rep = numa::Replicated::<u64>::from_slice(empty_src);
    assert(empty_rep.is_empty() && empty_rep.local().len() == 0, "empty replicated");
}

@platform(macos | ios | linux | android)
@test
fn vm_map_file_readonly_and_advise_all() {
    let sc = ph::scratch();
    let mut path = sc.dir.clone();
    path.push_str("/pack.bin");
    let payload = "super-c read-only mmap test payload 0123456789abcdef";
    ph::write_text(&path, payload);

    let mut m = vm::map_file_readonly(&path).unwrap();
    assert_eq(m.len(), payload.len());
    m.advise_all(vm::Advice::Random).unwrap();
    m.advise_all(vm::Advice::Sequential).unwrap();
    let got = unsafe str::from_raw(m.as_ptr(), m.len());
    assert_eq(got, payload);

    // Empty file returns InvalidInput.
    let mut empty_path = sc.dir.clone();
    empty_path.push_str("/empty.bin");
    ph::write_text(&empty_path, "");
    assert_eq(vm::map_file_readonly(&empty_path).unwrap_err().kind, InvalidInput);
}

@test
fn parallel_options_topology_helpers() {
    let opt_phys = pdata::Options::physical_cores();
    assert_eq(opt_phys.max_workers, topo::physical_cores());
    let opt_llc = pdata::Options::llc_blocked(64);
    assert(opt_llc.grain_size >= 1, "llc_blocked sets positive grain_size");
    assert_eq(opt_llc.max_workers, topo::physical_cores());

    let n: usize = 4096;
    let mut vals = Vector::<i64>::with_capacity(n);
    for i in 0..n {
        vals.push(i as i64);
    }
    let sum_phys = pdata::reduce_with(&vals, opt_phys, || 0i64, |a: i64, v: &i64| a + *v, |a: i64, b: i64| a + b);
    let sum_llc = pdata::reduce_with(&vals, opt_llc, || 0i64, |a: i64, v: &i64| a + *v, |a: i64, b: i64| a + b);
    let expected: i64 = n as i64 * (n - 1) as i64 / 2;
    assert_eq(sum_phys, expected);
    assert_eq(sum_llc, expected);
    prt::shutdown();
}

@test
fn matrix_l1d_strip_mul_and_transpose_match_reference() {
    // Wide N spans multiple L1d strips (l1d_strip_elems is typically 2048..4096 for f32/f64).
    let m: usize = 3;
    let k: usize = 5;
    let n: usize = 5137;
    let mut a = Vector::<f32>::new();
    let mut b = Vector::<f32>::new();
    let mut c = Vector::<f32>::new();
    a.resize_default(m * k);
    b.resize_default(k * n);
    c.resize_default(m * n);
    for i in 0..m * k {
        a[i] = (i % 7) as f32 - 3.0f32;
    }
    for i in 0..k * n {
        b[i] = (i % 11) as f32 - 5.0f32;
    }
    mat::mul_f32(&mut c, &a, &b, m, k, n);
    // Exact integer-valued inputs verify every strip boundary and tail element bit-for-bit.
    let checks: [usize; 6] = [0, 15, 16, 2047, 2048, n - 1];
    for i in 0..m {
        for ci in 0..6usize {
            let j = checks[ci];
            let mut acc: f32 = 0.0f32;
            for p in 0..k {
                acc += a[i * k + p] * b[p * n + j];
            }
            assert_eq(c[i * n + j], acc);
        }
    }

    // f64 multi-strip check.
    let mut ad = Vector::<f64>::new();
    let mut bd = Vector::<f64>::new();
    let mut cd = Vector::<f64>::new();
    ad.resize_default(m * k);
    bd.resize_default(k * n);
    cd.resize_default(m * n);
    for i in 0..m * k {
        ad[i] = (i % 7) as f64 - 3.0;
    }
    for i in 0..k * n {
        bd[i] = (i % 11) as f64 - 5.0;
    }
    mat::mul_f64(&mut cd, &ad, &bd, m, k, n);
    for i in 0..m {
        for ci in 0..6usize {
            let j = checks[ci];
            let mut acc: f64 = 0.0;
            for p in 0..k {
                acc += ad[i * k + p] * bd[p * n + j];
            }
            assert_eq(cd[i * n + j], acc);
        }
    }

    // Transpose across multiple cache-line blocks including non-multiple edges.
    let tm: usize = 67;
    let tn: usize = 71;
    let mut src = Vector::<f32>::new();
    let mut dst = Vector::<f32>::new();
    src.resize_default(tm * tn);
    dst.resize_default(tm * tn);
    for i in 0..tm * tn {
        src[i] = i as f32;
    }
    mat::transpose_f32(&mut dst, &src, tm, tn);
    for i in 0..tm {
        for j in 0..tn {
            assert_eq(dst[j * tm + i], src[i * tn + j]);
        }
    }
}

@test
fn btree_deep_descent_lookup() {
    let mut map = btree::BTreeMap::<u64, u64>::new();
    let n: u64 = 2048;
    for i in 0..n {
        let k = i * 2654435761u64 & 0xFFFFFu64;
        map.insert(k, k ^ 0x55AAu64);
    }
    for i in 0..n {
        let k = i * 2654435761u64 & 0xFFFFFu64;
        assert_eq(*map.get(&k).unwrap(), k ^ 0x55AAu64);
    }
    assert(map.get(&0x1FFFFFu64).is_none(), "missing key absent");
}
