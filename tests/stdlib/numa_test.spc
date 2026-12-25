// Tests for `std::numa` topology queries, sysfs range parser, node-local buffers, and parallel fill/copy.
import std::numa as numa;

@test
fn numa_topology_and_sysfs_parser() {
    let nc = numa::node_count();
    assert(nc >= 1, "at least one NUMA node");

    let stack_val: i64 = 42;
    let nd = numa::node_of(&stack_val);
    assert(nd >= 0 && nd as usize < nc, "node_of stack pointer in valid range");
    assert(numa::node_of(null) == -1, "node_of null returns -1");

    // Verify sysfs range parser handles singletons, ranges, and disjoint lists.
    let mut bits: [u64; 4] = [0; 4];
    let n = numa::parse_sysfs_list("0,2-4,65-66\n", &mut bits[0..4]);
    assert(n == 67, "max_id + 1 is 67");
    assert((bits[0] & 1u64 << 0) != 0, "bit 0 set");
    assert((bits[0] & 1u64 << 1) == 0, "bit 1 clear");
    assert((bits[0] & 1u64 << 2) != 0, "bit 2 set");
    assert((bits[0] & 1u64 << 3) != 0, "bit 3 set");
    assert((bits[0] & 1u64 << 4) != 0, "bit 4 set");
    assert((bits[0] & 1u64 << 5) == 0, "bit 5 clear");
    assert((bits[1] & 1u64 << 1) != 0, "bit 65 set");
    assert((bits[1] & 1u64 << 2) != 0, "bit 66 set");

    assert_eq(numa::node_count(), nc);
    assert(numa::pin_thread_to_node(0), "pin_thread_to_node(0) succeeds");
    assert(numa::pin_thread_to_node(0), "pin_thread_to_node(0) cached hit succeeds");
    assert(!numa::pin_thread_to_node(9999), "pin_thread_to_node(out-of-range) fails");
}

@test
fn numa_buffer_and_parallel_fill_copy() {
    // 1. NumaBuffer allocation, zero-init, and node_of query.
    let mut buf = numa::NumaBuffer::<u64>::new_zeroed(0, 2048);
    assert(buf.len() == 2048 && !buf.is_empty() && buf.node() == 0, "NumaBuffer metadata");
    let nd = numa::node_of(buf.as_ptr());
    assert(nd >= 0, "NumaBuffer pointer has valid node");
    let s = buf.as_slice();
    for i in 0..s.len() {
        assert(s[i] == 0, "NumaBuffer is zero-initialized");
    }
    let ms = buf.as_mut_slice();
    ms[0] = 0xDEADBEEF;
    ms[2047] = 0xCAFEBABE;
    assert(buf.as_slice()[0] == 0xDEADBEEF && buf.as_slice()[2047] == 0xCAFEBABE, "NumaBuffer read/write");

    // 2. Raw alloc_on_node / free_on_node with large alignment.
    let p = unsafe numa::alloc_on_node(0, 8192, 64);
    assert(p != null, "alloc_on_node returns non-null");
    assert((p as usize & 63usize) == 0, "alloc_on_node respects 64-byte alignment");
    unsafe {
        *p = 77;
        *(p + 8191) = 88;
        assert(*p == 77 && *(p + 8191) == 88, "raw NUMA allocation read/write");
        numa::free_on_node(p, 8192, 64);
    }

    // 3. Small and large (> 128 KiB, multi-chunk parallel) fill_parallel + copy_parallel.
    let mut small = Vector::<u8>::new();
    small.resize_default(128);
    numa::fill_parallel(&mut small, 0x5A);
    for i in 0..small.len() {
        assert(small[i] == 0x5A, "small fill_parallel mismatch");
    }

    let big_n: usize = 300000; // > 4 * 64 KiB chunks, with non-aligned tail
    let mut src = Vector::<u8>::new();
    let mut dst = Vector::<u8>::new();
    src.resize_default(big_n);
    dst.resize_default(big_n);
    numa::fill_parallel(&mut src, 0xA5);
    for i in 0..big_n {
        assert(src[i] == 0xA5, "large fill_parallel mismatch");
    }
    // Stamp distinct pattern at chunk boundaries and tail.
    src[0] = 1;
    src[65535] = 2;
    src[65536] = 3;
    src[131072] = 4;
    src[big_n - 1] = 5;

    numa::copy_parallel(&mut dst, &src);
    assert(
        dst[0] == 1 && dst[65535] == 2 && dst[65536] == 3 && dst[131072] == 4 && dst[big_n - 1] == 5,
        "boundary copy mismatch",
    );
    for i in 1..65535usize {
        assert(dst[i] == 0xA5, "interior copy mismatch");
    }
    assert(dst[big_n - 2] == 0xA5, "tail copy mismatch");
}
