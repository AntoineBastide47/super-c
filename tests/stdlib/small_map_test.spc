// Tests for SIMD SwissTable `Map`/`Set` upgrades (`reserve_cap >= 16`, tiered 3/4 -> 7/8 load factor,
// 16-byte mirror-tail wraparound, SIMD forward/backward iteration), `Equivalent<K>` zero-allocation
// lookups (`*_by`), and `std::collections::small_map::SmallMap` (inline storage + single combined slab).

import std::collections::small_map as *;
import std::spec::seq as *;

@derive(Copy)
struct CountAlloc {
    allocs: *mut usize,
    deallocs: *mut usize,
}

extend CountAlloc as Allocator {
    spec fn owns(ptr: *mut void, size: usize, align: usize) bool {
        return Global::owns(ptr, size, align);
    }

    pub unsafe fn alloc(self: &mut CountAlloc, size: usize, align: usize) *mut void {
        *self.allocs = *self.allocs + 1;
        let mut g = Global {};
        return g.alloc(size, align);
    }

    pub unsafe fn dealloc(self: &mut CountAlloc, ptr: *mut void, size: usize, align: usize) {
        if ptr != null {
            *self.deallocs = *self.deallocs + 1;
        }
        let mut g = Global {};
        g.dealloc(ptr, size, align);
    }

    pub unsafe fn realloc(self: &mut CountAlloc, ptr: *mut void, old_size: usize, new_size: usize, align: usize) *mut void {
        let mut g = Global {};
        return g.realloc(ptr, old_size, new_size, align);
    }
}

// Constant hasher forcing every key to slot `cap - 1` (exercises mirror-tail wraparound across 0..16).
@derive(Copy)
struct TailBuildHasher {
    val: u64,
}

extend TailBuildHasher as BuildHasher {
    spec fn hashed(self: &TailBuildHasher, _chunks: Seq<Seq<u8>>) u64 {
        return self.val;
    }

    pub fn hash_one<K: Hash>(self: &TailBuildHasher, _key: &K) u64 {
        return self.val;
    }
}

@test
fn map_tiered_load_factor_and_capacities() {
    let mut m = Map::<i32, i32>::new();
    assert_eq(m.capacity(), 0);
    // First alloc is 16 slots -> 3/4 load factor -> max 11 entries before growing to 32.
    m.insert(0, 0);
    assert_eq(m.capacity(), 11);
    for i in 1..11i32 {
        m.insert(i, i * 10);
    }
    assert_eq(m.capacity(), 11);
    // 12th entry grows to 32 slots -> 3/4 load factor -> max 23 entries.
    m.insert(11, 110);
    assert_eq(m.capacity(), 23);
    for i in 12..23i32 {
        m.insert(i, i * 10);
    }
    assert_eq(m.capacity(), 23);
    // 24th entry grows to 64 slots -> switches to 7/8 load factor -> max 55 entries.
    m.insert(23, 230);
    assert_eq(m.capacity(), 55);
    for i in 24..55i32 {
        m.insert(i, i * 10);
    }
    assert_eq(m.capacity(), 55);
    // 56th entry grows to 128 slots -> 7/8 load factor -> max 111 entries.
    m.insert(55, 550);
    assert_eq(m.capacity(), 111);
    for i in 0..56i32 {
        assert_eq(*m.get(&i).unwrap(), i * 10);
    }
}

@test
fn map_mirror_tail_wraparound_and_backward_shift() {
    // Low bits all 1s -> home slot is `cap - 1` for every power-of-two capacity.
    let mut m = Map::<i32, i32, Global, TailBuildHasher>::with_hasher(TailBuildHasher { val: 0x00FF_FFFF_FFFF_FFFFu64 });
    for i in 0..40i32 {
        m.insert(i, i * 7);
    }
    assert_eq(m.len(), 40);
    for i in 0..40i32 {
        assert_eq(*m.get(&i).unwrap(), i * 7);
    }
    // Remove every even key so backward-shift wraps across `cap - 1 -> 0` repeatedly.
    for i in 0..40i32 {
        if i % 2 == 0 {
            assert_eq(m.remove(&i).unwrap(), i * 7);
        }
    }
    assert_eq(m.len(), 20);
    for i in 0..40i32 {
        if i % 2 == 0 {
            assert(m.get(&i).is_none(), "removed even key must be absent");
        } else {
            assert_eq(*m.get(&i).unwrap(), i * 7);
        }
    }
    let missing: i32 = 999;
    assert(m.get(&missing).is_none(), "missing colliding key must be absent");
}

@test
fn map_simd_iter_forward_and_backward() {
    let mut m = Map::<i32, i32>::new();
    for i in 0..90i32 {
        m.insert(i, i + 100);
    }
    // Make the table sparse so SIMD iter skips full empty 16-byte groups.
    for i in 0..90i32 {
        if i % 5 != 0 {
            let _ = m.remove(&i);
        }
    }
    assert_eq(m.len(), 18);

    // Forward order and reverse order must be exact mirrors of each other.
    let mut fwd = Vector::<i32>::new();
    for (k, v) in m.iter() {
        assert_eq(*v, *k + 100);
        fwd.push(*k);
    }
    assert_eq(fwd.len(), 18);

    let mut rev = Vector::<i32>::new();
    let mut it = m.iter();
    while let Some((k, v)) = it.next_back() {
        assert_eq(*v, *k + 100);
        rev.push(*k);
    }
    assert_eq(rev.len(), 18);
    for i in 0..18usize {
        assert_eq(fwd[i], rev[17 - i]);
    }

    // Interleaved next() + next_back() must visit each entry once.
    let mut both = Vector::<i32>::new();
    let mut it2 = m.keys();
    let mut flip = false;
    loop {
        let item = if flip {
            it2.next_back()
        } else {
            it2.next()
        };
        flip = !flip;
        if let Some(k) = item {
            both.push(*k);
        } else {
            break;
        }
    }
    assert_eq(both.len(), 18);
}

@test
fn map_and_set_equivalent_by_zero_alloc() {
    let mut m = Map::<String, i32>::new();
    m.insert(String::from("alpha"), 1);
    m.insert(String::from("beta"), 2);
    m.insert(String::from("gamma"), 3);

    let q_alpha: str = "alpha";
    let q_beta: str = "beta";
    let q_missing: str = "delta";
    assert(m.contains_key_by(&q_alpha), "contains_key_by present");
    assert(!m.contains_key_by(&q_missing), "contains_key_by missing");
    assert_eq(*m.get_by(&q_alpha).unwrap(), 1);
    assert(m.get_by(&q_missing).is_none(), "get_by missing");

    let (kref, vref) = m.get_key_value_by(&q_beta).unwrap();
    assert_eq(kref.as_str(), "beta");
    assert_eq(*vref, 2);

    *m.get_mut_by(&q_beta).unwrap() = 22;
    assert_eq(*m.get_by(&q_beta).unwrap(), 22);

    assert_eq(m.remove_by(&q_alpha).unwrap(), 1);
    assert(!m.contains_key_by(&q_alpha), "removed by str");
    let (rk, rv) = m.remove_entry_by(&q_beta).unwrap();
    assert_eq(rk.as_str(), "beta");
    assert_eq(rv, 22);
    assert(m.remove_entry_by(&q_missing).is_none(), "remove_entry_by missing");

    // Slice<i32> as Equivalent<Vector<i32>>.
    let mut vm = Map::<Vector<i32>, i32>::new();
    let mut k1 = Vector::<i32>::new();
    k1.push(1);
    k1.push(2);
    k1.push(3);
    vm.insert(k1, 42);
    let probe: [i32; 3] = [1, 2, 3];
    let probe_slice: []i32 = probe[0..3];
    assert_eq(*vm.get_by(&probe_slice).unwrap(), 42);
    let miss: [i32; 2] = [1, 2];
    let miss_slice: []i32 = miss[0..2];
    assert(vm.get_by(&miss_slice).is_none(), "slice miss");

    // Set<String> *_by methods.
    let mut s = Set::<String>::new();
    s.insert(String::from("one"));
    s.insert(String::from("two"));
    let q_one: str = "one";
    let q_two: str = "two";
    let q_none: str = "three";
    assert(s.contains_by(&q_one), "set contains_by");
    assert(!s.contains_by(&q_none), "set contains_by missing");
    assert_eq(s.get_by(&q_one).unwrap().as_str(), "one");
    assert(s.remove_by(&q_one), "set remove_by");
    assert(!s.remove_by(&q_one), "set remove_by second");
    let taken = s.take_by(&q_two).unwrap();
    assert_eq(taken.as_str(), "two");
    assert(s.is_empty(), "set empty after take_by");
}

@test
fn small_map_inline_zero_alloc_and_single_slab_spill() {
    let mut allocs: usize = 0;
    let mut deallocs: usize = 0;
    {
        let mut m = SmallMap::<i32, i32, 4, CountAlloc>::new_in(
            CountAlloc { allocs: &mut allocs, deallocs: &mut deallocs },
        );
        assert(m.is_inline(), "starts inline");
        assert_eq(m.capacity(), 4);
        assert_eq(allocs, 0);

        for i in 0..4i32 {
            m.insert(i, i * 100);
        }
        assert(m.is_inline(), "still inline at N");
        assert_eq(allocs, 0);
        assert_eq(m.len(), 4);

        // Overwrite in inline mode must not allocate.
        m.insert(2, 222);
        assert(m.is_inline(), "overwrite stays inline");
        assert_eq(allocs, 0);
        assert_eq(*m.get(&2i32).unwrap(), 222);

        // Remove and re-insert in inline mode must not allocate.
        assert_eq(m.remove(&1i32).unwrap(), 100);
        assert_eq(m.len(), 3);
        m.insert(10, 1000);
        assert(m.is_inline(), "refill stays inline");
        assert_eq(allocs, 0);

        // 5th distinct entry spills into ONE single combined heap slab.
        m.insert(20, 2000);
        assert(!m.is_inline(), "spilled past N");
        assert_eq(allocs, 1);
        assert_eq(deallocs, 0);
        assert_eq(m.len(), 5);
        assert_eq(*m.get(&0i32).unwrap(), 0);
        assert_eq(*m.get(&2i32).unwrap(), 222);
        assert_eq(*m.get(&3i32).unwrap(), 300);
        assert_eq(*m.get(&10i32).unwrap(), 1000);
        assert_eq(*m.get(&20i32).unwrap(), 2000);

        // Grow across multiple slab sizes: 1 alloc + 1 dealloc per growth.
        for i in 100..200i32 {
            m.insert(i, i * 3);
        }
        assert_eq(m.len(), 105);
        assert_eq(allocs - deallocs, 1);
        for i in 100..200i32 {
            assert_eq(*m.get(&i).unwrap(), i * 3);
        }
    }
    // Single slab freed on drop.
    assert_eq(allocs, deallocs);
}

@test
fn small_map_owned_strings_by_and_collisions() {
    // Owned String keys and values across inline overwrite, inline remove, spill, heap remove, clear, drop.
    let mut m = SmallMap::<String, String, 4>::new();
    m.insert(String::from("a"), String::from("va1"));
    m.insert(String::from("b"), String::from("vb1"));
    m.insert(String::from("a"), String::from("va2"));
    let qa: str = "a";
    let qb: str = "b";
    assert_eq(m.get_by(&qa).unwrap().as_str(), "va2");
    assert_eq(m.remove_by(&qb).unwrap().as_str(), "vb1");
    assert_eq(m.len(), 1);

    // Spill past N = 4 with owned Strings.
    for i in 0..30i32 {
        let mut k = String::from("key_");
        k.push_str(format("{}", i).as_str());
        let mut v = String::from("val_");
        v.push_str(format("{}", i).as_str());
        m.insert(k, v);
    }
    assert(!m.is_inline(), "spilled");
    assert_eq(m.len(), 31);
    assert_eq(m.get_by(&qa).unwrap().as_str(), "va2");
    let q17: str = "key_17";
    assert_eq(m.get_by(&q17).unwrap().as_str(), "val_17");
    let (rk, rv) = m.remove_entry_by(&q17).unwrap();
    assert_eq(rk.as_str(), "key_17");
    assert_eq(rv.as_str(), "val_17");
    assert(!m.contains_key_by(&q17), "removed from slab");

    // Iteration visits every remaining entry once.
    let mut count: usize = 0;
    for (_, _) in m.iter() {
        count += 1;
    }
    assert_eq(count, 30);

    m.clear();
    assert(m.is_empty(), "empty after clear");
    m.insert(String::from("after_clear"), String::from("ok"));
    let qac: str = "after_clear";
    assert_eq(m.get_by(&qac).unwrap().as_str(), "ok");

    // Collision stress on SmallMap with TailBuildHasher (mirror-tail wraparound + backward shift).
    let mut cm = SmallMap::<i32, i32, 3, Global, TailBuildHasher>::with_hasher(
        TailBuildHasher { val: 0x00FF_FFFF_FFFF_FFFFu64 },
    );
    for i in 0..30i32 {
        cm.insert(i, i * 11);
    }
    for i in 0..30i32 {
        if i % 3 == 0 {
            assert_eq(cm.remove(&i).unwrap(), i * 11);
        }
    }
    for i in 0..30i32 {
        if i % 3 == 0 {
            assert(cm.get(&i).is_none(), "removed colliding entry");
        } else {
            assert_eq(*cm.get(&i).unwrap(), i * 11);
        }
    }
}

struct Unit {}

@test
fn small_map_zst_values_and_iter_inline() {
    let mut m = SmallMap::<i32, Unit, 4>::new();
    m.insert(1, Unit {});
    m.insert(2, Unit {});
    m.insert(3, Unit {});
    assert(m.is_inline(), "zst inline");
    let mut sum: i32 = 0;
    for (k, _) in m.iter() {
        sum += *k;
    }
    assert_eq(sum, 6);
    for i in 4..25i32 {
        m.insert(i, Unit {});
    }
    assert(!m.is_inline(), "zst spilled");
    let mut sum2: i32 = 0;
    for (k, _) in m.iter() {
        sum2 += *k;
    }
    assert_eq(sum2, 24 * 25 / 2);
}
