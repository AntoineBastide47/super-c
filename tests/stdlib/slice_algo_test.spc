// The shared sequence algorithms of std/slice.spc (sorting, selection, heaps, searching, rearrangement),
// through the views of Vector, Array and StaticVector: results against simple references over many
// sizes and input patterns, stability, ownership of `Free` elements, scratch through a stateful
// allocator, and the comparison bounds of the complexity contract under adversarial input.

import std::math::random as random;

// Input patterns that defeat naive pivot rules: random, sorted, reversed, all equal, few distinct
// values, organ pipe, sawtooth, and sorted with a few swaps.
const PATTERNS: u32 = 8;

fn pattern(kind: u32, n: usize, seed: u64) Vector<i64> {
    let mut rng = random::Pcg32::new(seed, 7);
    let mut v = Vector::<i64>::with_capacity(n);
    for i in 0..n {
        let x = switch kind {
            0 => (rng.next_u32() % 1000000) as i64,
            1 => i as i64,
            2 => (n - i) as i64,
            3 => 5,
            4 => (rng.next_u32() % 4) as i64,
            5 => if i < n / 2 {
                i as i64
            } else {
                (n - i) as i64
            },
            6 => (i % 17) as i64,
            _ => i as i64,
        };
        v.push(x);
    }
    if kind == 7 && n > 2 {
        for _ in 0..3 {
            let a = rng.next_u32() as usize % n;
            let b = rng.next_u32() as usize % n;
            v.swap(a, b);
        }
    }
    return v;
}

// The reference order: insertion sort, obviously correct and stable.
fn reference_sorted(v: &Vector<i64>) Vector<i64> {
    let mut r = v.clone();
    for i in 1..r.len() {
        let mut j = i;
        while j > 0 && *r.at(j - 1) > *r.at(j) {
            r.swap(j - 1, j);
            j -= 1;
        }
    }
    return r;
}

const fn log2_ceil(n: usize) u64 {
    let mut b: u64 = 0;
    let mut p: usize = 1;
    while p < n {
        p = p * 2;
        b += 1;
    }
    return b;
}

fn vec_of(a: []i64) Vector<i64> {
    let mut v = Vector::<i64>::with_capacity(a.len);
    for x in a {
        v.push(x);
    }
    return v;
}

const SIZES: [usize; 14] = [0, 1, 2, 3, 7, 20, 21, 22, 49, 50, 51, 127, 300, 2000];

@test
fn sort_matches_reference_on_every_pattern() {
    for n in SIZES {
        for kind in 0..PATTERNS {
            let mut v = pattern(kind, n, 11 + n as u64);
            let want = reference_sorted(&v);
            v.sort();
            assert(v == want, "sort");
            let mut w = pattern(kind, n, 11 + n as u64);
            w.sort_by(|a: &i64, b: &i64| b.cmp(a));
            w.reverse();
            assert(w == want, "sort_by descending");
            let mut s = pattern(kind, n, 11 + n as u64);
            s.sort_stable();
            assert(s == want, "sort_stable");
        }
    }
}

// A pair sorted by key only: the stable sort keeps the original order of equal keys.
struct Tagged {
    pub key: u32,
    pub pos: u32,
}

@test
fn stable_sort_keeps_the_order_of_equal_keys() {
    let mut rng = random::Pcg32::new(5, 1);
    for n in [0usize, 1, 5, 20, 21, 64, 1000, 5000] {
        let mut v = Vector::<Tagged>::new();
        for i in 0..n {
            v.push(Tagged { key: rng.next_u32() % 13, pos: i as u32 });
        }
        v.sort_stable_by(|a: &Tagged, b: &Tagged| a.key.cmp(&b.key));
        for i in 1..n {
            let a = v.at(i - 1);
            let b = v.at(i);
            assert(a.key < b.key || a.key == b.key && a.pos < b.pos, "stable order");
        }
        let mut k = Vector::<Tagged>::new();
        for i in 0..n {
            k.push(Tagged { key: (n - i) as u32 % 7, pos: i as u32 });
        }
        k.sort_stable_by_key(|t: &Tagged| t.key);
        for i in 1..n {
            assert(
                k.at(i - 1).key < k.at(i).key || k.at(i - 1).key == k.at(i).key && k.at(i - 1).pos < k.at(i).pos,
                "stable by key",
            );
        }
    }
}

fn numbered(n: usize, seed: u64) Vector<String> {
    let mut rng = random::Pcg32::new(seed, 3);
    let mut v = Vector::<String>::new();
    for _ in 0..n {
        let mut s = String::from_str("slice-algo-heap-owned-string-item-");
        s.push_i64(rng.next_u32() % 500);
        v.push(s);
    }
    return v;
}

const fn strings_sorted(v: &Vector<String>) bool {
    for i in 1..v.len() {
        if v.at(i - 1).as_str() > v.at(i).as_str() {
            return false;
        }
    }
    return true;
}

@test
fn owned_elements_survive_every_algorithm() {
    // Every algorithm moves `String`s bitwise; the leak gate proves none is lost or duplicated.
    for n in [0usize, 1, 2, 19, 21, 50, 300, 1500] {
        let mut a = numbered(n, n as u64);
        a.sort();
        assert(strings_sorted(&a), "sort strings");
        let mut b = numbered(n, n as u64 + 1);
        b.sort_stable();
        assert(strings_sorted(&b), "stable strings");
        let mut c = numbered(n, n as u64 + 2);
        if n > 0 {
            c.as_mut_slice().select_nth_unstable(n / 2);
            for i in 0..n {
                if i < n / 2 {
                    assert(c.at(i).as_str() <= c.at(n / 2).as_str(), "select left");
                } else {
                    assert(c.at(i).as_str() >= c.at(n / 2).as_str(), "select right");
                }
            }
        }
        let mut d = numbered(n, n as u64 + 3);
        d.as_mut_slice().heapify();
        d.as_mut_slice().sort_heap();
        assert(strings_sorted(&d), "heap strings");
        let mut e = numbered(n, n as u64 + 4);
        e.sort();
        e.dedup();
        for i in 1..e.len() {
            assert(e.at(i - 1).as_str() != e.at(i).as_str(), "dedup strings");
        }
        let mut f = numbered(n, n as u64 + 5);
        if n > 1 {
            f.as_mut_slice().rotate_left(n / 3);
            f.as_mut_slice().rotate_right(n / 3);
        }
        let g = numbered(n, n as u64 + 5);
        assert(f == g, "rotations cancel");
    }
}

// A large element: the partition moves it by the Hoare pass instead of the gap pass.
struct Big {
    pub key: i64,
    pub pad: [u64; 16],
}

@test
fn large_elements_take_the_hoare_partition() {
    let mut rng = random::Pcg32::new(9, 9);
    let mut v = Vector::<Big>::new();
    for _ in 0..3000 {
        let k = (rng.next_u32() % 1000) as i64;
        let mut pad: [u64; 16] = [0; 16];
        pad[0] = k as u64;
        v.push(Big { key: k, pad: pad });
    }
    v.sort_by(|a: &Big, b: &Big| a.key.cmp(&b.key));
    for i in 1..v.len() {
        assert(v.at(i - 1).key <= v.at(i).key, "big sorted");
        assert(v.at(i).pad[0] == v.at(i).key as u64, "payload moved with its key");
    }
}

@test
fn zero_sized_elements_sort_without_touching_memory() {
    let mut v = Vector::<Unit>::new();
    for _ in 0..100 {
        v.push(Unit {});
    }
    v.sort_by(|_a: &Unit, _b: &Unit| 0);
    v.sort_stable_by(|_a: &Unit, _b: &Unit| 0);
    assert_eq(v.len(), 100);
}

// McIlroy's adversary ("A Killer Adversary for Quicksort", 1999): values are assigned lazily, so every
// pivot the algorithm picks turns out to be among the smallest remaining. The comparison count of this
// run is the cost on the input it builds.
struct Adversary {
    pub val: Vector<i64>,
    pub gas: i64,
    pub nsolid: i64,
    pub candidate: i64,
    pub count: u64,
}

extend Adversary {
    fn new(n: usize) Adversary {
        let mut val = Vector::<i64>::with_capacity(n);
        for _ in 0..n {
            val.push(n as i64);
        }
        return Adversary { val: val, gas: n as i64, nsolid: 0, candidate: 0, count: 0 };
    }

    const fn freeze(self: &mut Adversary, x: i64) {
        self.val.set(x as usize, self.nsolid);
        self.nsolid += 1;
    }

    const fn cmp(self: &mut Adversary, x: i64, y: i64) i32 {
        self.count += 1;
        let gx = *self.val.at(x as usize) == self.gas;
        let gy = *self.val.at(y as usize) == self.gas;
        if gx && gy {
            if x == self.candidate {
                self.freeze(x);
            } else {
                self.freeze(y);
            }
        }
        if *self.val.at(x as usize) == self.gas {
            self.candidate = x;
        } else if *self.val.at(y as usize) == self.gas {
            self.candidate = y;
        }
        return self.val.at(x as usize).cmp(self.val.at(y as usize));
    }
}

@test
fn adversarial_input_stays_within_n_log_n() {
    for n in [100usize, 1000, 20000] {
        let mut adv = Adversary::new(n);
        let mut idx = Vector::<i64>::with_capacity(n);
        for i in 0..n {
            idx.push(i as i64);
        }
        idx.sort_by(
            fn(a: &i64, b: &i64) i32 {
                return adv.cmp(*a, *b);
            },
        );
        let bound = 3 * n as u64 * log2_ceil(n);
        assert(adv.count <= bound, "unstable sort comparisons under the adversary");
        for i in 1..n {
            assert(*adv.val.at((*idx.at(i - 1)) as usize) <= *adv.val.at((*idx.at(i)) as usize), "adversary order");
        }
    }
}

fn count_sort_cmps(kind: u32, n: usize, stable: bool) u64 {
    let mut v = pattern(kind, n, 99);
    let mut c: u64 = 0;
    if stable {
        v.sort_stable_by(
            fn(a: &i64, b: &i64) i32 {
                c += 1;
                return a.cmp(b);
            },
        );
    } else {
        v.sort_by(
            fn(a: &i64, b: &i64) i32 {
                c += 1;
                return a.cmp(b);
            },
        );
    }
    return c;
}

@test
fn comparison_counts_meet_the_contract() {
    let n: usize = 20000;
    let nlog = n as u64 * log2_ceil(n);
    for kind in 0..PATTERNS {
        assert(count_sort_cmps(kind, n, false) <= 2 * nlog, "unstable n log n");
        assert(count_sort_cmps(kind, n, true) <= 2 * nlog, "stable n log n");
    }
    // Sorted, reversed and all-equal input finish in linear time.
    for kind in [1u32, 2, 3] {
        assert(count_sort_cmps(kind, n, false) <= 4 * n as u64, "unstable linear on runs");
        assert(count_sort_cmps(kind, n, true) <= 2 * n as u64, "stable linear on runs");
    }
}

fn count_select_cmps(v: &mut Vector<i64>, k: usize) u64 {
    let mut c: u64 = 0;
    v.as_mut_slice().select_nth_unstable_by(
        k,
        fn(a: &i64, b: &i64) i32 {
            c += 1;
            return a.cmp(b);
        },
    );
    return c;
}

@test
fn selection_is_correct_and_linear() {
    for n in SIZES {
        if n == 0 {
            continue;
        }
        for kind in 0..PATTERNS {
            let base = pattern(kind, n, 3 + kind as u64);
            let want = reference_sorted(&base);
            for k in [0usize, n / 3, n / 2, n - 1] {
                let mut v = base.clone();
                let cmps = count_select_cmps(&mut v, k);
                assert_eq(*v.at(k), *want.at(k));
                for i in 0..n {
                    if i < k {
                        assert(*v.at(i) <= *v.at(k), "nothing greater before k");
                    }
                    if i > k {
                        assert(*v.at(i) >= *v.at(k), "nothing less after k");
                    }
                }
                assert(cmps <= 12 * n as u64 + 64, "linear selection");
            }
        }
    }
    // Under the quicksort adversary, the median of medians keeps the selection linear.
    let n: usize = 20000;
    let mut adv = Adversary::new(n);
    let mut idx = Vector::<i64>::with_capacity(n);
    for i in 0..n {
        idx.push(i as i64);
    }
    idx.as_mut_slice().select_nth_unstable_by(
        n / 2,
        fn(a: &i64, b: &i64) i32 {
            return adv.cmp(*a, *b);
        },
    );
    assert(adv.count <= 40 * n as u64, "selection comparisons under the adversary");
}

@test
fn heap_operations_follow_the_cpp_contract() {
    let mut rng = random::Pcg32::new(17, 2);
    let mut v = Vector::<i64>::new();
    for _ in 0..500 {
        v.push(rng.next_u32() % 1000);
        v.as_mut_slice().push_heap();
        assert(v.as_slice().is_heap(), "push_heap keeps a heap");
    }
    let mut last: i64 = 1000000;
    while v.len() > 0 {
        v.as_mut_slice().pop_heap();
        let top = v.pop().unwrap();
        assert(top <= last, "pop_heap yields the maximum");
        last = top;
        assert(v.as_slice().is_heap(), "pop_heap keeps a heap");
    }
    let mut w = pattern(0, 1000, 4);
    w.as_mut_slice().heapify_by(|a: &i64, b: &i64| b.cmp(a));
    assert(w.as_slice().is_heap_by(|a: &i64, b: &i64| b.cmp(a)), "min-heap by a reversed order");
    w.as_mut_slice().sort_heap_by(|a: &i64, b: &i64| b.cmp(a));
    for i in 1..w.len() {
        assert(*w.at(i - 1) >= *w.at(i), "sort_heap_by descending");
    }
}

@test
fn searches_find_matches_and_insertion_points() {
    let v = vec_of([1, 3, 3, 3, 7, 9]);
    let s = v.as_slice();
    assert(s.binary_search(&3).is_ok());
    let k = s.binary_search(&3).unwrap();
    assert(k >= 1 && k <= 3);
    assert_eq(s.binary_search(&0).unwrap_err(), 0);
    assert_eq(s.binary_search(&4).unwrap_err(), 4);
    assert_eq(s.binary_search(&10).unwrap_err(), 6);
    assert_eq(s.partition_point(|x: &i64| *x < 3), 1);
    assert_eq(s.partition_point(|x: &i64| *x <= 3), 4);
    assert_eq(s.binary_search_by(|x: &i64| x.cmp(&7)).unwrap(), 4);
    assert_eq(s.binary_search_by_key(&18, |x: &i64| *x * 2).unwrap(), 5);
    assert(s.is_sorted());
    assert(s.is_sorted_by_key(|x: &i64| *x / 2));
    assert(!s.is_sorted_by(|a: &i64, b: &i64| b.cmp(a)));
    let empty = Vector::<i64>::new();
    assert_eq(empty.as_slice().binary_search(&1).unwrap_err(), 0);
    assert_eq(empty.as_slice().partition_point(|_x: &i64| true), 0);
    // Every insertion point of a random sorted sequence, against a linear scan.
    let mut r = pattern(4, 300, 8);
    r.sort();
    for t in -1..5 {
        let x = t as i64;
        let mut lin: usize = 0;
        while lin < r.len() && *r.at(lin) < x {
            lin += 1;
        }
        assert_eq(r.as_slice().partition_point(|e: &i64| *e < x), lin);
        switch r.as_slice().binary_search(&x) {
            Ok(i) => assert_eq(*r.at(i), x),
            Err(i) => assert_eq(i, lin),
        }
    }
}

@test
fn partition_dedup_and_rearrangement() {
    let mut v = vec_of([5, 1, 8, 2, 9, 3, 7]);
    let k = v.as_mut_slice().partition(|x: &i64| *x % 2 == 1);
    assert_eq(k, 5);
    assert(v.as_slice().is_partitioned(|x: &i64| *x % 2 == 1));
    let mut d = vec_of([1, 1, 2, 2, 2, 1, 3, 3]);
    let m = d.as_mut_slice().partition_dedup();
    assert_eq(m, 4);
    assert_eq(*d.at(0), 1);
    assert_eq(*d.at(1), 2);
    assert_eq(*d.at(2), 1);
    assert_eq(*d.at(3), 3);
    let mut e = vec_of([10, 11, 20, 21, 22, 30]);
    e.dedup_by_key(|x: &i64| *x / 10);
    assert_eq(e.len(), 3);
    assert_eq(*e.at(2), 30);
    let mut f = vec_of([1, 2, 4, 5, 9]);
    f.dedup_by(|a: &i64, b: &i64| *b - *a == 1);
    assert_eq(f.len(), 3);
    let mut r = vec_of([1, 2, 3, 4, 5]);
    r.as_mut_slice().rotate_left(2);
    assert_eq(*r.at(0), 3);
    assert_eq(*r.at(4), 2);
    r.as_mut_slice().rotate_right(2);
    assert_eq(*r.at(0), 1);
    r.as_mut_slice().rotate_left(0);
    r.as_mut_slice().rotate_left(5);
    assert_eq(*r.at(4), 5);
    r.as_mut_slice().fill(7);
    assert_eq(*r.at(3), 7);
    let src: [i64; 5] = [9, 8, 7, 6, 5];
    r.as_mut_slice().copy_from_slice(src);
    assert_eq(*r.at(0), 9);
    let (a, b) = r.as_slice().split_at(2);
    assert_eq(a.len, 2);
    assert_eq(b.len, 3);
    assert(r.as_slice().starts_with([9, 8]));
    assert(r.as_slice().ends_with([6, 5]));
    assert(r.as_slice().contains(&7));
    for x in r.as_mut_slice().iter_mut() {
        *x = *x + 1;
    }
    assert_eq(*r.at(4), 6);
    let mut back: i64 = 0;
    let mut it = r.as_slice().iter();
    switch it.next_back() {
        Some(x) => {
            back = *x;
        },
        None => {},
    }
    assert_eq(back, 6);
    let (lo, hi) = it.size_hint();
    assert_eq(lo, 4);
    assert(hi.unwrap() == 4);
}

@test
fn fixed_containers_share_the_algorithms() {
    let mut a = Array::<i64, 6>::new();
    a.set(0, 4);
    a.set(1, -2);
    a.set(2, 9);
    a.sort();
    assert(a.is_sorted());
    assert_eq(*a.at(5), 9);
    assert(a.binary_search(&9).is_ok());
    a.sort_by(|x: &i64, y: &i64| y.cmp(x));
    assert_eq(*a.at(0), 9);
    a.sort_by_key(|x: &i64| -*x);
    assert_eq(*a.at(0), 9);
    let mut s = StaticVector::<i64, 8>::new();
    s.push(3);
    s.push(3);
    s.push(1);
    s.push(2);
    s.sort();
    s.dedup();
    assert_eq(s.len(), 3);
    assert(s.binary_search(&2).is_ok());
    s.reverse();
    assert_eq(*s.at(0), 3);
}

// A stateful allocator that counts its blocks through a pointer to shared counters.
struct Counts {
    pub allocs: u64,
    pub frees: u64,
    pub live_bytes: i64,
}

@derive(Copy)
struct Counting {
    pub c: *mut Counts,
}

extend Counting as Allocator {
    spec fn owns(ptr: *mut void, size: usize, align: usize) bool {
        return Global::owns(ptr, size, align);
    }

    pub unsafe fn alloc(self: &mut Counting, size: usize, align: usize) *mut void {
        unsafe (*self.c).allocs += 1;
        unsafe (*self.c).live_bytes += size as i64;
        let mut g = Global {};
        return unsafe g.alloc(size, align);
    }
    pub unsafe fn realloc(self: &mut Counting, ptr: *mut void, old_size: usize, new_size: usize, align: usize) *mut void {
        unsafe (*self.c).live_bytes += new_size as i64 - old_size as i64;
        if ptr == null {
            unsafe (*self.c).allocs += 1;
        }
        let mut g = Global {};
        return unsafe g.realloc(ptr, old_size, new_size, align);
    }
    pub unsafe fn dealloc(self: &mut Counting, ptr: *mut void, size: usize, align: usize) {
        unsafe (*self.c).frees += 1;
        unsafe (*self.c).live_bytes -= size as i64;
        let mut g = Global {};
        unsafe g.dealloc(ptr, size, align);
    }
}

@test
fn stable_sort_scratch_comes_from_the_given_allocator() {
    let mut counts = Counts { allocs: 0, frees: 0, live_bytes: 0 };
    let cp = (&mut counts) as *mut Counts;
    {
        let mut v = Vector::<String, Counting>::new_in(Counting { c: cp });
        for i in 0..200 {
            let mut s = String::from_str("slice-algo-scratch-sort-heap-key-");
            s.push_i64(i * 7919 % 200);
            v.push(s);
        }
        let before = unsafe (*cp).allocs;
        v.sort_stable_by(|a: &String, b: &String| a.cmp(b));
        assert_eq(unsafe (*cp).allocs, before + 1);
        let mut x = pattern(0, 1000, 1);
        x.as_mut_slice().sort_stable_in(Counting { c: cp });
        assert(x.is_sorted());
    }
    assert_eq(counts.allocs, counts.frees);
    assert_eq(counts.live_bytes, 0);
}

// Sorting at compile time: the unstable sort moves typed elements only.
const fn sorted_five() i64 {
    let mut a = Array::<i64, 5>::new();
    a.set(0, 50);
    a.set(1, 10);
    a.set(2, 40);
    a.set(3, 20);
    a.set(4, 30);
    a.sort();
    return *a.at(0) * 10000 + *a.at(2) * 100 + *a.at(4);
}

const SORTED_FIVE: i64 = sorted_five();

@test
fn sort_runs_at_compile_time() {
    assert_eq(SORTED_FIVE, 103050);
    assert_eq(sorted_five(), SORTED_FIVE);
}

fn radix_case<T: Ord + Copy + Clone>(make: fn(u32) T) {
    let mut rng = random::Pcg32::new(21, 4);
    for n in [511usize, 512, 513, 4000] {
        let mut v = Vector::<T>::new();
        for _ in 0..n {
            v.push(make(rng.next_u32()));
        }
        let mut w = v.clone();
        v.sort_stable();
        w.sort();
        assert(v == w, "radix order equals the comparison order");
    }
}

@test
fn integer_stable_sort_takes_the_radix_path() {
    radix_case(|x: u32| x as i8);
    radix_case(|x: u32| x as u8);
    radix_case(|x: u32| x as i16);
    radix_case(|x: u32| x as u16);
    radix_case(|x: u32| x as i32);
    radix_case(|x: u32| x);
    radix_case(|x: u32| x as i64 * 1000003 - 2000000000000);
    radix_case(|x: u32| x as u64 << 32 | x as u64);
    radix_case(|x: u32| (x % 3) as isize - 1);
    radix_case(|x: u32| x as usize % 7);
}

extern "C" {
    fn sc_lk_stats_enable() i32;
    fn sc_lk_counts(out: *mut u64) void;
}

@test
fn in_place_stable_sort_is_stable_and_allocation_free_by_design() {
    let _ = unsafe sc_lk_stats_enable();
    let mut before: [u64; 2] = [0, 0];
    let mut after: [u64; 2] = [0, 0];
    for n in SIZES {
        for kind in 0..PATTERNS {
            let mut v = pattern(kind, n, 31 + n as u64);
            let want = reference_sorted(&v);
            unsafe sc_lk_counts(&mut before[0]);
            v.sort_stable_in_place();
            unsafe sc_lk_counts(&mut after[0]);
            assert_eq(after[0], before[0]);
            assert_eq(after[1], before[1]);
            assert(v == want, "sort_stable_in_place");
        }
    }
    let mut rng = random::Pcg32::new(6, 6);
    for n in [0usize, 1, 2, 17, 33, 100, 1000, 5000] {
        let mut v = Vector::<Tagged>::new();
        for i in 0..n {
            v.push(Tagged { key: rng.next_u32() % 11, pos: i as u32 });
        }
        unsafe sc_lk_counts(&mut before[0]);
        v.sort_stable_in_place_by(|a: &Tagged, b: &Tagged| a.key.cmp(&b.key));
        unsafe sc_lk_counts(&mut after[0]);
        assert_eq(after[0], before[0]);
        assert_eq(after[1], before[1]);
        for i in 1..n {
            let a = v.at(i - 1);
            let b = v.at(i);
            assert(a.key < b.key || a.key == b.key && a.pos < b.pos, "in-place stable order");
        }
        let mut k = Vector::<Tagged>::new();
        for i in 0..n {
            k.push(Tagged { key: (n - i) as u32 % 5, pos: i as u32 });
        }
        unsafe sc_lk_counts(&mut before[0]);
        k.as_mut_slice().sort_stable_in_place_by_key(|t: &Tagged| t.key);
        unsafe sc_lk_counts(&mut after[0]);
        assert_eq(after[0], before[0]);
        assert_eq(after[1], before[1]);
        for i in 1..n {
            assert(
                k.at(i - 1).key < k.at(i).key || k.at(i - 1).key == k.at(i).key && k.at(i - 1).pos < k.at(i).pos,
                "in-place stable by key",
            );
        }
    }
    // Owned elements move by rotations only: none is lost or duplicated (the leak gate checks).
    for n in [0usize, 5, 21, 300, 1500] {
        let mut s = numbered(n, n as u64 + 9);
        unsafe sc_lk_counts(&mut before[0]);
        s.sort_stable_in_place();
        unsafe sc_lk_counts(&mut after[0]);
        assert_eq(after[0], before[0]);
        assert_eq(after[1], before[1]);
        assert(strings_sorted(&s), "in-place strings");
    }
    let mut a = Array::<i64, 5>::new();
    a.set(0, 3);
    a.set(1, 1);
    a.set(2, 2);
    a.sort_stable_in_place();
    assert(a.is_sorted());
    let mut sv = StaticVector::<i64, 4>::new();
    sv.push(2);
    sv.push(1);
    sv.sort_stable_in_place_by(|x: &i64, y: &i64| x.cmp(y));
    assert_eq(*sv.at(0), 1);
}

@test
fn in_place_stable_sort_meets_its_comparison_bound() {
    let n: usize = 20000;
    let nlog = n as u64 * log2_ceil(n);
    for kind in 0..PATTERNS {
        let mut v = pattern(kind, n, 77);
        let mut c: u64 = 0;
        v.sort_stable_in_place_by(
            fn(a: &i64, b: &i64) i32 {
                c += 1;
                return a.cmp(b);
            },
        );
        assert(c <= 3 * nlog, "in-place stable n log n comparisons");
        assert(v.is_sorted());
    }
}

// Every rotation shape: no buffer (short sequences), the shorter side through the buffer, the side
// difference through the buffer, and the conjoined reversal (both sides and their difference past it).
@test
fn rotations_of_every_shape_match_the_definition() {
    for n in [0usize, 1, 2, 3, 5, 8, 13, 31, 32, 33, 64, 100] {
        for mid in 0..n + 1 {
            let mut v = Vector::<u64>::new();
            for i in 0..n {
                v.push(i as u64);
            }
            v.as_mut_slice().rotate_left(mid);
            for i in 0..n {
                assert_eq(*v.at(i), ((i + mid) % n) as u64);
            }
        }
    }
    for p in [
        (600usize, 1usize),
        (600, 300),
        (600, 599),
        (1500, 700),
        (1500, 1200),
        (3000, 1000),
        (3000, 2100),
        (5000, 2400),
        (5000, 2501),
    ] {
        let (n, mid) = p;
        let mut v = Vector::<u64>::new();
        for i in 0..n {
            v.push(i as u64);
        }
        v.as_mut_slice().rotate_left(mid);
        for i in 0..n {
            assert_eq(*v.at(i), ((i + mid) % n) as u64);
        }
        v.as_mut_slice().rotate_right(mid);
        for i in 0..n {
            assert_eq(*v.at(i), i as u64);
        }
    }
    // Owned elements move bitwise: none is lost or doubled (the leak gate checks).
    let mut s = numbered(2000, 3);
    let first = s.at(0).clone();
    s.as_mut_slice().rotate_left(1300);
    assert(*s.at(700) == first, "owned rotation");
}

// Slices of integers and booleans compare their bytes (one `memcmp`): equal, different at each position,
// of different lengths, empty; a slice of other elements compares them one by one.
@test
fn slices_of_integers_compare_their_bytes() {
    let a: [u32; 5] = [1, 2, 3, 4, 5];
    let mut b: [u32; 5] = [1, 2, 3, 4, 5];
    assert(a[0..5] == b[0..5] && a[0..0] == b[0..0] && a[0..4] != b[0..5]);
    for k in 0..5 {
        b[k] = 9;
        assert(a[0..5] != b[0..5]);
        b[k] = a[k];
    }
    let x: [bool; 3] = [true, false, true];
    let y: [bool; 3] = [true, false, false];
    assert(x[0..3] != y[0..3] && x[0..2] == y[0..2]);
    let s: [i64; 2] = [-1, 7];
    let t: [i64; 2] = [-1, 7];
    assert(s[0..2] == t[0..2]);
    // Floats compare by their `Eq`, the total order of the encodings: zeros of other signs differ, a NaN
    // equals itself.
    let f: [f64; 2] = [0.0, 1.0];
    let g: [f64; 2] = [-0.0, 1.0];
    let n: [f64; 2] = [0.0 / 0.0, 1.0];
    assert(f[0..2] != g[0..2] && f[0..2] == f[0..2] && n[0..2] == n[0..2]);
}

fn check_perm_strings(actual: &Vector<String>, expected_sorted: &Vector<String>, label: str) {
    let mut got = actual.clone();
    got.sort();
    assert(got == *expected_sorted, label);
}

fn check_non_swo_suite(base: &Vector<String>, expected_sorted: &Vector<String>, cmp: fn(&String, &String) i32) {
    let mut a = base.clone();
    a.sort_by(cmp);
    check_perm_strings(&a, expected_sorted, "non-SWO sort_by permutation");

    let mut b = base.clone();
    b.sort_stable_by(cmp);
    check_perm_strings(&b, expected_sorted, "non-SWO sort_stable_by permutation");

    let mut c = base.clone();
    c.sort_stable_in_place_by(cmp);
    check_perm_strings(&c, expected_sorted, "non-SWO sort_stable_in_place_by permutation");

    let mut d = base.clone();
    if d.len() > 0 {
        let mid = d.len() / 2;
        d.as_mut_slice().select_nth_unstable_by(mid, cmp);
        check_perm_strings(&d, expected_sorted, "non-SWO select_nth_unstable_by permutation");
    }

    let mut e = base.clone();
    e.as_mut_slice().heapify_by(cmp);
    e.as_mut_slice().sort_heap_by(cmp);
    check_perm_strings(&e, expected_sorted, "non-SWO heapify_by/sort_heap_by permutation");
}

// Comparators that violate strict weak ordering (always <, always >, cyclic, toggling) must still
// stay in bounds, terminate, and preserve the exact multiset of owned elements (leak gate checks).
@test
fn non_swo_comparators_preserve_owned_elements() {
    for n in [0usize, 1, 2, 17, 64, 250] {
        let base = numbered(n, 700 + n as u64);
        let mut expected = base.clone();
        expected.sort();

        // Always less (-1): violates irreflexivity and antisymmetry.
        check_non_swo_suite(&base, &expected, |_a: &String, _b: &String| -1);

        // Always greater (+1): violates irreflexivity and antisymmetry.
        check_non_swo_suite(&base, &expected, |_a: &String, _b: &String| 1);

        // Cyclic (rock-paper-scissors on last byte mod 3): violates transitivity.
        check_non_swo_suite(
            &base,
            &expected,
            fn(a: &String, b: &String) i32 {
                let ka = (a.as_str()[a.len() - 1] % 3) as i32;
                let kb = (b.as_str()[b.len() - 1] % 3) as i32;
                let d = (ka - kb + 3) % 3;
                return if d == 0 {
                    0
                } else if d == 1 {
                    1
                } else {
                    -1
                };
            },
        );

        // Stateful toggling comparator: violates consistency and determinism.
        let mut flip: i32 = 1;
        let mut t1 = base.clone();
        t1.sort_by(
            fn(_a: &String, _b: &String) i32 {
                flip = -flip;
                return flip;
            },
        );
        check_perm_strings(&t1, &expected, "toggling sort_by");

        let mut t2 = base.clone();
        t2.sort_stable_by(
            fn(_a: &String, _b: &String) i32 {
                flip = -flip;
                return flip;
            },
        );
        check_perm_strings(&t2, &expected, "toggling sort_stable_by");

        let mut t3 = base.clone();
        t3.sort_stable_in_place_by(
            fn(_a: &String, _b: &String) i32 {
                flip = -flip;
                return flip;
            },
        );
        check_perm_strings(&t3, &expected, "toggling sort_stable_in_place_by");

        let mut t4 = base.clone();
        let mut pflip = false;
        let _ = t4.as_mut_slice().partition(
            fn(_s: &String) bool {
                pflip = !pflip;
                return pflip;
            },
        );
        check_perm_strings(&t4, &expected, "toggling partition");
    }
}

// Alternating ascending and strictly descending runs of unequal lengths exercise Powersort's
// natural-run detection, merge-tree power calculation, and stability across equal keys.
@test
fn powersort_natural_runs_stay_stable_and_adaptive() {
    let mut a = Vector::<Tagged>::new();
    let mut b = Vector::<Tagged>::new();
    let run_lens: [usize; 9] = [13, 37, 8, 95, 21, 144, 5, 233, 55];
    let mut pos: u32 = 0;
    for r in 0..9usize {
        let len = run_lens[r];
        for k in 0..len {
            // Mix ascending runs (with duplicate keys) and strictly descending runs.
            let key = if r % 2 == 0 {
                (k / 3) as u32
            } else {
                ((len - 1 - k) * 2) as u32
            };
            a.push(Tagged { key: key, pos: pos });
            b.push(Tagged { key: key, pos: pos });
            pos += 1;
        }
    }
    let mut cmps_alloc: u64 = 0;
    a.sort_stable_by(
        fn(x: &Tagged, y: &Tagged) i32 {
            cmps_alloc += 1;
            return x.key.cmp(&y.key);
        },
    );
    for i in 1..a.len() {
        let prev = a.at(i - 1);
        let cur = a.at(i);
        assert(prev.key < cur.key || prev.key == cur.key && prev.pos < cur.pos, "powersort alloc stability");
    }
    // 9 natural runs over ~611 elements merge in far fewer comparisons than n * log2(n) (~6000).
    assert(cmps_alloc <= 3500, "powersort adapts to natural runs");

    b.sort_stable_in_place_by(|x: &Tagged, y: &Tagged| x.key.cmp(&y.key));
    for i in 1..b.len() {
        let prev = b.at(i - 1);
        let cur = b.at(i);
        assert(prev.key < cur.key || prev.key == cur.key && prev.pos < cur.pos, "powersort in-place stability");
    }
}

const SIMD_TEST_SIZES: [usize; 25] = [
    0,
    1,
    2,
    3,
    4,
    5,
    7,
    8,
    9,
    15,
    16,
    17,
    31,
    32,
    33,
    47,
    48,
    63,
    64,
    65,
    66,
    127,
    129,
    511,
    513,
];

fn verify_int_slice_algos<T: Ord + Copy + Clone>(orig: &Vector<T>, tag: str) {
    let n = orig.len();
    let mut want = orig.clone();
    // Closure comparator bypasses SIMD and radix dispatch to serve as an independent oracle.
    want.sort_by(|a: &T, b: &T| a.cmp(b));

    let mut a = orig.clone();
    a.sort();
    assert(a.len() == n, tag);
    for i in 0..n {
        assert(a.at(i).cmp(want.at(i)) == 0, tag);
    }
    assert(a.is_sorted(), tag);

    // Flipping any strictly ordered adjacent pair must make is_sorted return false.
    if n >= 2 {
        let probes: [usize; 4] = [0, n / 4, n / 2, n - 2];
        for p in probes {
            if p + 1 < n && a.at(p).cmp(a.at(p + 1)) < 0 {
                a.swap(p, p + 1);
                assert(!a.is_sorted(), tag);
                a.swap(p, p + 1);
            }
        }
    }

    let mut b = orig.clone();
    b.sort_stable();
    for i in 0..n {
        assert(b.at(i).cmp(want.at(i)) == 0, tag);
    }

    let mut c = orig.clone();
    c.sort_stable_in_place();
    for i in 0..n {
        assert(c.at(i).cmp(want.at(i)) == 0, tag);
    }

    if n > 0 {
        let ks: [usize; 4] = [
            0,
            if n > 1 {
                1
            } else {
                0
            },
            n / 2,
            n - 1,
        ];
        for k in ks {
            let mut s = orig.clone();
            s.as_mut_slice().select_nth_unstable(k);
            assert(s.at(k).cmp(want.at(k)) == 0, tag);
            for i in 0..k {
                assert(s.at(i).cmp(s.at(k)) <= 0, tag);
            }
            for i in k + 1..n {
                assert(s.at(i).cmp(s.at(k)) >= 0, tag);
            }
            s.sort_by(|x: &T, y: &T| x.cmp(y));
            for i in 0..n {
                assert(s.at(i).cmp(want.at(i)) == 0, tag);
            }
        }
    }
}

fn fill_pattern_u64(kind: u32, n: usize, seed: u64) Vector<u64> {
    let mut rng = random::Pcg32::new(seed, 19);
    let mut v = Vector::<u64>::with_capacity(n);
    for i in 0..n {
        let r0 = rng.next_u32() as u64;
        let r1 = rng.next_u32() as u64;
        let x: u64 = switch kind {
            0 => r0 << 32 | r1,
            1 => i as u64,
            2 => (n - i) as u64,
            3 => 0x5555_5555_5555_5555,
            _ => switch rng.next_u32() % 4 {
                0 => 0,
                1 => 1,
                2 => 0x8000_0000_0000_0000,
                _ => u64::MAX,
            },
        };
        v.push(x);
    }
    return v;
}

@test
fn simd_sort_select_is_sorted_all_integer_types() {
    for n in SIMD_TEST_SIZES {
        for kind in 0..5u32 {
            let raw = fill_pattern_u64(kind, n, 1000 + n as u64 * 13 + kind as u64);

            let mut v_i8 = Vector::<i8>::with_capacity(n);
            let mut v_u8 = Vector::<u8>::with_capacity(n);
            let mut v_i16 = Vector::<i16>::with_capacity(n);
            let mut v_u16 = Vector::<u16>::with_capacity(n);
            let mut v_i32 = Vector::<i32>::with_capacity(n);
            let mut v_u32 = Vector::<u32>::with_capacity(n);
            let mut v_i64 = Vector::<i64>::with_capacity(n);
            let mut v_u64 = Vector::<u64>::with_capacity(n);
            let mut v_isize = Vector::<isize>::with_capacity(n);
            let mut v_usize = Vector::<usize>::with_capacity(n);

            for i in 0..n {
                let x = *raw.at(i);
                // Mix extreme boundary values in pattern 4 and random pattern 0.
                let b8: u8 = if kind == 4 && i % 5 == 0 {
                    0x80
                } else if kind == 4 && i % 5 == 1 {
                    0x7F
                } else {
                    (x & 0xFF) as u8
                };
                let b16: u16 = if kind == 4 && i % 5 == 0 {
                    0x8000
                } else if kind == 4 && i % 5 == 1 {
                    0x7FFF
                } else {
                    (x & 0xFFFF) as u16
                };
                let b32: u32 = if kind == 4 && i % 5 == 0 {
                    0x8000_0000
                } else if kind == 4 && i % 5 == 1 {
                    0x7FFF_FFFF
                } else {
                    (x & 0xFFFF_FFFF) as u32
                };
                v_i8.push(b8 as i8);
                v_u8.push(b8);
                v_i16.push(b16 as i16);
                v_u16.push(b16);
                v_i32.push(b32 as i32);
                v_u32.push(b32);
                v_i64.push(x as i64);
                v_u64.push(x);
                v_isize.push(x as isize);
                v_usize.push(x as usize);
            }

            verify_int_slice_algos(&v_i8, "i8");
            verify_int_slice_algos(&v_u8, "u8");
            verify_int_slice_algos(&v_i16, "i16");
            verify_int_slice_algos(&v_u16, "u16");
            verify_int_slice_algos(&v_i32, "i32");
            verify_int_slice_algos(&v_u32, "u32");
            verify_int_slice_algos(&v_i64, "i64");
            verify_int_slice_algos(&v_u64, "u64");
            verify_int_slice_algos(&v_isize, "isize");
            verify_int_slice_algos(&v_usize, "usize");
        }
    }
}

fn verify_f32_bit_exact(orig: &Vector<f32>) {
    let n = orig.len();
    let mut want = orig.clone();
    want.sort_by(|a: &f32, b: &f32| a.cmp(b));

    let mut a = orig.clone();
    a.sort();
    for i in 0..n {
        assert(a.at(i).to_bits() == want.at(i).to_bits(), "f32 sort bit-exact");
    }
    assert(a.is_sorted(), "f32 is_sorted true");
    if n >= 2 {
        for p in [0usize, n / 3, n / 2, n - 2] {
            if p + 1 < n && a.at(p).cmp(a.at(p + 1)) < 0 {
                a.swap(p, p + 1);
                assert(!a.is_sorted(), "f32 is_sorted false on inversion");
                a.swap(p, p + 1);
            }
        }
    }

    let mut b = orig.clone();
    b.sort_stable();
    for i in 0..n {
        assert(b.at(i).to_bits() == want.at(i).to_bits(), "f32 sort_stable bit-exact");
    }

    let mut c = orig.clone();
    c.sort_stable_in_place();
    for i in 0..n {
        assert(c.at(i).to_bits() == want.at(i).to_bits(), "f32 sort_stable_in_place bit-exact");
    }

    if n > 0 {
        for k in [0usize, n / 2, n - 1] {
            let mut s = orig.clone();
            s.as_mut_slice().select_nth_unstable(k);
            assert(s.at(k).to_bits() == want.at(k).to_bits(), "f32 select_nth_unstable bit-exact");
            for i in 0..k {
                assert(s.at(i).cmp(s.at(k)) <= 0, "f32 select lo");
            }
            for i in k + 1..n {
                assert(s.at(i).cmp(s.at(k)) >= 0, "f32 select hi");
            }
            s.sort_by(|x: &f32, y: &f32| x.cmp(y));
            for i in 0..n {
                assert(s.at(i).to_bits() == want.at(i).to_bits(), "f32 select perm bit-exact");
            }
        }
    }
}

fn verify_f64_bit_exact(orig: &Vector<f64>) {
    let n = orig.len();
    let mut want = orig.clone();
    want.sort_by(|a: &f64, b: &f64| a.cmp(b));

    let mut a = orig.clone();
    a.sort();
    for i in 0..n {
        assert(a.at(i).to_bits() == want.at(i).to_bits(), "f64 sort bit-exact");
    }
    assert(a.is_sorted(), "f64 is_sorted true");
    if n >= 2 {
        for p in [0usize, n / 3, n / 2, n - 2] {
            if p + 1 < n && a.at(p).cmp(a.at(p + 1)) < 0 {
                a.swap(p, p + 1);
                assert(!a.is_sorted(), "f64 is_sorted false on inversion");
                a.swap(p, p + 1);
            }
        }
    }

    let mut b = orig.clone();
    b.sort_stable();
    for i in 0..n {
        assert(b.at(i).to_bits() == want.at(i).to_bits(), "f64 sort_stable bit-exact");
    }

    let mut c = orig.clone();
    c.sort_stable_in_place();
    for i in 0..n {
        assert(c.at(i).to_bits() == want.at(i).to_bits(), "f64 sort_stable_in_place bit-exact");
    }

    if n > 0 {
        for k in [0usize, n / 2, n - 1] {
            let mut s = orig.clone();
            s.as_mut_slice().select_nth_unstable(k);
            assert(s.at(k).to_bits() == want.at(k).to_bits(), "f64 select_nth_unstable bit-exact");
            for i in 0..k {
                assert(s.at(i).cmp(s.at(k)) <= 0, "f64 select lo");
            }
            for i in k + 1..n {
                assert(s.at(i).cmp(s.at(k)) >= 0, "f64 select hi");
            }
            s.sort_by(|x: &f64, y: &f64| x.cmp(y));
            for i in 0..n {
                assert(s.at(i).to_bits() == want.at(i).to_bits(), "f64 select perm bit-exact");
            }
        }
    }
}

@test
fn simd_float_total_order_bit_exact() {
    let f32_edges: [u32; 16] = [
        0xFFFF_FFFF, // -NaN max payload
        0xFFC0_0001, // -qNaN
        0xFF80_0001, // -sNaN
        0xFF80_0000, // -Inf
        0xFF7F_FFFF, // -f32::MAX
        0xBF80_0000, // -1.0
        0x8000_0001, // -subnormal min
        0x8000_0000, // -0.0
        0x0000_0000, // +0.0
        0x0000_0001, // +subnormal min
        0x3F80_0000, // +1.0
        0x7F7F_FFFF, // +f32::MAX
        0x7F80_0000, // +Inf
        0x7F80_0001, // +sNaN
        0x7FC0_0001, // +qNaN
        0x7FFF_FFFF, // +NaN max payload
    ];
    let f64_edges: [u64; 16] = [
        0xFFFF_FFFF_FFFF_FFFF, // -NaN max payload
        0xFFF8_0000_0000_0001, // -qNaN
        0xFFF0_0000_0000_0001, // -sNaN
        0xFFF0_0000_0000_0000, // -Inf
        0xFFEF_FFFF_FFFF_FFFF, // -f64::MAX
        0xBFF0_0000_0000_0000, // -1.0
        0x8000_0000_0000_0001, // -subnormal min
        0x8000_0000_0000_0000, // -0.0
        0x0000_0000_0000_0000, // +0.0
        0x0000_0000_0000_0001, // +subnormal min
        0x3FF0_0000_0000_0000, // +1.0
        0x7FEF_FFFF_FFFF_FFFF, // +f64::MAX
        0x7FF0_0000_0000_0000, // +Inf
        0x7FF0_0000_0000_0001, // +sNaN
        0x7FF8_0000_0000_0001, // +qNaN
        0x7FFF_FFFF_FFFF_FFFF, // +NaN max payload
    ];

    // Explicit -0.0 vs +0.0 order check across SIMD is_sorted and sort.
    let mut z32: [f32; 8] = [
        f32::from_bits(0x0000_0000),
        f32::from_bits(0x8000_0000),
        f32::from_bits(0x0000_0000),
        f32::from_bits(0x8000_0000),
        1.0,
        -1.0,
        f32::from_bits(0x7FC0_0001),
        f32::from_bits(0xFFC0_0001),
    ];
    assert(!z32[0..].is_sorted(), "f32 +0.0 before -0.0 is not sorted");
    z32[0..].sort();
    assert(z32[0..].is_sorted(), "f32 sorted after sort");
    assert(z32[0].to_bits() == 0xFFC0_0001, "f32 -NaN first");
    assert(z32[2].to_bits() == 0x8000_0000 && z32[3].to_bits() == 0x8000_0000, "f32 -0.0 before +0.0");
    assert(z32[4].to_bits() == 0x0000_0000 && z32[5].to_bits() == 0x0000_0000, "f32 +0.0 after -0.0");
    assert(z32[7].to_bits() == 0x7FC0_0001, "f32 +NaN last");

    let mut z64: [f64; 6] = [
        f64::from_bits(0x0000_0000_0000_0000),
        f64::from_bits(0x8000_0000_0000_0000),
        1.0,
        -1.0,
        f64::from_bits(0x7FF8_0000_0000_0001),
        f64::from_bits(0xFFF8_0000_0000_0001),
    ];
    assert(!z64[0..].is_sorted(), "f64 +0.0 before -0.0 is not sorted");
    z64[0..].sort();
    assert(z64[0..].is_sorted(), "f64 sorted after sort");
    assert(z64[0].to_bits() == 0xFFF8_0000_0000_0001, "f64 -NaN first");
    assert(z64[2].to_bits() == 0x8000_0000_0000_0000, "f64 -0.0 before +0.0");
    assert(z64[3].to_bits() == 0x0000_0000_0000_0000, "f64 +0.0 after -0.0");
    assert(z64[5].to_bits() == 0x7FF8_0000_0000_0001, "f64 +NaN last");

    let mut rng = random::Pcg32::new(4242, 7);
    for n in [0usize, 1, 2, 3, 4, 8, 15, 16, 17, 31, 32, 33, 64, 65, 130, 511, 513, 600] {
        let mut v32 = Vector::<f32>::with_capacity(n);
        let mut v64 = Vector::<f64>::with_capacity(n);
        for i in 0..n {
            if i % 3 == 0 {
                let idx = rng.next_u32() as usize % 16;
                v32.push(f32::from_bits(f32_edges[idx]));
                v64.push(f64::from_bits(f64_edges[idx]));
            } else {
                let bits32 = rng.next_u32();
                let bits64 = rng.next_u32() as u64 << 32 | rng.next_u32() as u64;
                v32.push(f32::from_bits(bits32));
                v64.push(f64::from_bits(bits64));
            }
        }
        verify_f32_bit_exact(&v32);
        verify_f64_bit_exact(&v64);
    }
}

const fn ctfe_sort_i32_40() ([i32; 40], bool, bool) {
    let mut a: [i32; 40] = [
        19,
        -5,
        42,
        0,
        i32::MAX,
        i32::MIN,
        7,
        7,
        -100,
        3,
        11,
        2,
        -1,
        88,
        15,
        -42,
        9,
        4,
        6,
        1,
        -7,
        100,
        50,
        -50,
        25,
        -25,
        12,
        -12,
        8,
        -8,
        33,
        -33,
        14,
        -14,
        21,
        -21,
        0,
        5,
        -3,
        18,
    ];
    let before = a[0..].is_sorted();
    a[0..].sort();
    let after = a[0..].is_sorted();
    return (a, before, after);
}

const fn ctfe_sort_u8_80() ([u8; 80], bool) {
    let mut a: [u8; 80] = [0; 80];
    let mut x: u32 = 17;
    for i in 0..80usize {
        x = x.wrapping_mul(1103515245).wrapping_add(12345);
        a[i] = (x >> 16 & 0xFF) as u8;
    }
    a[0] = 255;
    a[79] = 0;
    a[0..].sort();
    return (a, a[0..].is_sorted());
}

const fn ctfe_sort_i64_24() ([i64; 24], bool) {
    let mut a: [i64; 24] = [
        10,
        -10,
        i64::MAX,
        i64::MIN,
        0,
        1,
        -1,
        50,
        -50,
        2,
        -2,
        100,
        -100,
        7,
        7,
        -7,
        3,
        -3,
        42,
        -42,
        999,
        -999,
        5,
        -5,
    ];
    a[0..].sort();
    return (a, a[0..].is_sorted());
}

const fn ctfe_sort_f32_12() ([f32; 12], bool) {
    let mut a: [f32; 12] = [
        3.5,
        f32::from_bits(0x0000_0000),
        -2.25,
        f32::from_bits(0x8000_0000),
        1.0,
        -100.0,
        f32::from_bits(0x0000_0001),
        f32::from_bits(0x8000_0001),
        0.5,
        -0.5,
        10.0,
        -10.0,
    ];
    a[0..].sort();
    return (a, a[0..].is_sorted());
}

const fn ctfe_sort_f64_10() ([f64; 10], bool) {
    let mut a: [f64; 10] = [
        f64::from_bits(0x0000_0000_0000_0000),
        f64::from_bits(0x8000_0000_0000_0000),
        -5.0,
        5.0,
        1.25,
        -1.25,
        f64::from_bits(0x0000_0000_0000_0001),
        f64::from_bits(0x8000_0000_0000_0001),
        0.25,
        -0.25,
    ];
    a[0..].sort();
    return (a, a[0..].is_sorted());
}

const CTFE_I32: ([i32; 40], bool, bool) = ctfe_sort_i32_40();
const CTFE_U8: ([u8; 80], bool) = ctfe_sort_u8_80();
const CTFE_I64: ([i64; 24], bool) = ctfe_sort_i64_24();
const CTFE_F32: ([f32; 12], bool) = ctfe_sort_f32_12();
const CTFE_F64: ([f64; 10], bool) = ctfe_sort_f64_10();

@test
fn simd_sort_and_is_sorted_in_comptime() {
    assert(!CTFE_I32.1, "ctfe i32 unsorted before");
    assert(CTFE_I32.2, "ctfe i32 sorted after");
    assert(CTFE_I32.0[0] == i32::MIN && CTFE_I32.0[39] == i32::MAX, "ctfe i32 extremes");
    for i in 1..40usize {
        assert(CTFE_I32.0[i - 1] <= CTFE_I32.0[i], "ctfe i32 order");
    }

    assert(CTFE_U8.1, "ctfe u8 sorted");
    assert(CTFE_U8.0[0] == 0 && CTFE_U8.0[79] == 255, "ctfe u8 extremes");
    for i in 1..80usize {
        assert(CTFE_U8.0[i - 1] <= CTFE_U8.0[i], "ctfe u8 order");
    }

    assert(CTFE_I64.1, "ctfe i64 sorted");
    assert(CTFE_I64.0[0] == i64::MIN && CTFE_I64.0[23] == i64::MAX, "ctfe i64 extremes");
    for i in 1..24usize {
        assert(CTFE_I64.0[i - 1] <= CTFE_I64.0[i], "ctfe i64 order");
    }

    assert(CTFE_F32.1, "ctfe f32 sorted");
    assert(
        CTFE_F32.0[4].to_bits() == 0x8000_0001 && CTFE_F32.0[5].to_bits() == 0x8000_0000,
        "ctfe f32 -subnormal < -0.0",
    );
    assert(
        CTFE_F32.0[6].to_bits() == 0x0000_0000 && CTFE_F32.0[7].to_bits() == 0x0000_0001,
        "ctfe f32 +0.0 < +subnormal",
    );

    assert(CTFE_F64.1, "ctfe f64 sorted");
    assert(
        CTFE_F64.0[3].to_bits() == 0x8000_0000_0000_0001 && CTFE_F64.0[4].to_bits() == 0x8000_0000_0000_0000,
        "ctfe f64 -subnormal < -0.0",
    );
    assert(
        CTFE_F64.0[5].to_bits() == 0x0000_0000_0000_0000 && CTFE_F64.0[6].to_bits() == 0x0000_0000_0000_0001,
        "ctfe f64 +0.0 < +subnormal",
    );
}

const fn adv_unpop(h: &mut Vector<usize>, pos: &mut Vector<usize>, m: &mut usize, v: usize) {
    let e = h[v];
    let mut u = v;
    while u > 1 {
        let pk = h[u / 2];
        h[u] = pk;
        pos[pk] = u;
        u /= 2;
    }
    let mm = *m;
    h[1] = mm;
    pos[mm] = 1;
    h[mm + 1] = e;
    pos[e] = mm + 1;
    *m = mm + 1;
}

// Reverse-pop max-heap keys 0..n that make top-down binary heapsort compare keys 0 and 1 on ~3/8 of pops.
fn adv_heap_keys(n: usize) Vector<usize> {
    let mut h = Vector::<usize>::with_capacity(n + 2);
    h.resize_default(n + 2);
    let mut pos = Vector::<usize>::with_capacity(n + 2);
    pos.resize_default(n + 2);
    let mut m: usize = 2;
    h[1] = 1;
    pos[1] = 1;
    h[2] = 0;
    pos[0] = 2;
    while m < n {
        let x = pos[0];
        let y = pos[1];
        let j = x / 2;
        if (x ^ y) == 1 && j % 4 == 0 && j >= 4 && (x > y && x == m || y >= x && y == m) {
            let steps: [usize; 6] = [j + 1, j, j + 2, j + 3, j, j];
            for s in steps {
                if m < n {
                    adv_unpop(&mut h, &mut pos, &mut m, s);
                }
            }
            if m < n {
                adv_unpop(&mut h, &mut pos, &mut m, pos[0]);
            }
            if m < n {
                adv_unpop(&mut h, &mut pos, &mut m, pos[1]);
            }
        } else {
            adv_unpop(&mut h, &mut pos, &mut m, pos[0]);
            if m < n && (pos[0] ^ pos[1]) != 1 {
                adv_unpop(&mut h, &mut pos, &mut m, pos[1]);
            }
        }
    }
    let mut out = Vector::<usize>::with_capacity(n);
    for i in 1..n + 1 {
        out.push(h[i]);
    }
    return out;
}

const fn adv_unbreak_patterns(a: &mut Vector<usize>) {
    let n = a.len();
    if n < 8 {
        return;
    }
    let mut seed = n as u64;
    let mut mask: usize = 1;
    while mask < n && mask <= usize::MAX / 2 {
        mask = mask << 1;
    }
    mask = if mask >= n {
        mask - 1
    } else {
        usize::MAX
    };
    let pos = n / 4 * 2;
    let mut p0: [usize; 3] = [0; 3];
    let mut p1: [usize; 3] = [0; 3];
    for i in 0..3usize {
        seed = seed ^ seed << 13;
        seed = seed ^ seed >> 7;
        seed = seed ^ seed << 17;
        let mut other = seed as usize & mask;
        if other >= n {
            other = other % n;
        }
        p0[i] = pos - 1 + i;
        p1[i] = other;
    }
    let mut i: usize = 3;
    while i > 0 {
        i -= 1;
        let t = a[p0[i]];
        a[p0[i]] = a[p1[i]];
        a[p1[i]] = t;
    }
}

const fn adv_partition_lomuto(a: &mut Vector<usize>, pi: usize) usize {
    let n = a.len();
    let t0 = a[0];
    a[0] = a[pi];
    a[pi] = t0;
    let piv = a[0];
    let mut l: usize = 1;
    while l < n && a[l] < piv {
        l += 1;
    }
    let mut r = n;
    while l < r && !(a[r - 1] < piv) {
        r -= 1;
    }
    let mut split = l;
    if l < r {
        let first = a[l];
        let mut lt = l;
        for i in l + 1..r {
            let is_left = a[i] < piv;
            a[i - 1] = a[lt];
            a[lt] = a[i];
            lt += is_left as usize;
        }
        let is_left = first < piv;
        a[r - 1] = a[lt];
        a[lt] = first;
        lt += is_left as usize;
        split = lt;
    }
    let mid = split - 1;
    let tm = a[0];
    a[0] = a[mid];
    a[mid] = tm;
    return mid;
}

// Wrap a payload of keys 0..payload_n with inverted ninther/break-patterns/Lomuto layers so PDQSort
// exhausts `limit` and delivers the exact payload to `pdq_fallback`.
fn build_pdq_adversary(payload: &Vector<usize>) Vector<usize> {
    let payload_n = payload.len();
    let mut total = payload_n;
    let mut levels: usize = 0;
    for _ in 0..10 {
        levels = 64 - (total as u64).leading_zeros() + 1;
        total = payload_n + 9 * levels;
    }
    let mut cur = payload.clone();
    for k in 1..levels + 1 {
        let prev_n = cur.len();
        let len = prev_n + 9;
        let q = len / 4;
        let pos: [usize; 9] = [q - 1, q, q + 1, 2 * q - 1, 2 * q, 2 * q + 1, 3 * q - 1, 3 * q, 3 * q + 1];
        let mut markers = Vector::<usize>::with_capacity(len);
        for i in 0..len {
            markers.push(i);
        }
        for p in pos {
            markers[p] = len;
        }
        if k == levels {
            markers[pos[0]] = len + 1;
        }
        let mid = adv_partition_lomuto(&mut markers, pos[4]);
        assert_eq(mid, prev_n);
        let batch = payload_n + k - 1;
        let mut next = Vector::<usize>::with_capacity(len);
        next.resize_default(len);
        for p in pos {
            next[p] = batch;
        }
        if k == levels {
            next[pos[0]] = payload_n + levels;
        }
        for j in 0..mid {
            next[markers[j]] = cur[j];
        }
        if k < levels {
            adv_unbreak_patterns(&mut next);
        }
        cur = next;
    }
    return cur;
}

static mut ADV_PAIR_CMPS: u64 = 0;
static mut ADV_TOTAL_CMPS: u64 = 0;

@derive(Copy, Eq)
struct AdvKey {
    pub k: usize,
}

extend AdvKey as Ord {
    pub fn cmp(self: &AdvKey, other: &AdvKey) i32 {
        unsafe ADV_TOTAL_CMPS += 1;
        if self.k == 0 && other.k == 1 || self.k == 1 && other.k == 0 {
            unsafe ADV_PAIR_CMPS += 1;
        }
        return self.k.cmp(&other.k);
    }
}

@test
fn pdq_fallback_avoids_quadratic_pair_comparisons() {
    let n: usize = 2000;
    let payload = adv_heap_keys(n);
    let raw = build_pdq_adversary(&payload);
    let total = raw.len();
    let mut v = Vector::<AdvKey>::with_capacity(total);
    for x in raw.as_slice() {
        v.push(AdvKey { k: x });
    }
    let _ = unsafe sc_lk_stats_enable();
    let mut before: [u64; 2] = [0, 0];
    let mut after: [u64; 2] = [0, 0];
    unsafe {
        ADV_PAIR_CMPS = 0;
        ADV_TOTAL_CMPS = 0;
        sc_lk_counts(&mut before[0]);
    }
    v.sort();
    unsafe sc_lk_counts(&mut after[0]);
    assert_eq(after[0], before[0]);
    assert_eq(after[1], before[1]);
    for i in 1..total {
        assert(v[i - 1].k <= v[i].k, "adversarial sort result must be sorted");
    }
    assert_eq(v[0].k, 0);
    assert_eq(v[1].k, 1);
    assert_eq(v[total - 1].k, n + (64 - (total as u64).leading_zeros() + 1));
    // Binary heapsort fallback compares keys (0, 1) ~3/8 * n (~750) times; Powersort+SymMerge keeps it O(log n).
    assert(unsafe ADV_PAIR_CMPS < 32, "keys 0 and 1 compared too many times in pdq fallback");
    // Total comparisons stay O(n log n).
    assert(unsafe ADV_TOTAL_CMPS < total as u64 * 32, "total comparisons exceeded O(n log n)");
}

// Exercise `pdq_fallback` inside CTFE: 105 elements (33-element heap payload + 8 steering levels of 9) of a
// non-primitive struct so `simd_sort_dispatch` is skipped and `sort_pdq` exhausts `limit` at compile time.
@derive(Copy, Eq)
struct CtfeKey {
    pub k: u32,
}

extend CtfeKey as Ord {
    pub const fn cmp(self: &CtfeKey, other: &CtfeKey) i32 {
        if self.k < other.k {
            return -1;
        }
        if self.k > other.k {
            return 1;
        }
        return 0;
    }
}

const fn ctfe_pdq_fallback() bool {
    let raw: [u32; 105] = [
        28,
        23,
        31,
        22,
        18,
        36,
        26,
        21,
        36,
        33,
        33,
        34,
        34,
        34,
        35,
        35,
        36,
        36,
        37,
        37,
        38,
        38,
        38,
        39,
        39,
        41,
        40,
        40,
        39,
        38,
        36,
        35,
        33,
        5,
        17,
        29,
        37,
        33,
        25,
        19,
        20,
        10,
        2,
        35,
        33,
        30,
        35,
        37,
        36,
        0,
        39,
        40,
        40,
        40,
        35,
        14,
        34,
        13,
        12,
        36,
        3,
        15,
        16,
        27,
        33,
        34,
        34,
        34,
        33,
        35,
        38,
        37,
        38,
        38,
        38,
        37,
        39,
        40,
        40,
        40,
        39,
        39,
        37,
        36,
        36,
        35,
        37,
        33,
        39,
        6,
        34,
        8,
        9,
        11,
        24,
        38,
        1,
        32,
        33,
        34,
        35,
        4,
        37,
        7,
        39,
    ];
    let mut a: [CtfeKey; 105] = [CtfeKey { k: 0 }; 105];
    let mut i: usize = 0;
    while i < 105 {
        a[i] = CtfeKey { k: raw[i] };
        i += 1;
    }
    a[0..].sort();
    let mut ok = true;
    let mut j: usize = 1;
    while j < 105 {
        if a[j - 1].k > a[j].k {
            ok = false;
        }
        j += 1;
    }
    return ok && a[0].k == 0 && a[1].k == 1 && a[104].k == 41;
}

const CTFE_PDQ_OK: bool = ctfe_pdq_fallback();

@test
fn ctfe_sort_hits_pdq_fallback() {
    assert(CTFE_PDQ_OK, "ctfe pdq_fallback sort");
}
