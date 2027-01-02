// Tests for LIR range analysis, relational bounds, overflow elision,
// binomial final-value recurrences, and SSO String constant folding.
import std::map as map;
import tests::cli_harness as cli;

// --- 2D flattened grid indexing `grid[r * cols + c]` ---

@noinline
const fn rr_grid_sum(grid: []u64, rows: usize, cols: usize) u64 {
    if rows * cols > grid.len() {
        return 0;
    }
    let mut sum: u64 = 0;
    for r in 0..rows {
        for c in 0..cols {
            sum += grid[r * cols + c];
        }
    }
    return sum;
}

@test
fn grid_flattened_bounds_and_edge_cases() {
    let empty: [u64; 0] = [];
    assert_eq(rr_grid_sum(empty[0..0], 0, 0), 0u64);
    assert_eq(rr_grid_sum(empty[0..0], 0, 5), 0u64);
    assert_eq(rr_grid_sum(empty[0..0], 5, 0), 0u64);
    assert_eq(rr_grid_sum(empty[0..0], 2, 2), 0u64);

    let single: [u64; 1] = [42];
    assert_eq(rr_grid_sum(single[0..1], 1, 1), 42u64);

    let mut grid: [u64; 63] = [0; 63];
    let mut want: u64 = 0;
    for i in 0..63usize {
        grid[i] = i as u64 * 3 + 1;
        want += grid[i];
    }
    assert_eq(rr_grid_sum(grid[0..63], 7, 9), want);
    assert_eq(rr_grid_sum(grid[0..12], 4, 4), 0u64);
}

@test(should_panic)
fn grid_mul_overflow_still_traps() {
    let data: [u64; 4] = [1, 2, 3, 4];
    let _ = rr_grid_sum(data[0..4], usize::MAX, 2);
}

// --- Mirrored reverse-index `s[n - 1 - i]` ---

@noinline
const fn rr_rev_in_place(s: []mut u64) {
    let n = s.len();
    for i in 0..n / 2 {
        let tmp = s[i];
        s[i] = s[n - 1 - i];
        s[n - 1 - i] = tmp;
    }
}

@noinline
const fn rr_rev_sub_add(s: []u64) u64 {
    let n = s.len();
    let mut acc: u64 = 0;
    for i in 0..n {
        acc = acc.wrapping_add(s[n - (i + 1)]);
    }
    return acc;
}

@test
fn mirrored_reverse_index_edge_cases() {
    let mut empty: [u64; 0] = [];
    rr_rev_in_place(empty[0..0]);
    assert_eq(rr_rev_sub_add(empty[0..0]), 0u64);

    let mut one: [u64; 1] = [99];
    rr_rev_in_place(one[0..1]);
    assert_eq(one[0], 99u64);
    assert_eq(rr_rev_sub_add(one[0..1]), 99u64);

    let mut odd: [u64; 11] = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
    rr_rev_in_place(odd[0..11]);
    for i in 0..11usize {
        assert_eq(odd[i], (11 - i) as u64);
    }
    assert_eq(rr_rev_sub_add(odd[0..11]), 66u64);

    let mut even: [u64; 16] = [0; 16];
    for i in 0..16usize {
        even[i] = i as u64 + 10;
    }
    rr_rev_in_place(even[0..16]);
    for i in 0..16usize {
        assert_eq(even[i], (25 - i) as u64);
    }
}

// --- Scaled pair/triple index `s[k * i + d]` in `0..(s.len() / k)` ---

@noinline
const fn rr_pair_sum(s: []u64) u64 {
    let mut sum: u64 = 0;
    for i in 0..s.len() / 2 {
        sum += s[2 * i] + s[2 * i + 1];
    }
    return sum;
}

@noinline
const fn rr_triple_sum(s: []u64) u64 {
    let mut sum: u64 = 0;
    for i in 0..s.len() / 3 {
        sum += s[3 * i] + s[3 * i + 1] + s[3 * i + 2];
    }
    return sum;
}

@noinline
const fn rr_pair_oob(s: []u64) u64 {
    let mut sum: u64 = 0;
    for i in 0..s.len() / 2 + 1 {
        sum += s[2 * i + 1];
    }
    return sum;
}

@test
fn scaled_affine_index_edge_cases() {
    let empty: [u64; 0] = [];
    assert_eq(rr_pair_sum(empty[0..0]), 0u64);
    assert_eq(rr_triple_sum(empty[0..0]), 0u64);

    let data: [u64; 11] = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
    assert_eq(rr_pair_sum(data[0..1]), 0u64);
    assert_eq(rr_pair_sum(data[0..2]), 3u64);
    assert_eq(rr_pair_sum(data[0..3]), 3u64);
    assert_eq(rr_pair_sum(data[0..10]), 55u64);
    assert_eq(rr_pair_sum(data[0..11]), 55u64);

    assert_eq(rr_triple_sum(data[0..2]), 0u64);
    assert_eq(rr_triple_sum(data[0..3]), 6u64);
    assert_eq(rr_triple_sum(data[0..5]), 6u64);
    assert_eq(rr_triple_sum(data[0..9]), 45u64);
    assert_eq(rr_triple_sum(data[0..11]), 45u64);
}

@test(should_panic)
fn scaled_affine_oob_still_traps() {
    let data: [u64; 4] = [1, 2, 3, 4];
    let _ = rr_pair_oob(data[0..4]);
}

// --- `Vector::with_capacity(n)` push loop ---

@noinline
fn rr_vec_push(n: usize) Vector<u64> {
    let mut v = Vector::<u64>::with_capacity(n);
    for i in 0..n {
        v.push(i as u64);
    }
    return v;
}

@noinline
fn rr_vec_push_sum(n: usize) u64 {
    let mut v = Vector::<u64>::with_capacity(n);
    for i in 0..n {
        v.push(i as u64);
    }
    let mut sum: u64 = 0;
    for i in 0..v.len() {
        sum += v[i];
    }
    return sum;
}

@noinline
fn rr_vec_under_cap(n: usize) Vector<u64> {
    let mut v = Vector::<u64>::with_capacity(2);
    for i in 0..n {
        v.push(i as u64);
    }
    return v;
}

@test
fn vector_with_capacity_push_and_growth() {
    let sizes: [usize; 7] = [0, 1, 2, 3, 4, 17, 64];
    for si in 0..7usize {
        let n = sizes[si];
        let v = rr_vec_push(n);
        assert_eq(v.len(), n);
        assert(v.capacity() >= n, "capacity >= n");
        for i in 0..n {
            assert_eq(v[i], i as u64);
        }
        let want = if n == 0 {
            0u64
        } else {
            n as u64 * (n - 1) as u64 / 2
        };
        assert_eq(rr_vec_push_sum(n), want);
    }
    // Insufficient initial capacity must still grow cleanly.
    let g = rr_vec_under_cap(16);
    assert_eq(g.len(), 16usize);
    for i in 0..16usize {
        assert_eq(g[i], i as u64);
    }
}

// --- `DefaultHasher::write` / `Map<str, i64>` `< 8B` tail ---

@noinline
const fn rr_hash_bytes(s: []u8) u64 {
    let mut h = map::DefaultHasher::new();
    h.write(s);
    return h.finish();
}

@noinline
fn rr_map_get(m: &map::Map<str, i64>, k: str) i64 {
    return switch m.get(&k) {
        Some(v) => *v,
        None => 0,
    };
}

@test
fn hasher_short_tail_and_map_lookup() {
    let mut m = map::Map::<str, i64>::new();
    let keys: [str; 12] = [
        "",
        "a",
        "ab",
        "abc",
        "abcd",
        "abcde",
        "abcdef",
        "abcdefg",
        "abcdefgh",
        "abcdefghi",
        "0123456789abcde",
        "0123456789abcdef0123456",
    ];
    let mut buf: [u8; 24] = [0; 24];
    for i in 0..24usize {
        buf[i] = i as u8 + 65u8;
    }
    for len in 0..24usize {
        let _ = rr_hash_bytes(buf[0..len]);
    }
    for i in 0..12usize {
        let k = keys[i];
        m.insert(k, i as i64 * 10 + 7);
    }
    for i in 0..12usize {
        assert_eq(rr_map_get(&m, keys[i]), i as i64 * 10 + 7);
    }
    assert_eq(rr_map_get(&m, "missing"), 0i64);
    assert_eq(rr_map_get(&m, "z"), 0i64);
}

// --- Range-check combining `c >= b'0' && c <= b'9'` ---

@noinline
const fn rr_digit_val(c: u8) u8 {
    if c >= 48u8 && c <= 57u8 {
        return c - 48u8;
    }
    return 255u8;
}

@noinline
const fn rr_high_range(c: u8) u8 {
    if c >= 250u8 && c <= 255u8 {
        return c - 250u8;
    }
    return 255u8;
}

@noinline
const fn rr_wrap_underflow(c: u8) u8 {
    if c.wrapping_sub(48u8) <= 220u8 {
        return c - 48u8;
    }
    return 0u8;
}

@test
fn range_check_combining_exhaustive() {
    for x in 0..256u32 {
        let c = x as u8;
        let want_d = if c >= 48u8 && c <= 57u8 {
            c - 48u8
        } else {
            255u8
        };
        assert_eq(rr_digit_val(c), want_d);
        let want_h = if c >= 250u8 {
            c - 250u8
        } else {
            255u8
        };
        assert_eq(rr_high_range(c), want_h);
    }
}

@test(should_panic)
fn wrapping_sub_range_still_traps_on_underflow() {
    // 10u8.wrapping_sub(48u8) == 218 <= 220, so `c - 48u8` MUST still trap!
    let _ = rr_wrap_underflow(10u8);
}

// --- `final_values` binomial 64-bit lowering & edge cases ---

@noinline
const fn rr_tri_i32_exc(n: i32) i32 {
    let mut sum: i32 = 0;
    for i in 0..n {
        sum = sum.wrapping_add(i);
    }
    return sum;
}

@noinline
const fn rr_tri_i32_inc(n: i32) i32 {
    let mut sum: i32 = 0;
    for i in 1..=n {
        sum = sum.wrapping_add(i);
    }
    return sum;
}

@noinline
const fn rr_tri_u32_exc(n: u32) u32 {
    let mut sum: u32 = 0;
    for i in 0..n {
        sum = sum.wrapping_add(i);
    }
    return sum;
}

@noinline
const fn rr_tri_u32_inc(n: u32) u32 {
    let mut sum: u32 = 0;
    for i in 1..=n {
        sum = sum.wrapping_add(i);
    }
    return sum;
}

@noinline
const fn rr_tri_i64_small(n: u32) i64 {
    let mut sum: i64 = 0;
    for i in 0..n as u64 {
        sum = sum.wrapping_add(i as i64);
    }
    return sum;
}

@noinline
const fn rr_tri_i64_bounded(n: i64) i64 {
    if n < 0 || n > 1000000 {
        return 0;
    }
    let mut sum: i64 = 0;
    for i in 0..n {
        sum = sum.wrapping_add(i);
    }
    return sum;
}

@noinline
const fn rr_tri_i64_unbounded(n: i64) i64 {
    let mut sum: i64 = 0;
    for i in 0..n {
        sum = sum.wrapping_add(i);
    }
    return sum;
}

@test
fn final_values_binomial_edge_cases() {
    // Signed i32 exclusive and inclusive across negative, zero, small, and INT32_MIN / INT32_MAX.
    let i32_cases: [i32; 9] = [i32::MIN, -100, -1, 0, 1, 2, 10, 10000, i32::MAX];
    for ci in 0..9usize {
        let n = i32_cases[ci];
        let want_exc: i32 = if n <= 0 {
            0
        } else {
            let k = n as i128;
            ((k * (k - 1) / 2) as u64) as i32
        };
        let want_inc: i32 = if n <= 0 {
            0
        } else {
            let k = n as i128;
            ((k * (k + 1) / 2) as u64) as i32
        };
        assert_eq(rr_tri_i32_exc(n), want_exc);
        assert_eq(rr_tri_i32_inc(n), want_inc);
    }

    // Unsigned u32 exclusive and inclusive including u32::MAX.
    let u32_cases: [u32; 7] = [0, 1, 2, 10, 65535, 65536, u32::MAX];
    for ci in 0..7usize {
        let n = u32_cases[ci];
        let k = n as u128;
        let want_exc = if n == 0 {
            0u32
        } else {
            ((k * (k - 1) / 2) as u64) as u32
        };
        let want_inc = ((k * (k + 1) / 2) as u64) as u32;
        assert_eq(rr_tri_u32_exc(n), want_exc);
        assert_eq(rr_tri_u32_inc(n), want_inc);
        let want_i64 = if n == 0 {
            0i64
        } else {
            ((k * (k - 1) / 2) as u64) as i64
        };
        assert_eq(rr_tri_i64_small(n), want_i64);
    }

    // Bounded i64.
    assert_eq(rr_tri_i64_bounded(-5), 0i64);
    assert_eq(rr_tri_i64_bounded(0), 0i64);
    assert_eq(rr_tri_i64_bounded(1), 0i64);
    assert_eq(rr_tri_i64_bounded(10), 45i64);
    assert_eq(rr_tri_i64_bounded(1000000), 499999500000i64);
    assert_eq(rr_tri_i64_bounded(1000001), 0i64);

    // Unbounded i64 with n > 2^32 MUST preserve full 128-bit intermediate precision.
    let big: i64 = 5000000000i64;
    let big_u = big as u64;
    let big_want = ((big_u as u128 * (big_u - 1) >> 1) as u64) as i64;
    assert_eq(rr_tri_i64_unbounded(big), big_want);
    assert_eq(rr_tri_i64_unbounded(i64::MIN), 0i64);
}

// --- Loop-carried decrementing upper bound `nums[j] = key` ---

@noinline
const fn rr_ins_sort_fixed(nums: &mut [i32; 6]) {
    for i in 1..6usize {
        let key = nums[i];
        let mut j = i;
        while j > 0 && nums[j - 1] > key {
            nums[j] = nums[j - 1];
            j -= 1;
        }
        nums[j] = key;
    }
}

@noinline
const fn rr_ins_sort_i32_idx(nums: &mut [i32; 6]) {
    for i in 1..6i32 {
        let key = nums[i as usize];
        let mut j = i;
        while j > 0 && nums[(j - 1) as usize] > key {
            nums[j as usize] = nums[(j - 1) as usize];
            j -= 1;
        }
        nums[j as usize] = key;
    }
}

@noinline
const fn rr_ins_sort_slice(nums: []mut i32) {
    let n = nums.len();
    for i in 1..n {
        let key = nums[i];
        let mut j = i;
        while j > 0 && nums[j - 1] > key {
            nums[j] = nums[j - 1];
            j -= 1;
        }
        nums[j] = key;
    }
}

@test
fn insertion_sort_decrementing_phi_bounds() {
    let mut a: [i32; 6] = [5, 2, 9, 1, 5, 6];
    rr_ins_sort_fixed(&mut a);
    assert_eq(a[0], 1);
    assert_eq(a[1], 2);
    assert_eq(a[2], 5);
    assert_eq(a[3], 5);
    assert_eq(a[4], 6);
    assert_eq(a[5], 9);

    let mut b: [i32; 6] = [i32::MAX, 0, i32::MIN, -1, 1, -1];
    rr_ins_sort_i32_idx(&mut b);
    assert_eq(b[0], i32::MIN);
    assert_eq(b[1], -1);
    assert_eq(b[2], -1);
    assert_eq(b[3], 0);
    assert_eq(b[4], 1);
    assert_eq(b[5], i32::MAX);

    let mut empty: [i32; 0] = [];
    rr_ins_sort_slice(empty[0..0]);
    let mut one: [i32; 1] = [7];
    rr_ins_sort_slice(one[0..1]);
    assert_eq(one[0], 7);
    let mut rev: [i32; 5] = [5, 4, 3, 2, 1];
    rr_ins_sort_slice(rev[0..5]);
    for i in 0..5usize {
        assert_eq(rev[i], i as i32 + 1);
    }
}

// --- Constant SSO String folding across read-only calls vs Heap Strings ---

@noinline
const fn rr_read_str(s: str) usize {
    let mut acc: usize = s.len();
    for i in 0..s.len() {
        acc += s.byte_at(i) as usize;
    }
    return acc;
}

@noinline
fn rr_sso_from_read() usize {
    let s = String::from("hello world");
    return rr_read_str(&s);
}

@noinline
fn rr_sso_builder_read() usize {
    let mut s = String::new();
    s.push_str("hello ");
    s.push_str("world");
    return rr_read_str(&s);
}

@noinline
fn rr_heap_str_read(dyn_in: str) usize {
    let mut s = String::from("012345678901234567890123456789");
    s.push_str(dyn_in);
    return rr_read_str(&s);
}

@test
fn sso_and_heap_string_semantics() {
    let want_hw = rr_read_str("hello world");
    assert_eq(rr_sso_from_read(), want_hw);
    assert_eq(rr_sso_builder_read(), want_hw);
    let want_heap = rr_read_str("012345678901234567890123456789!");
    assert_eq(rr_heap_str_read("!"), want_heap);
}

// --- Optimized LIR (`inspect --opt-lir -O3`) + `-O3` execution checks for all 9 items ---

const INSPECT_ALL_SRC: str = M"(import std::map as map;
import std::string as string;

@noinline
pub fn rr_grid_sum(grid: []u64, rows: usize, cols: usize) u64 {
    if rows * cols > grid.len() {
        return 0;
    }
    let mut sum: u64 = 0;
    for r in 0..rows {
        for c in 0..cols {
            sum += grid[r * cols + c];
        }
    }
    return sum;
}

@noinline
pub fn rr_rev_in_place(s: []mut u64) {
    let n = s.len();
    for i in 0..(n / 2) {
        let tmp = s[i];
        s[i] = s[n - 1 - i];
        s[n - 1 - i] = tmp;
    }
}

@noinline
pub fn rr_pair_sum(s: []u64) u64 {
    let mut sum: u64 = 0;
    for i in 0..(s.len() / 2) {
        sum += s[2 * i] + s[2 * i + 1];
    }
    return sum;
}

@noinline
pub fn rr_triple_sum(s: []u64) u64 {
    let mut sum: u64 = 0;
    for i in 0..(s.len() / 3) {
        sum += s[3 * i] + s[3 * i + 1] + s[3 * i + 2];
    }
    return sum;
}

@noinline
pub fn rr_vec_push(n: usize) Vector<u64> {
    let mut v = Vector::<u64>::with_capacity(n);
    for i in 0..n {
        v.push(i as u64);
    }
    return v;
}

@noinline
pub fn rr_vec_push_sum(n: usize) u64 {
    let mut v = Vector::<u64>::with_capacity(n);
    for i in 0..n {
        v.push(i as u64);
    }
    let mut sum: u64 = 0;
    for i in 0..v.len() {
        sum += v[i];
    }
    return sum;
}

@noinline
pub fn rr_hash_bytes(s: []u8) u64 {
    let mut h = map::DefaultHasher::new();
    h.write(s);
    return h.finish();
}

@noinline
pub fn rr_map_get(m: &map::Map<str, i64>, k: str) i64 {
    return switch m.get(&k) {
        Some(v) => *v,
        None => 0,
    };
}

@noinline
pub fn rr_digit_val(c: u8) u8 {
    if c >= 48u8 && c <= 57u8 {
        return c - 48u8;
    }
    return 0u8;
}

@noinline
pub fn rr_tri_i32_inc(n: i32) i32 {
    let mut sum: i32 = 0;
    for i in 1..=n {
        sum = sum.wrapping_add(i);
    }
    return sum;
}

@noinline
pub fn rr_tri_i64_small(n: u32) i64 {
    let mut sum: i64 = 0;
    for i in 0..(n as u64) {
        sum = sum.wrapping_add(i as i64);
    }
    return sum;
}

@noinline
pub fn rr_tri_i64_bounded(n: i64) i64 {
    if n < 0 || n > 1000000 {
        return 0;
    }
    let mut sum: i64 = 0;
    for i in 0..n {
        sum = sum.wrapping_add(i);
    }
    return sum;
}

@noinline
pub fn rr_tri_i64_unbounded(n: i64) i64 {
    let mut sum: i64 = 0;
    for i in 0..n {
        sum = sum.wrapping_add(i);
    }
    return sum;
}

@noinline
pub fn rr_ins_sort_fixed(nums: &mut [i32; 6]) {
    for i in 1..6usize {
        let key = nums[i];
        let mut j = i;
        while j > 0 && nums[j - 1] > key {
            nums[j] = nums[j - 1];
            j -= 1;
        }
        nums[j] = key;
    }
}

@noinline
pub fn rr_ins_sort_i32_idx(nums: &mut [i32; 6]) {
    for i in 1..6i32 {
        let key = nums[i as usize];
        let mut j = i;
        while j > 0 && nums[(j - 1) as usize] > key {
            nums[j as usize] = nums[(j - 1) as usize];
            j -= 1;
        }
        nums[j as usize] = key;
    }
}

@noinline
pub fn rr_ins_sort_slice(nums: []mut i32) {
    let n = nums.len();
    for i in 1..n {
        let key = nums[i];
        let mut j = i;
        while j > 0 && nums[j - 1] > key {
            nums[j] = nums[j - 1];
            j -= 1;
        }
        nums[j] = key;
    }
}

@noinline
pub fn rr_sso_from_write() {
    let s = String::from("hello world");
    println("{}", s.as_str());
}

@noinline
pub fn rr_sso_builder_write() {
    let mut s = String::new();
    s.push_str("hello ");
    s.push_str("world");
    println("{}", s.as_str());
}

@noinline
pub fn rr_sso_push_byte_write() {
    let mut s = String::new();
    s.push_byte(97u8);
    s.push_byte(98u8);
    println("{}", s.as_str());
}

@noinline
fn rr_use_str(s: str) usize {
    return s.len();
}

@noinline
pub fn rr_sso_from_read() usize {
    let s = String::from("hello world");
    return rr_use_str(s.as_str());
}

@noinline
pub fn rr_dyn_heap_write(extra: str) {
    let mut s = String::from("012345678901234567890123456789");
    s.push_str(extra);
    string::sugar_write_out_ln(s.as_ptr(), s.len());
}

pub fn main() i32 {
    let mut g: [u64; 12] = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12];
    let mut acc = rr_grid_sum(g[0..12], 3, 4);
    rr_rev_in_place(g[0..12]);
    acc += rr_pair_sum(g[0..12]) + rr_triple_sum(g[0..12]);
    let v = rr_vec_push(8);
    acc += v.len() as u64 + rr_vec_push_sum(8);
    let mut m = map::Map::<str, i64>::new();
    m.insert("abc", 7);
    let hb: [u8; 3] = [97u8, 98u8, 99u8];
    acc += rr_hash_bytes(hb[0..3]) & 1u64;
    acc += rr_map_get(&m, "abc") as u64;
    acc += rr_digit_val(53u8) as u64;
    acc += rr_tri_i32_inc(10) as u64 + rr_tri_i64_small(10) as u64;
    acc += rr_tri_i64_bounded(10) as u64 + rr_tri_i64_unbounded(10) as u64;
    let mut a: [i32; 6] = [6, 5, 4, 3, 2, 1];
    rr_ins_sort_fixed(&mut a);
    rr_ins_sort_i32_idx(&mut a);
    rr_ins_sort_slice(a[0..6]);
    rr_sso_from_write();
    rr_sso_builder_write();
    rr_sso_push_byte_write();
    acc += rr_sso_from_read() as u64;
    rr_dyn_heap_write("!");
    if acc > 0 {
        return 0;
    }
    return 1;
}
)";

fn lir_fn_body<'a>(text: str<'a>, name: str) str<'a> {
    let mut pat = String::from("fn @");
    pat.push_str(name);
    pat.push_byte(10u8);
    let start = text.find(&pat);
    assert(start >= 0, "expected function in inspect --opt-lir output");
    let rest = text.slice(start as usize, text.len());
    let next = rest.slice(pat.len(), rest.len()).find("\nfn @");
    if next >= 0 {
        return rest.slice(0, pat.len() + next as usize);
    }
    let data_pos = rest.slice(pat.len(), rest.len()).find("\ndata @");
    if data_pos >= 0 {
        return rest.slice(0, pat.len() + data_pos as usize);
    }
    return rest;
}

fn count_substr(hay: str, needle: str) usize {
    let mut n: usize = 0;
    let mut off: usize = 0;
    while off + needle.len() <= hay.len() {
        let p = hay.slice(off, hay.len()).find(needle);
        if p < 0 {
            break;
        }
        n += 1;
        off += p as usize + needle.len();
    }
    return n;
}

@test
fn opt_lir_regressions() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("main.spc", INSPECT_ALL_SRC);
    let r = cli::superc_in(p.dir(), "inspect --opt-lir -O3 main.spc");
    assert(r.ok(), "inspect --opt-lir -O3 succeeded");
    let txt = r.text();

    // Only the pre-loop `rows * cols` mulo.u survives; zero bounds panics.
    let grid_ir = lir_fn_body(txt, "rr_grid_sum");
    assert_eq(count_substr(grid_ir, "mulo.u"), 1usize);
    assert(!grid_ir.contains("index out of bounds"), "grid_sum has no bounds-check panic");

    // Mirrored reverse-index has zero panics anywhere.
    let rev_ir = lir_fn_body(txt, "rr_rev_in_place");
    assert(!rev_ir.contains("panic "), "has no panic in rr_rev_in_place");

    // Scaled affine pair and triple indices have zero bounds checks or index mulo.u.
    let pair_ir = lir_fn_body(txt, "rr_pair_sum");
    let triple_ir = lir_fn_body(txt, "rr_triple_sum");
    assert(!pair_ir.contains("index out of bounds"), "pair_sum has no bounds check");
    assert(!pair_ir.contains("mulo.u"), "pair_sum has no mulo.u");
    assert(!triple_ir.contains("index out of bounds"), "triple_sum has no bounds check");
    assert(!triple_ir.contains("mulo.u"), "triple_sum has no mulo.u");

    // Vector::with_capacity(n) push loop eliminates grow_for and stack slot s0.
    let push_ir = lir_fn_body(txt, "rr_vec_push");
    let push_sum_ir = lir_fn_body(txt, "rr_vec_push_sum");
    assert(!push_ir.contains("grow_for"), "vec_push eliminates grow_for");
    assert(!push_ir.contains("slot s0"), "vec_push promotes slot s0");
    assert(!push_sum_ir.contains("grow_for"), "vec_push_sum eliminates grow_for");
    assert(!push_sum_ir.contains("slot s0"), "vec_push_sum promotes slot s0");

    // DefaultHasher::write / Map::get < 8B tail has zero panics.
    let hash_ir = lir_fn_body(txt, "rr_hash_bytes");
    let map_ir = lir_fn_body(txt, "rr_map_get");
    assert(!hash_ir.contains("panic "), "hash_bytes has no panics");
    assert(!map_ir.contains("panic "), "map_get has no panics");

    // Range-check combining eliminates subo.u and panic.
    let digit_ir = lir_fn_body(txt, "rr_digit_val");
    assert(!digit_ir.contains("subo.u"), "digit_val has no subo.u");
    assert(!digit_ir.contains("panic "), "digit_val has no panic");

    // i32/u32/bounded-i64 binomial sums use 64-bit mul+shr (no mulhu/i128); unbounded i64 keeps mulhu.
    let tri_i32_ir = lir_fn_body(txt, "rr_tri_i32_inc");
    let tri_small_ir = lir_fn_body(txt, "rr_tri_i64_small");
    let tri_bounded_ir = lir_fn_body(txt, "rr_tri_i64_bounded");
    let tri_unbounded_ir = lir_fn_body(txt, "rr_tri_i64_unbounded");
    assert(!tri_i32_ir.contains("mulhu") && !tri_i32_ir.contains("i128"), "i32_inc uses 64-bit mul+shr");
    assert(!tri_small_ir.contains("mulhu") && !tri_small_ir.contains("i128"), "i64_small uses 64-bit mul+shr");
    assert(!tri_bounded_ir.contains("mulhu") && !tri_bounded_ir.contains("i128"), "i64_bounded uses 64-bit mul+shr");
    assert(tri_unbounded_ir.contains("mulhu"), "unbounded i64 preserves 128-bit precision");

    // Loop-carried decrementing upper bound in insertion sort eliminates all panics.
    let sort_fixed_ir = lir_fn_body(txt, "rr_ins_sort_fixed");
    let sort_i32_ir = lir_fn_body(txt, "rr_ins_sort_i32_idx");
    let sort_slice_ir = lir_fn_body(txt, "rr_ins_sort_slice");
    assert(!sort_fixed_ir.contains("panic "), "ins_sort_fixed has no panic");
    assert(!sort_i32_ir.contains("panic "), "ins_sort_i32_idx has no panic");
    assert(!sort_slice_ir.contains("panic "), "ins_sort_slice has no panic");

    // Constant SSO String tag/free folds across read-only calls; dynamic heap String keeps free.
    let sso_from_ir = lir_fn_body(txt, "rr_sso_from_write");
    let sso_builder_ir = lir_fn_body(txt, "rr_sso_builder_write");
    let sso_push_ir = lir_fn_body(txt, "rr_sso_push_byte_write");
    let sso_read_ir = lir_fn_body(txt, "rr_sso_from_read");
    let heap_write_ir = lir_fn_body(txt, "rr_dyn_heap_write");
    assert(
        !sso_from_ir.contains("sc_lk_free_sized") && !sso_from_ir.contains("load.i8"),
        "sso_from_write folds tag/free",
    );
    assert(
        !sso_builder_ir.contains("sc_lk_free_sized") && !sso_builder_ir.contains("String__push"),
        "sso_builder_write folds builder",
    );
    assert(
        !sso_push_ir.contains("sc_lk_free_sized") && !sso_push_ir.contains("load.i8"),
        "sso_push_byte_write folds tag/free",
    );
    assert(
        !sso_read_ir.contains("sc_lk_free_sized") && !sso_read_ir.contains("load.i8"),
        "sso_from_read folds across read-only call",
    );
    assert(
        heap_write_ir.contains("sc_lk_free_sized") || heap_write_ir.contains("free_large"),
        "dynamic heap String preserves heap free",
    );
}
