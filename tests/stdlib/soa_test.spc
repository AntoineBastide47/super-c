// std::collections::soa: SoA<T, A>, SoASlice<'a, T>, SoASliceMut<'a, T>, SoAArray<T, N>,
// AoSoA<T, W, A>, and first-class syntax (`s.x`, `s[i].x`, `s[i]`, `s[i] = v`, `s[lo..hi]`,
// `for p in s`/`&s`/`&mut s`). Runs under `SC_LEAK_CHECK=fatal`.
import std::collections::soa as *;
import std::alloc;

@derive(Copy, Clone)
struct Vec2 {
    pub x: f32,
    pub y: f32,
}

@derive(Copy, Clone)
struct Particle {
    pub x: f32,
    pub y: f32,
    pub vx: f32,
    pub vy: f32,
    pub pos: Vec2,
    pub id: u32,
}

@derive(Clone)
struct Entity {
    pub id: u64,
    pub hp: f32,
    pub name: String,
}

@derive(Copy)
struct Empty {}

@derive(Copy)
struct WithZst {
    pub a: u32,
    pub z: Empty,
    pub b: f64,
}

@derive(Copy)
struct AllZst {
    pub z1: Empty,
    pub z2: Empty,
}

@derive(Copy)
struct Pair(f32, i32);

struct SoaCounts {
    pub allocs: usize,
    pub deallocs: usize,
    pub live_bytes: usize,
}

@derive(Copy)
struct SoaCounting {
    pub c: *mut SoaCounts,
}

extend SoaCounting as Allocator {
    spec fn owns(ptr: *mut void, size: usize, align: usize) bool {
        return Global::owns(ptr, size, align);
    }

    pub unsafe fn alloc(self: &mut SoaCounting, size: usize, align: usize) *mut void {
        unsafe (*self.c).allocs += 1;
        unsafe (*self.c).live_bytes += size;
        let mut g = Global {};
        return unsafe g.alloc(size, align);
    }

    pub unsafe fn realloc(self: &mut SoaCounting, ptr: *mut void, old_size: usize, new_size: usize, align: usize) *mut void {
        if ptr == null {
            unsafe (*self.c).allocs += 1;
        }
        unsafe (*self.c).live_bytes = (*self.c).live_bytes - old_size + new_size;
        let mut g = Global {};
        return unsafe g.realloc(ptr, old_size, new_size, align);
    }

    pub unsafe fn dealloc(self: &mut SoaCounting, ptr: *mut void, size: usize, align: usize) {
        unsafe (*self.c).deallocs += 1;
        unsafe (*self.c).live_bytes -= size;
        let mut g = Global {};
        unsafe g.dealloc(ptr, size, align);
    }
}

const fn integrate_disjoint(xs: SliceMut<f32>, vxs: Slice<f32>, dt: f32) {
    for i in 0usize..xs.len() {
        xs[i] += vxs[i] * dt;
    }
}

fn swap_soa_generic<T>(s: &mut SoA<T>, i: usize, j: usize) {
    s.swap(i, j);
}

const fn sum_slice_x(sl: SoASlice<Particle>) f32 {
    let mut acc: f32 = 0.0;
    for p in sl {
        acc += p.x;
    }
    return acc;
}

const fn scale_slice_mut_x(mut sl: SoASliceMut<Particle>, factor: f32) {
    for p in &mut sl {
        p.x *= factor;
    }
}

@test
fn soa_columns_indexing_ranges_and_loops() {
    let mut s = SoA::<Particle>::new();
    assert(s.is_empty(), "new SoA is empty");
    assert_eq(s.len(), 0usize);
    assert_eq(s.capacity(), 0usize);

    for i in 0usize..12usize {
        s.push(
            Particle {
                x: i as f32,
                y: (i * 2) as f32,
                vx: 1.5,
                vy: -0.5,
                pos: Vec2 { x: i as f32, y: (i + 1) as f32 },
                id: (100 + i) as u32,
            },
        );
    }
    assert_eq(s.len(), 12usize);
    assert(!s.is_empty(), "non-empty after push");
    assert(s.capacity() >= 12usize, "capacity grows");

    // 64-byte column alignment on non-empty SoA.
    let x_addr = s.x.as_ptr() as usize;
    let y_addr = s.y.as_ptr() as usize;
    let id_addr = s.id.as_ptr() as usize;
    assert_eq(x_addr & 63usize, 0usize);
    assert_eq(y_addr & 63usize, 0usize);
    assert_eq(id_addr & 63usize, 0usize);

    // Disjoint mutable + immutable column slice borrows.
    integrate_disjoint(&mut s.x, &s.vx, 2.0);
    assert_eq(s.x[0], 3.0);
    assert_eq(s.x[5], 8.0);

    // Column slice algorithms (`sort`).
    s.x[0] = 50.0;
    s.x[1] = -3.0;
    s.x.sort();
    assert_eq(s.x[0], -3.0);
    assert_eq(s.x[11], 50.0);

    // Element field read, write, compound assign, nested field, field address.
    s[3].x = 10.0;
    s[3].x += 5.0;
    s[3].pos.x = 77.0;
    let px: &f32 = &s[3].x;
    assert_eq(*px, 15.0);
    let py: &mut f32 = &mut s[3].y;
    *py = 42.0;
    assert_eq(s[3].y, 42.0);
    assert_eq(s[3].pos.x, 77.0);

    // Whole-element Copy gather and scatter + generic helper.
    let g3 = s[3];
    assert_eq(g3.x, 15.0);
    assert_eq(g3.y, 42.0);
    assert_eq(g3.pos.x, 77.0);
    s[4] = Particle { x: 99.0, y: 88.0, vx: 1.0, vy: 2.0, pos: Vec2 { x: 3.0, y: 4.0 }, id: 777 };
    assert_eq(s[4].id, 777u32);
    swap_soa_generic(&mut s, 3, 4);
    assert_eq(s[3].id, 777u32);
    assert_eq(s[4].x, 15.0);

    // Range slicing: `lo..hi`, `..hi`, `lo..`, `..`, chained `.x[k]` write, and helpers.
    let mid = s[2usize..6usize];
    assert_eq(mid.len(), 4usize);
    assert_eq(mid.x[1], s[3].x);
    assert_eq(mid[1].id, 777u32);
    let head = s[..3usize];
    assert_eq(head.len(), 3usize);
    let tail = s[8usize..];
    assert_eq(tail.len(), 4usize);
    let all = s.as_slice();
    assert_eq(all.len(), 12usize);
    assert(sum_slice_x(mid) > 0.0, "sum_slice_x");

    scale_slice_mut_x(s[2usize..5usize], 2.0);
    assert_eq(s[3].x, 198.0);
    s[0usize..4usize].x[3] = 555.0;
    assert_eq(s[3].x, 555.0);

    // `for p in &mut s`, `for p in &s`, `for p in s`, break/continue, whole-element gather/destructure.
    for p in &mut s {
        if p.id == 777u32 {
            continue;
        }
        p.vx += 1.0;
    }
    assert_eq(s[3].vx, 1.0);
    assert_eq(s[0].vx, 2.5);

    let mut visited: usize = 0;
    for p in &s {
        visited += 1;
        if p.id == 777u32 {
            break;
        }
    }
    assert_eq(visited, 4usize);

    let mut whole_id_sum: u32 = 0;
    for p in s {
        let copy_p = p;
        whole_id_sum += copy_p.id;
    }
    assert(whole_id_sum >= 777u32, "whole-element fallback loop");

    let mut destruct_sum: f32 = 0.0;
    for Particle { x, y, .. } in &s {
        destruct_sum += x + y;
    }
    assert(destruct_sum > 500.0, "destructuring pattern loop");

    // `pop`, `swap_remove`, `truncate`, `clear`, `clone`, `default`.
    let cloned = s.clone();
    assert_eq(cloned.len(), s.len());
    assert_eq(cloned[3].x, 555.0);

    let popped = s.pop();
    assert(popped.is_some(), "pop returns last");
    assert_eq(s.len(), 11usize);
    let sr = s.swap_remove(3);
    assert(sr.is_some() && sr.unwrap().id == 777u32, "swap_remove returns element 3");
    assert_eq(s.len(), 10usize);
    s.truncate(5);
    assert_eq(s.len(), 5usize);
    s.clear();
    assert_eq(s.len(), 0usize);
    assert(s.pop().is_none(), "pop empty is None");

    let def = SoA::<Particle>::default();
    assert(def.is_empty(), "default SoA is empty");
}

@test
fn soa_non_copy_free_and_drops() {
    let mut s = SoA::<Entity>::new();
    for i in 0usize..10usize {
        s.push(Entity { id: i as u64, hp: (i * 10) as f32, name: format("ent_{}", i) });
    }
    assert_eq(s.len(), 10usize);
    assert(s[4].name.as_str() == "ent_4", "initial string field");

    // Mutate string in place through `s[i].name` and `for e in &mut s`.
    s[4].name.push_str("_hit");
    assert(s[4].name.as_str() == "ent_4_hit", "in-place string mutation");

    for e in &mut s {
        e.hp += 5.0;
        e.name.push_str("!");
    }
    assert(s[4].name.as_str() == "ent_4_hit!", "loop in-place string mutation");
    assert_eq(s[4].hp, 45.0);

    // Deep clone of non-`Copy` `SoA<Entity>` with `String` fields (zero double-frees or leaks).
    let s_clone = s.clone();
    assert_eq(s_clone.len(), s.len());
    assert(s_clone[4].name.as_str() == "ent_4_hit!", "cloned String column matches");

    // Overwrite via `s[i] = val` (drops old `String` cleanly).
    s[2] = Entity { id: 999, hp: 1.0, name: String::from("replaced") };
    assert(s[2].name.as_str() == "replaced", "overwrite via s[i] = val");

    // `swap_remove`, `pop`, `truncate`, `clear`, and final drop — all verified by `SC_LEAK_CHECK=fatal`.
    let removed = s.swap_remove(2);
    assert(removed.is_some() && removed.unwrap().name.as_str() == "replaced", "swap_remove String");
    let popped = s.pop();
    assert(popped.is_some(), "pop String");
    s.truncate(3);
    assert_eq(s.len(), 3usize);
    assert(s[0].name.as_str() == "ent_0!", "kept element intact after truncate");
}

@test
fn soa_array_and_tuple_and_zst() {
    // Fixed-size stack `SoAArray<T, N>`.
    let p0 = Particle { x: 1.0, y: 2.0, vx: 3.0, vy: 4.0, pos: Vec2 { x: 0.0, y: 0.0 }, id: 0 };
    let mut arr = SoAArray::<Particle, 4>::from_array([p0, p0, p0, p0]);
    assert_eq(arr.len(), 4usize);
    for i in 0usize..4usize {
        arr[i] = Particle { x: (i + 1) as f32, y: 2.0, vx: 3.0, vy: 4.0, pos: Vec2 { x: 0.0, y: 0.0 }, id: i as u32 };
    }
    assert_eq(arr.x[2], 3.0);
    assert_eq(arr[3].id, 3u32);
    for p in &mut arr {
        p.x += p.vx;
    }
    assert_eq(arr[0].x, 4.0);
    assert_eq(arr[3].x, 7.0);
    let sl = arr.as_slice();
    assert_eq(sl.len(), 4usize);
    assert_eq(sl.x[3], 7.0);

    // Tuple struct `.0` / `.1` columns in both `SoA` and `AoSoA`.
    let mut tp = SoA::<Pair>::new();
    let mut atp = AoSoA::<Pair, 4>::new();
    for i in 0usize..6usize {
        tp.push(Pair(i as f32, (i * 10) as i32));
        atp.push(Pair(i as f32, (i * 10) as i32));
    }
    tp[2].1 += 5;
    atp[5].1 += 7;
    assert_eq(tp[2].1, 25);
    assert_eq(atp[5].1, 57);
    let mut tp_sum: i32 = 0;
    for p in &tp {
        tp_sum += p.1;
    }
    assert_eq(tp_sum, 155);

    // Struct with ZST field (ZST column takes 0 slab bytes).
    let mut wz = SoA::<WithZst>::new();
    let mut awz = AoSoA::<WithZst, 4>::new();
    for i in 0usize..9usize {
        wz.push(WithZst { a: i as u32, z: Empty {}, b: i as f64 * 0.5 });
        awz.push(WithZst { a: i as u32, z: Empty {}, b: i as f64 * 0.5 });
    }
    assert_eq(wz[7].a, 7u32);
    assert_eq(awz[7].b, 3.5);

    // All-ZST struct (zero heap allocation).
    let mut az = SoA::<AllZst>::new();
    let mut aaz = AoSoA::<AllZst, 8>::new();
    for _ in 0usize..20usize {
        az.push(AllZst { z1: Empty {}, z2: Empty {} });
        aaz.push(AllZst { z1: Empty {}, z2: Empty {} });
    }
    assert_eq(az.len(), 20usize);
    assert_eq(aaz.len(), 20usize);
    assert(az.pop().is_some(), "pop all-ZST SoA");
    assert(aaz.pop().is_some(), "pop all-ZST AoSoA");
}

@test
fn aosoa_full_tiles_tail_controls_and_non_copy() {
    // Default width `W = 8` with 2 full tiles + 3 tail lanes = 19 elements.
    let mut a = AoSoA::<Particle, 8>::new();
    assert(a.is_empty(), "new AoSoA is empty");
    for i in 0usize..19usize {
        a.push(Particle { x: i as f32, y: 1.0, vx: 2.0, vy: 3.0, pos: Vec2 { x: 0.0, y: 0.0 }, id: i as u32 });
    }
    assert_eq(a.len(), 19usize);
    assert_eq(a.full_tiles().len(), 2usize);
    assert_eq(a.tile_count(), 3usize);
    assert_eq((a.tile(0) as *const AoSoATile<Particle, 8>) as usize & 63usize, 0usize);

    // Direct tile indexing + loop over full tiles & tail tile.
    a[18].x += 100.0;
    assert_eq(a[18].x, 118.0);
    for p in &mut a {
        p.x += p.vx;
        p.y += p.vy;
    }
    assert_eq(a[0].x, 2.0);
    assert_eq(a[8].x, 10.0);
    assert_eq(a[18].x, 120.0);
    assert_eq(a[18].y, 4.0);

    // `continue` and `break` across tile boundaries (break in full tile must skip tail!).
    let mut seen: usize = 0;
    let mut sum_ids: u32 = 0;
    for p in &a {
        if p.id == 3u32 {
            continue;
        }
        if p.id == 10u32 {
            break;
        }
        seen += 1;
        sum_ids += p.id;
    }
    assert_eq(seen, 9usize);
    assert_eq(sum_ids, 42u32);

    // Labeled outer break from inside AoSoA loop.
    let mut outer_hits: usize = 0;
    'outer: for _ in 0usize..3usize {
        for p in &a {
            outer_hits += 1;
            if p.id == 5u32 {
                break 'outer;
            }
        }
    }
    assert_eq(outer_hits, 6usize);

    // Break inside the tail tile itself (`id == 17`).
    let mut tail_seen: usize = 0;
    for p in &a {
        tail_seen += 1;
        if p.id == 17u32 {
            break;
        }
    }
    assert_eq(tail_seen, 18usize);

    // Empty AoSoA loop runs 0 iterations.
    let empty_a = AoSoA::<Particle, 8>::new();
    let mut empty_iters: usize = 0;
    for _p in &empty_a {
        empty_iters += 1;
    }
    assert_eq(empty_iters, 0usize);

    // Custom width `W = 16`, `clone`, `swap`, `swap_remove`, `pop`, `truncate`.
    let mut a16 = AoSoA::<Particle, 16>::with_capacity(20);
    for i in 0usize..20usize {
        a16.push(Particle { x: i as f32, y: 0.0, vx: 1.0, vy: 1.0, pos: Vec2 { x: 0.0, y: 0.0 }, id: i as u32 });
    }
    let a16_copy = a16.clone();
    assert_eq(a16_copy.len(), 20usize);
    assert_eq(a16_copy[19].id, 19u32);
    a16.swap(1, 18);
    assert_eq(a16[1].id, 18u32);
    assert_eq(a16[18].id, 1u32);
    let sr = a16.swap_remove(1);
    assert_eq(sr.unwrap().id, 18u32);
    assert_eq(a16[1].id, 19u32);
    assert_eq(a16.len(), 19usize);

    // Non-`Copy` `AoSoA<Entity, 4>` with partial tail tile (7 elements = 1 full + 3 tail):
    // tests `push`, `for e in &mut ae`, `ae[i] = val` (drop old), `swap_remove`, `truncate`, and
    // safe partial-tail `Free::free` without dropping uninitialized lane 3!
    let mut ae = AoSoA::<Entity, 4>::new();
    for i in 0usize..7usize {
        ae.push(Entity { id: i as u64, hp: i as f32, name: format("ae_{}", i) });
    }
    for e in &mut ae {
        e.name.push_str("_ok");
    }
    assert(ae[5].name.as_str() == "ae_5_ok", "AoSoA tail string mutation");
    // Deep clone of non-`Copy` `AoSoA<Entity, 4>` with partial tail tile.
    let ae_clone = ae.clone();
    assert_eq(ae_clone.len(), ae.len());
    assert(ae_clone[5].name.as_str() == "ae_5_ok", "AoSoA cloned tail String matches");
    ae[5] = Entity { id: 500, hp: 99.0, name: String::from("new_5") };
    assert(ae[5].name.as_str() == "new_5", "AoSoA set drops old String");
    let ae_rm = ae.swap_remove(1);
    assert(ae_rm.is_some() && ae_rm.unwrap().name.as_str() == "ae_1_ok", "AoSoA swap_remove String");
    ae.truncate(5);
    assert_eq(ae.len(), 5usize);
}

@test
fn soa_and_aosoa_custom_allocators() {
    // Counting allocator verifies single-slab allocation and zero leaked bytes on drop.
    let mut c = SoaCounts { allocs: 0, deallocs: 0, live_bytes: 0 };
    {
        let mut s = SoA::<Particle, SoaCounting>::with_capacity_in(SoaCounting { c: &mut c }, 16);
        assert_eq(c.allocs, 1usize);
        for i in 0usize..16usize {
            s.push(Particle { x: i as f32, y: 0.0, vx: 1.0, vy: 1.0, pos: Vec2 { x: 0.0, y: 0.0 }, id: i as u32 });
        }
        // Still one single slab allocation (no growth needed).
        assert_eq(c.allocs, 1usize);
        assert_eq(s[15].id, 15u32);
    }
    assert_eq(c.deallocs, 1usize);
    assert_eq(c.live_bytes, 0usize);

    let mut c2 = SoaCounts { allocs: 0, deallocs: 0, live_bytes: 0 };
    {
        let mut a = AoSoA::<Particle, 8, SoaCounting>::with_capacity_in(SoaCounting { c: &mut c2 }, 16);
        assert_eq(c2.allocs, 1usize);
        for i in 0usize..16usize {
            a.push(Particle { x: i as f32, y: 0.0, vx: 1.0, vy: 1.0, pos: Vec2 { x: 0.0, y: 0.0 }, id: i as u32 });
        }
        assert_eq(c2.allocs, 1usize);
        assert_eq(a[15].id, 15u32);
    }
    assert_eq(c2.deallocs, 1usize);
    assert_eq(c2.live_bytes, 0usize);

    // Arena allocator works seamlessly for both `SoA` and `AoSoA`.
    let arena = alloc::Arena::<Global>::new();
    {
        let mut sa = SoA::<Particle, alloc::ArenaAlloc<Global>>::new_in(arena.allocator());
        let mut aa = AoSoA::<Particle, 8, alloc::ArenaAlloc<Global>>::new_in(arena.allocator());
        for i in 0usize..12usize {
            let p = Particle { x: i as f32, y: 1.0, vx: 2.0, vy: 3.0, pos: Vec2 { x: 0.0, y: 0.0 }, id: i as u32 };
            sa.push(p);
            aa.push(p);
        }
        assert_eq(sa[11].id, 11u32);
        assert_eq(aa[11].id, 11u32);
    }
}

@test(should_panic)
fn soa_oob_field_index_panics() {
    let mut s = SoA::<Particle>::new();
    s.push(Particle { x: 1.0, y: 2.0, vx: 0.0, vy: 0.0, pos: Vec2 { x: 0.0, y: 0.0 }, id: 1 });
    let _ = s[1].x;
}

@test(should_panic)
fn aosoa_oob_field_index_panics() {
    let mut a = AoSoA::<Particle, 8>::new();
    a.push(Particle { x: 1.0, y: 2.0, vx: 0.0, vy: 0.0, pos: Vec2 { x: 0.0, y: 0.0 }, id: 1 });
    let _ = a[1].x;
}

@test(should_panic)
fn soa_oob_range_inverted_panics() {
    let mut s = SoA::<Particle>::new();
    for i in 0usize..4usize {
        s.push(Particle { x: i as f32, y: 0.0, vx: 0.0, vy: 0.0, pos: Vec2 { x: 0.0, y: 0.0 }, id: i as u32 });
    }
    let _ = s[3usize..1usize];
}

@test(should_panic)
fn soa_oob_range_past_end_panics() {
    let mut s = SoA::<Particle>::new();
    for i in 0usize..4usize {
        s.push(Particle { x: i as f32, y: 0.0, vx: 0.0, vy: 0.0, pos: Vec2 { x: 0.0, y: 0.0 }, id: i as u32 });
    }
    let _ = s[0usize..5usize];
}
