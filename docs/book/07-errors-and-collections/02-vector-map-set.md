# 7.2 Vector<T>, Map<K, V>, and Set<T>

Every language's standard library lives or dies by its everyday containers. Super-C puts the big three right in the prelude (`Vector<T>`, `Map<K, V>`, and `Set<T>`) and backs them up in `std::collections` with `Deque`, `RingBuffer`, `BinaryHeap`, `BTreeMap`, `BTreeSet`, `SmallMap`, `BitSet`, `Hive`, and columnar `SoA`/`AoSoA`.

## `Vector<T>`: Your Default Growable List

```superc
pub fn main() i32 {
    let mut nums = Vector::<i32>::with_capacity(8);
    for i in 1..=5 {
        nums.push(i * 10);
    }
    let last = nums.pop().unwrap();
    nums.insert(0, 5);
    nums.sort();

    println("len={} first={} popped={}", nums.len(), nums[0], last);
    return 0;
}
```

**Pro tip:** If you know roughly how many elements you are about to push, call `Vector::with_capacity(n)` once. Fewer reallocations mean faster code, and `super-c hotspot` will even nudge you if you forget inside a hot loop!

For tiny fixed-capacity buffers that should never touch the heap at all, use the prelude's `StaticVector<T, const N: usize>`:

```superc
pub fn main() i32 {
    let mut small = StaticVector::<i32, 4>::new();
    small.push(10);
    small.push(20);
    println("inline stack vector len={}, small[1]={}", small.len(), small[1]);
    return 0;
}
```

## `Map<K, V>` and `Set<T>`

`Map<K, V>` is an open-addressed hash table with deterministic default hashing (`DefaultHash`), plus `std::hash::keyed::KeyedHash` (SipHash-1-3) when your keys come from untrusted network input.

Even better: `Map<String, V>` supports **zero-allocation heterogeneous lookup** via `get_by("literal")` and `contains_key_by("literal")`, so you never have to allocate a temporary `String` just to ask *"is this key in the map?"*

```superc
pub fn main() i32 {
    let mut scores = Map::<String, i32>::new();
    scores.insert(String::from_str("alice"), 95);
    scores.insert(String::from_str("bob"), 82);

    // Zero-allocation lookup using a `str` view!
    if let Some(s) = scores.get_by::<str>(&"alice") {
        println("alice's score = {}", *s);
    }

    // Mutate or insert via `.entry(...)`
    *scores.entry(String::from_str("bob")).or_insert(0) += 10;
    println("bob's updated score = {}", *scores.get_by::<str>(&"bob").unwrap());

    let mut seen = Set::<i32>::new();
    seen.insert(3);
    seen.insert(7);
    seen.insert(3);
    println("unique items in set = {}", seen.len());
    return 0;
}
```

## Columnar Storage (`SoA`) and Tiled Storage (`AoSoA`)

In a regular `Vector<Particle>` (Array-of-Structures, or AoS), every `Particle` sits side by side in memory: `[x, y, vx, vy, id, x, y, vx, vy, id, ...]`. When a hot loop only updates positions from velocities, the CPU drags `id` and every other untouched field into cache lines for nothing, and auto-vectorization has to shuffle fields in and out of SIMD registers.

`std::collections::soa` solves this with two reflection-backed containers that have first-class compiler support:

- **`SoA<T>` (Structure-of-Arrays):** stores every field of `T` in its own 64-byte-aligned contiguous column inside a single heap slab (`[x0, x1, ...], [y0, y1, ...], [vx0, vx1, ...]`). For fixed-size stack storage, use `SoAArray<T, const N: usize>`.
- **`AoSoA<T, const W: usize = 8>` (Array-of-Structures-of-Arrays):** groups elements into 64-byte-aligned tiles of `W` lanes (`AoSoATile<T, W>`, where each field is `[FieldType; W]`). When a loop touches several fields of the same element across millions of items, tiling keeps all fields of `W` elements close in L1 cache while staying directly SIMD-friendly (`W = 4`, `8`, or `16`).

### Working with `SoA<T>`

On a `SoA<T>`, field access projects an entire contiguous column slice (`particles.x` is `[]f32` or `[]mut f32`), disjoint columns can be borrowed at the same time (`&mut particles.x` alongside `&particles.vx`), `particles[i].x` reads or writes a single element's field, `particles[lo..hi]` creates a `SoASlice`, and `for p in &mut particles` loops across columns with zero gather overhead:

```superc
import std::collections::soa as *;

@derive(Copy, Clone)
struct Particle {
    pub x: f32,
    pub y: f32,
    pub vx: f32,
    pub vy: f32,
}

const fn step_axis(pos: SliceMut<f32>, vel: Slice<f32>, dt: f32) {
    for i in 0usize..pos.len() {
        pos[i] += vel[i] * dt;
    }
}

pub fn main() i32 {
    let mut particles = SoA::<Particle>::with_capacity(4);
    for i in 0usize..4usize {
        particles.push(
            Particle {
                x: i as f32,
                y: 0.0,
                vx: 2.0,
                vy: -1.0,
            },
        );
    }

    // Disjoint column borrows: mutate `x` while reading `vx` as contiguous slices.
    step_axis(&mut particles.x, &particles.vx, 0.5);

    // First-class element loop updates fields directly across columns.
    for p in &mut particles {
        p.y += p.vy * 0.5;
    }

    println("p[3] = ({:.1}, {:.1})", particles[3].x, particles[3].y);
    return 0;
}
```

### Working with `AoSoA<T, W>`

`AoSoA<T, W>` packs `W` elements per tile (handling partial tail tiles automatically in `for p in &mut a`, `swap_remove`, and `Free`, even for owning fields like `String`). You can loop over elements normally or inspect `.full_tiles()` and `.tile(t)` when writing explicit SIMD tile kernels:

```superc
import std::collections::soa as *;

@derive(Copy, Clone)
struct Particle {
    pub x: f32,
    pub y: f32,
    pub vx: f32,
    pub vy: f32,
}

pub fn main() i32 {
    // 4 lanes per tile: 6 elements = 1 full tile (4 lanes) + 1 partial tail tile (2 lanes).
    let mut particles = AoSoA::<Particle, 4>::new();
    for i in 0usize..6usize {
        particles.push(
            Particle {
                x: i as f32,
                y: 1.0,
                vx: 10.0,
                vy: 2.0,
            },
        );
    }

    for p in &mut particles {
        p.x += p.vx;
        p.y += p.vy;
    }

    let first_tile = particles.tile(0);
    println(
        "len={} tiles={} full={} tile0.x[0]={:.1} last=({:.1}, {:.1})",
        particles.len(),
        particles.tile_count(),
        particles.full_tiles().len(),
        first_tile.x[0],
        particles[5].x,
        particles[5].y,
    );
    return 0;
}
```

## Summary

- Use `Vector<T>` (with `with_capacity` when size is known) or stack-only `StaticVector<T, N>` for lists.
- Use `Map<K, V>` and `Set<T>` with `.get_by("...")` for zero-allocation lookups and `.entry(...)` for in-place updates.
- Reach for `std::collections` (`Deque`, `BTreeMap`, `BinaryHeap`, `BitSet`, `SoA`, `AoSoA`) when you need specialized complexity or cache-friendly columnar/tiled memory layouts.
