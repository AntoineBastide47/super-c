# 5.3 Slices, Views, and Aliasing Rules

Slices (`[]T`, `[]mut T`) and string views (`str`) are borrows too; they just happen to carry a length along for the ride. Everything you just learned about `&T` and `&mut T` applies to views with equal rigor.

## Views Keep Their Owner Borrowed

Take a `str` slice out of a `String`, or a `[]i32` view out of a `Vector<i32>`, and the compiler remembers which container backs that view:

```superc
pub fn main() i32 {
    let mut v = Vector::<i32>::new();
    v.push(10);
    v.push(20);
    v.push(30);

    let first_two = v.as_slice()[0..2];
    println("first_two = [{}, {}]", first_two[0], first_two[1]);
    // `first_two` is no longer used, so mutating `v` is now safe!

    v.push(40);
    println("v.len() = {}", v.len());
    return 0;
}
```

Try pushing to `v` *while* `first_two` is still live, and the borrow checker blocks the classic C++ iterator-invalidation bug before it ever reaches a CPU:

```superc,compile_fail
pub fn main() i32 {
    let mut v = Vector::<i32>::new();
    v.push(10);
    v.push(20);
    let view = v.as_slice();
    v.push(30); // might reallocate `v` and dangle `view`!
    println("{}", view[0]);
    return 0;
}
```

## Mutable Views (`[]mut T`) Are Exclusive

Just like `&mut T`, a `[]mut T` view is exclusive (not `Copy`):

- Assigning `let b = a;` **moves** the mutable view.
- Passing `a` to a function **reborrows** it for the duration of the call.
- Passing the same mutable view twice to one call (`f(s, s)`) is rejected because two mutable views to overlapping elements would violate exclusivity.

Need to mutate the left and right halves of one slice simultaneously? Split it into two disjoint mutable sub-slices with `split_at_mut`:

```superc
fn fill_slice(dst: []mut i32, val: i32) {
    for i in 0..dst.len() {
        dst[i] = val;
    }
}

pub fn main() i32 {
    let mut buf = [0i32; 6];
    let (left, right) = buf[0..6].split_at_mut(3);
    fill_slice(left, 1);
    fill_slice(right, 9);

    println("[{}, {}, {}, {}, {}, {}]", buf[0], buf[1], buf[2], buf[3], buf[4], buf[5]);
    return 0;
}
```

## Why Aliasing Rules Make Your Code Faster

Because Super-C statically guarantees that `[]mut T` never overlaps another live slice, the optimizer doesn't have to emit timid runtime overlap checks or re-load values from memory on every iteration of a loop. Safety and speed are pulling in the exact same direction.

## Summary

- `str`, `[]T`, and `[]mut T` obey the exact same borrow rules as `&T` and `&mut T`.
- A view borrows its backing `String` or `Vector`, preventing reallocation while the view is live.
- Use `split_at_mut` to carve one `[]mut T` into disjoint mutable halves safely.
