# 7.4 Custom Allocators

In many languages, switching a container from the global heap to a scratch arena feels like trying to replace a car's transmission while merging onto the highway. In Super-C, **every owning container is parameterized over its allocator**, defaulting cleanly to `Global` so you never see it until you actually want a different one.

- `Vector<T>` is shorthand for `Vector<T, Global>`.
- `String` is shorthand for `String<Global>`.
- `Map<K, V>` is shorthand for `Map<K, V, Global, DefaultHash>`.

When performance or determinism demands an arena, a fixed-block pool, a task-local bump stack, or a strict "no heap allocations allowed here" guard, you swap the allocator parameter without rewriting your algorithm.

## Built-In Allocators (`std::alloc`)

| Allocator | Behavior | Best for |
|---|---|---|
| `Global` *(default)* | Fast thread-caching global heap allocator | General-purpose allocations |
| `alloc::Stack` | Zero-sized task-local LIFO bump allocator (not `Send`/`Sync`) | Temporary scratch buffers inside one task |
| `alloc::Arena` | Owning bump-pointer arena; frees everything in O(1) on drop | Compilers, parsers, per-request / per-frame memory |
| `alloc::Pool` | Fixed-size slab pool | High-churn uniform-sized nodes |
| `alloc::NoAlloc` | Panics if anything tries to allocate | Hard real-time / zero-alloc verification |

## Scratch Buffers on `alloc::Stack`

`alloc::Stack` is a zero-sized type (like `Global`), so `Vector::<i32, alloc::Stack>::new()` needs no extra handle parameter and burns zero global-heap overhead:

```superc
import std::alloc as alloc;

pub fn main() i32 {
    let mut scratch = Vector::<i64, alloc::Stack>::new();
    for i in 1..=10 {
        scratch.push(i * i);
    }
    println("Stack-allocated vector len={}, last={}", scratch.len(), scratch[9]);
    return 0;
}
```

## O(1) Bulk Teardown with `alloc::Arena`

When a parser or frame handler allocates hundreds of temporary buffers that all die together at the end of the phase, an `Arena` gives every container a tiny `Copy` handle (`arena.allocator()`) and reclaims all memory in one swoop when the `Arena` leaves scope:

```superc
import std::alloc::arena;

pub fn main() i32 {
    let a = arena::Arena::<Global>::new();

    let mut nums = Vector::<u64, arena::ArenaAlloc<Global>>::new_in(a.allocator());
    for i in 0u64..100 {
        nums.push(i * 3);
    }
    println("Arena vector len={}, nums[50]={}", nums.len(), nums[50]);
    return 0;
}
```

## Why Custom Allocators Are Also Sound

Remember Chapter 5's borrow rules? An `ArenaAlloc` handle borrows from its `Arena`, and `Allocator::alloc`/`dealloc` carry compile-time heap-ownership specs (`owns(ptr, size, align)`) that we will explore in Chapter 11. Even better: `Global::trim()` lets long-running services hand idle memory slabs back to the operating system explicitly.

## Summary

- Every standard container defaults to `Global` and accepts any `Allocator` type parameter (`Vector<T, A>`, `String<A>`, `Map<K, V, A>`).
- Use `alloc::Stack` for zero-handle task-local scratch memory and `alloc::Arena` for phase-scoped bulk teardown.
- Use `alloc::NoAlloc` when you want a loud panic if a supposed zero-allocation hot path ever sneaks in a heap call.
