# Proved Heap Ownership (owns and @counter)

Almost every memory-safe language has an awkward little secret tucked behind the curtain: *"Safe user code is checked by the borrow checker... and inside `Vector`, `Box`, `Arc`, and `Arena`, we just write `unsafe` and cross our fingers."*

Super-C refuses to cross its fingers. Even inside `unsafe` allocator and container code, **every single build proves that every heap block returned by an allocator is freed at most once, by a legitimate holder of that block**, with no double-frees, no use-after-frees, and no mismatched sizes or alignments.

## Linear Heap Blocks: `A::owns(ptr, size, align)`

In the `Allocator` interface (`std::alloc`), `A::owns(ptr, size, align)` is a linear spec predicate representing exclusive ownership of a live heap allocation:

- `alloc(size, align)` **ensures** `r != null` and `A::owns(r, size, align)`: it *gives* the caller a fresh block.
- `realloc(ptr, old_size, align, new_size)` **requires** `A::owns(ptr, old_size, align)` and **ensures** `A::owns(r, new_size, align)`: it *takes* the old block and *gives* the new one.
- `dealloc(ptr, size, align)` **requires** `A::owns(ptr, size, align)`: it *consumes* the block forever.

Because `owns` is **linear** (just like an owning value), the prover tracks who holds every block across branches, loops, struct fields, and calls:

```superc
struct OwnedInt
    invariant self.ptr != null && Global::owns(self.ptr, sizeof(i64), alignof(i64))
{
    ptr: *mut i64,
}

extend OwnedInt {
    pub fn new(v: i64) OwnedInt {
        let mut g = Global {};
        let p = (unsafe g.alloc(sizeof(i64), alignof(i64))) as *mut i64;
        unsafe { *p = v; }
        return OwnedInt { ptr: p };
    }

    pub fn get(self: &Self) i64 {
        return unsafe (*self.ptr);
    }
}

extend OwnedInt as Free {
    pub fn free(self: &mut Self) {
        if self.ptr != null {
            let mut g = Global {};
            unsafe g.dealloc(self.ptr as *mut u8, sizeof(i64), alignof(i64));
            self.ptr = null;
        }
    }
}

pub fn main() i32 {
    let b = OwnedInt::new(42);
    println("OwnedInt holds {}", b.get());
    assert_eq(b.get(), 42);
    return 0;
}
```

Look closely at `OwnedInt::free`:

- Try deleting `self.ptr = null;` or calling `Global::dealloc` twice, and the prover **rejects your code at compile time**, because the first `dealloc` consumed `Global::owns(self.ptr, sizeof(i64), alignof(i64))`!
- Try passing the wrong size (say `sizeof(i32)` instead of `sizeof(i64)`), and the prover rejects that too!

## Memory Invariants & Reading Through Owned Pointers

An invariant isn't restricted to checking `ptr != null`; it can even state invariants about the **data stored inside** a block it owns (for example, linked-list nodes where `self.next == null || Global::owns(self.next, sizeof(Node), alignof(Node))`).

When a function writes through a raw pointer to an invariant-bearing struct, the prover *opens* the struct, tracks the blocks you move out of its fields, and requires you to re-establish the struct's invariant before returning, calling another function, or looping.

## Proved Reference Counting (`@counter` and `rc_share`)

What about shared ownership like `Arc<T>` or `Rc<T>`, where *many* handles point to the same heap block and only the **last** handle frees it?

Super-C models reference counts mathematically using **`@counter("guard")`** and **`rc_share(ptr, k, n)`**:

```superc,ignore
struct ArcInner<T> {
    @counter("arc_value_guard")
    pub strong: usize,
    @counter("arc_block_guard")
    @counter_lock
    pub weak: usize,
    pub value: T,
}

// Each live strong handle holds 1 unit of counter 0; when strong drops 1 -> 0,
// the dropper receives `arc_value_guard` (the weak unit guarding the allocation).
spec fn arc_value_guard<T>(p: *mut ArcInner<T>) bool {
    return rc_share(p, 1, 1);
}

// When weak drops 1 -> 0, the dropper receives `arc_block_guard` (the heap block!).
spec fn arc_block_guard<T>(p: *mut ArcInner<T>) bool {
    return Global::owns(p, sizeof(ArcInner<T>), alignof(ArcInner<T>));
}
```

The prover literally tracks the atomic `add` (cloning a handle creates 1 unit) and atomic `sub` (dropping a handle consumes 1 unit, and ONLY on the `old_count == 1` branch does the body gain ownership of the guard and become allowed to call `dealloc`!).

If someone accidentally wrote `if old_count == 2 { dealloc(p); }` in `Arc`'s destructor, the compiler would refuse to build `std` itself.

## Handoffs Across Threads (`pre_of`)

When spawning a thread or coroutine that receives a raw heap record (`fn spawn(entry: fn(*mut void), arg: *mut void)`), `requires pre_of(entry, arg)` lets the caller prove `entry`'s preconditions (including any `owns` or `rc_share` blocks!) at the moment of handoff, transferring ownership cleanly into the spawned worker.

## Summary

- `A::owns(ptr, size, align)` proves single-owner heap safety even inside `unsafe` container and allocator code.
- `@counter("guard")` + `rc_share(p, k, n)` verify reference-counted types (`Arc`, `Rc`, channels, thread cells) so only the final decrement can free the block.
- Super-C's own `std` containers and runtime are verified under these rules on every build.
