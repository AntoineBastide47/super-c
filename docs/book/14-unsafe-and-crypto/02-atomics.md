# Atomics and Memory Ordering

Locks (`Mutex`, `RwLock`) are the right default for almost all shared mutable state. Yet sometimes (a lock-free ring buffer, a fast telemetry counter, a one-time initialization flag, or a custom reference count), you want to talk straight to the CPU's atomic instructions.

Super-C gives you safe, typed **`Atomic<T>`** (`std::parallel::atomics`) with explicit **`MemoryOrder`** on every single operation, with no hidden "default SeqCst" hiding performance cliffs and no accidental non-atomic data races.

## Safe `Atomic<T>` Operations

`Atomic<T>` works over built-in integer types (`i8..i64`, `u8..u64`, `isize`, `usize`, `bool`):

```superc
import std::parallel::atomics as atomics;

pub fn main() i32 {
    let counter = atomics::Atomic::<u64>::new(0);

    let prev = counter.fetch_add(10, atomics::MemoryOrder::Relaxed);
    let ok = counter.compare_exchange(10, 42, atomics::MemoryOrder::AcqRel, atomics::MemoryOrder::Acquire);
    let now = counter.load(atomics::MemoryOrder::Acquire);

    println("prev={}, cas_ok={}, now={}", prev, ok, now);
    assert_eq(prev, 0u64);
    assert(ok);
    assert_eq(now, 42u64);
    return 0;
}
```

## Choosing the Right `MemoryOrder` (Without a PhD in CPU Speculation)

Modern CPUs and compilers love reordering loads and stores for speed. `MemoryOrder` tells both the compiler and the silicon which reorderings are forbidden:

| Order | Plain-English meaning | Typical use |
|---|---|---|
| `Relaxed` | Atomic only; no cross-variable ordering guarantee | Stats counters, approximate metrics, refcount increments |
| `Acquire` | Reads/writes *after* this load cannot move *before* it | Taking a lock, reading a "ready" flag before reading published data |
| `Release` | Reads/writes *before* this store cannot move *after* it | Releasing a lock, publishing data before setting a "ready" flag |
| `AcqRel` | Both `Acquire` and `Release` (for read-modify-write ops) | `fetch_sub` on refcounts, lock-free CAS handoffs |
| `SeqCst` | Single global total order across all `SeqCst` ops | Dekker-style cross-variable synchronization when in doubt |

The classic **Acquire-Release handshake** is the bread and butter of lock-free code:

1. **Producer** writes the payload, then performs `flag.store(1, Order::Release)`.
2. **Consumer** loops until `flag.load(Order::Acquire) == 1`, and is now guaranteed to see every write the producer made before the `Release` store!

Note that passing an illegal ordering (such as `Release` to a `load` or `Acquire` to a `store`) panics loudly at runtime (`"invalid memory order"`), so subtle misuse never silently corrupts memory.

## Standalone Fences and Raw Atomics

- Need a memory barrier without a specific atomic variable? Call `atomics::fence(Order::SeqCst)` (or `Acquire`/`Release`).
- Building low-level runtime internals directly on raw pointers (`*mut usize`)? `ffi/atomic.spc` provides the `unsafe fn` raw equivalents (`atomic::load_usize`, `atomic::add_usize`, `atomic::cas_usize`), used inside `std`'s proved `@counter` reference counts!

## Summary

- Use `std::parallel::atomics::Atomic<T>` with explicit `MemoryOrder` (`Relaxed`, `Acquire`, `Release`, `AcqRel`, `SeqCst`).
- Use `Relaxed` for pure counters, `Release`/`Acquire` pairs for publishing data across threads, and `SeqCst` when you need a single global order.
- Prefer `Mutex`, `RwLock`, and `Channel` unless profiling shows you genuinely need lock-free atomics.
