# Shared State: Arc, Mutex, RwLock, and LOCKDEP

Channels are fantastic for pipelines, but sometimes multiple coroutines genuinely need to share a cache, a metrics counter, or a connection pool. In C, a `pthread_mutex_t` sits awkwardly *next* to the data it protects, leaving a comment (`/* hold mu before touching count! */`) as the only thing standing between you and a Heisenbug.

In Super-C, **`Mutex<T>` and `RwLock<T>` wrap the data `T` directly**. You physically cannot touch the inner value without locking it first, and the RAII guard unlocks automatically the instant it leaves scope.

## Sharing Across Tasks with `Arc<Mutex<T>>`

To share one `Mutex<T>` among multiple `launch` coroutines, wrap it in `arc::Arc<T>` (atomic reference counting, whose reference-count deallocation is mathematically proved in `std` using `@counter`!):

```superc
import std::parallel::arc as arc;
import std::parallel::sync as sync;

pub fn main() i32 {
    let counter = arc::Arc::<sync::Mutex<i64>>::new(sync::Mutex::<i64>::new(0));
    let wg = sync::WaitGroup::new();

    for _ in 0..8 {
        wg.add(1);
        let c = counter.clone();
        let w = wg.clone();
        launch || {
            defer w.done();
            for _ in 0..100 {
                let mut guard = c.get().lock();
                *guard.get_mut() += 1;
            }
        };
    }

    wg.wait();
    let final_guard = counter.get().lock();
    let final_val = *final_guard.get();
    println("Final counter = {}", final_val);
    assert_eq(final_val, 800);
    return 0;
}
```

Watch two crisp syntax details in that snippet:

1. **`c.get()`:** `Arc<T>` exposes `&T` via `.get()` (no implicit deref magic hiding an indirection).
2. **`*guard.get_mut() += 1;`:** A `MutexGuard` auto-derefs for method calls (`guard.push(1)`), and exposes explicit `&T` / `&mut T` via `.get()` and `.get_mut()` (requiring `let mut guard` for mutable access).

And notice the cost: a `Mutex<T>` stores its lock word **inline** (zero heap allocation to construct!), and an uncontended lock/unlock in a release build compiles down to a single atomic CAS!

## Many Readers, Rare Writers: `RwLock<T>`

When 99% of your coroutines only *read* a shared table and only 1% update it, swap `Mutex<T>` for `sync::RwLock<T>`:

```superc
import std::parallel::sync as sync;

pub fn main() i32 {
    let rw = sync::RwLock::<Vector<i32>>::new(Vector::<i32>::new());
    {
        let mut w = rw.write();
        w.push(10);
        w.push(20);
    }
    {
        let r1 = rw.read();
        let r2 = rw.read(); // multiple concurrent readers allowed!
        println("r1.len()={}, r2[1]={}", r1.len(), r2.get()[1]);
    }
    return 0;
}
```

## Catching Deadlocks Before They Happen: `LOCKDEP`

Classic deadlock: Task A locks `mu1` then `mu2`; Task B locks `mu2` then `mu1`. In production, that bug hides for six months until Black Friday traffic aligns the timing window.

Super-C ships a built-in **lock-order checker (`lockdep = true`)** right inside the mutex implementation! Every `Mutex` carries a tiny 4-byte lock identity that tracks the lock acquisition graph at runtime in `lockdep` profiles (`LOCKDEP == true`). The very first time Task B acquires locks in the opposite order from Task A, **even if they never actually collide at the same instant**, `LOCKDEP` catches the cycle and reports both lock stacks!

And in release profiles (`LOCKDEP == false`), `if LOCKDEP { ... }` compiles down to **zero instructions**.

## Summary

- `arc::Arc<T>` gives thread-safe shared ownership; access `&T` with `.get()`.
- `sync::Mutex<T>` and `sync::RwLock<T>` own the protected value directly, cost zero heap allocations, and park coroutines instead of blocking OS threads.
- Enable `lockdep = true` in a test/dev profile to catch lock-order inversions automatically before they become deadlocks.
