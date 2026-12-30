# Structured Concurrency with launch Coroutines

Concurrency in many systems languages forces an awkward choice:

- **Raw OS threads:** heavy (megabytes of stack each), expensive to context-switch, and terrible if you want 50,000 concurrent connections.
- **`async` / `await` coloring:** fast and lightweight, right up until you realize half your codebase is now duplicated into `foo` and `async fn foo`, every trait needs boxed futures, and you accidentally blocked an executor thread with one synchronous call.

Super-C refuses to make you color your functions. Instead, it gives you **stackful coroutines** scheduled across an M:N work-stealing thread pool, launched with a single keyword: **`launch`**.

## Launching Your First Coroutines

```superc
import std::parallel::sync as sync;

pub fn main() i32 {
    let wg = sync::WaitGroup::new();

    for i in 0..4 {
        wg.add(1);
        let w = wg.clone();
        launch || {
            defer w.done();
            println("Hello from coroutine #{}", i);
        };
    }

    wg.wait();
    return 0;
}
```

Three huge things are happening under the hood in those 15 lines:

1. **Zero function coloring.** Inside `launch || { ... }`, you call ordinary functions (`println`, file I/O, `wg.wait()`, channel `recv()`, `Mutex::lock()`). Whenever a coroutine waits on a lock, channel, timer, or async socket, it **parks** its 256 KiB guard-paged stack and hands the OS worker thread to another ready coroutine in nanoseconds: no `async`, no `.await`, no `Pin<Box<Future>>`.
2. **Preemptive fairness.** You can't accidentally starve the whole pool with a tight CPU loop. When a program uses `launch`, the compiler inserts cheap safepoint ticks on loop backedges (strip-mined on tight counted loops so hot loops still run at full speed) that yield cleanly when other coroutines are waiting.
3. **Automatic pool teardown (with optional fine-grained manual control).** When a program links any parallel subsystem, the compiler's `main` wrapper automatically tears down the linked subsystems in dependency order right after `main` returns: first the I/O reactor (`std::parallel::io::shutdown()`), then the blocking pool (`std::parallel::blocking::shutdown()`), and finally the coroutine scheduler (`std::parallel::runtime::shutdown()`), draining remaining tasks, joining worker threads cleanly, and freeing pooled stacks before leak checks run. All three shutdown calls are optional for ordinary programs, and programs that never use concurrency don't even load the runtime. When you want earlier teardown, custom grace periods, or non-aborting inspection, you can call them manually (see Section 12.5); the wrapper sees the prior shutdown and turns into a no-op.

## Compile-Time Race Safety: `Send`, `Sync`, and `'static`

Every `launch` closure is statically checked against `fn move() + Send + 'static`:

- **`fn move`:** the closure takes ownership of captured values (`let w = wg.clone();`), so the coroutine can't dangle after the launching loop iteration ends.
- **`Send`:** non-thread-safe types (like `Rc` or `alloc::Stack` containers) are rejected at compile time if you try to smuggle them across a `launch` boundary.
- **`'static`:** you cannot capture a borrowed `&local` pointing to the launcher's stack frame.

## Break It on Purpose

Watch what happens if you forget to clone `wg` (moving it on iteration 0) or try to share a stack reference across `launch`:

```superc,compile_fail
pub fn main() i32 {
    let local: i64 = 42;
    let r = &local;
    launch || {
        // Compile error! Cannot capture non-'static reference `&local` in `launch`.
        println("{}", *r);
    };
    return 0;
}
```

## Summary

- `launch || { ... };` spawns a lightweight stackful coroutine on Super-C's lazily started M:N work-stealing pool.
- Blocking on Super-C primitives (`Mutex`, `Channel`, `WaitGroup`, timers, async I/O) parks the coroutine without blocking the OS thread.
- `fn move() + Send + 'static` prevents dangling stack borrows and thread-unsafe captures at compile time.
- The `main` wrapper automatically tears down linked parallel subsystems on exit (`io`, `blocking`, `runtime`); calling their shutdown functions manually is optional and gives you fine-grained control over timing and grace periods.
