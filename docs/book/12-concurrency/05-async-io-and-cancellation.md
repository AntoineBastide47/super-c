# Cancellation, Deadlines, and Async I/O

Starting a background task is easy. **Stopping** a background task cleanly (without leaking sockets, half-written files, or zombie goroutines that live forever in your server's RAM) is where real production systems earn their gray hair.

Super-C builds **structured cooperative cancellation** and **scoped deadlines** straight into the compiler and runtime (`std::parallel::task`).

## Structured Lifetimes with `TaskGroup`

A `task::TaskGroup` bundles a cancellation source with every child coroutine it spawns. Even if you forget to call `.join()`, dropping a `TaskGroup` automatically joins its children (with cancellation masked so cleanup always completes), so **no orphaned background tasks can outlive the scope that started them**:

```superc
import std::parallel::task as task;
import std::time as time;

pub fn main() i32 {
    let mut group = task::TaskGroup::new();

    group.spawn(|| {
        // Long sleep that cleanly unwinds the instant `group.cancel()` fires!
        time::sleep(time::Duration::from_secs(60));
    });

    group.spawn(|| {
        let mut x: i64 = 0;
        for i in 0i64..1000 {
            x += i;
        }
        let _ = x;
    });

    // Give the fast child a moment, then cancel the slow sleeper.
    time::sleep(time::Duration::from_millis(20));
    group.cancel();

    let report = group.join();
    println("TaskGroup report: completed={}, cancelled={}", report.completed, report.cancelled);
    assert_eq(report.completed + report.cancelled, 2usize);
    return 0;
}
```

Wait: how did `time::sleep(60s)` stop in milliseconds and still run every `defer` and `Free::free` destructor along the way?

Because Super-C compiles **cancellation edges** directly into task-reachable code! When a coroutine receives a cancellation request while parked in a cancellable wait (`time::sleep`, `Channel`, `Mutex`, `Condvar`, async TCP/UDP I/O) or at a loop safepoint, it runs its normal RAII cleanup ladder (running every `defer`, every `defer(err)`, and every local destructor in LIFO order) and exits cleanly.

Even better: **destructors (`Free::free`) automatically run with cancellation masked**, so a cleanup routine can never be aborted halfway through releasing a resource. And just in case a buggy destructor tries to block forever during shutdown, setting `SC_DROP_WAIT_MS` imposes a hard cap on destructor waits, while `super-c lint` flags unbounded waits inside `Free::free` at compile time!

## Scoped Deadlines with `task::within`

Need an entire tree of calls (including any child coroutines they spawn!) to respect one overarching timeout? Wrap the work in `task::within`:

```superc
import std::parallel::task as task;
import std::time as time;

pub fn main() i32 {
    task::within(time::Duration::from_millis(30), || {
        // Every cancellable wait inside this scope automatically caps its deadline to 30 ms!
        time::sleep(time::Duration::from_secs(10));
    });
    println("Returned right on schedule instead of waiting 10 seconds!");
    return 0;
}
```

If you nest a shorter `task::within` inside a longer one, the inner scope inherits the **earlier** of the two deadlines: a subtask can tighten its own budget, never silently extend its parent's.

## Manual Cancellation: `CancelSource` and `CancelToken`

When you want finer control (like cancelling a single pipeline stage on `SIGINT`), split a source and token with `let (src, tok) = task::CancelSource::new();`:

- Workers bind themselves with `tok.bind_current();` (or poll `tok.is_cancelled()`).
- The controller triggers `src.cancel(runtime::CR_USER);`.
- Dropping `src` and all `tok` handles is completely safe even while bound tasks are still running.

## Non-Blocking Async I/O Without `.await`

Super-C's `std::net` (`TcpListener`, `TcpStream`, `UdpSocket`) and `std::io` integrate directly with the coroutine reactor (`kqueue` on macOS, `epoll` on Linux, IOCP on Windows). Inside a `launch` coroutine, calling `stream.read(buf)` or `listener.accept()` **automatically parks the coroutine** until the kernel reports readiness, honoring both `CancelSource` and `task::within` deadlines while letting you write straightforward sequential code.

## Automatic vs Fine-Grained Manual Shutdown

Most programs never need to write a single line of shutdown boilerplate. Whenever your binary links any of the three parallel subsystems, the compiler's generated `main` wrapper automatically shuts them down right after `main` returns in strict dependency order (and skips any subsystem your program never linked):

1. **`std::parallel::io::shutdown()`**: stops the OS reactor/proactor poller thread, settles pending I/O waits, and releases the kernel poller handle.
2. **`std::parallel::blocking::shutdown()`** (or **`blocking::try_shutdown(grace_ns)`**): stops accepting new blocking-pool jobs, drains in-flight work up to the grace period, and retires pool threads (returning a `ShutdownReport` from `try_shutdown` instead of aborting if work is still running).
3. **`std::parallel::runtime::shutdown()`** (or **`runtime::try_shutdown(opts)`**): cancels remaining coroutines, waits up to `opts.grace_ns`, and tears down the M:N worker pool (returning a `ShutdownResult` with `completed`/`cancelled`/`unresponsive` counts from `try_shutdown`, and honoring `opts.abort_on_unresponsive = false` without letting exit teardown override it).

All three shutdown functions are **optional** and **idempotent**. Reach for them manually only when you want fine-grained control, such as draining the pool mid-program, enforcing a custom grace period, or inspecting unresponsive tasks instead of aborting on exit. If you shut down all three manually, call them in that same dependency order (`io`, then `blocking`, then `runtime`):

```superc
import std::parallel::blocking as blocking;
import std::parallel::io as io;
import std::parallel::runtime as runtime;

pub fn main() i32 {
    let mut opts = runtime::ShutdownOptions::defaults();
    opts.grace_ns = 100_000_000;
    opts.abort_on_unresponsive = false;

    io::shutdown();
    let b = blocking::try_shutdown(100_000_000);
    let r = runtime::try_shutdown(opts);
    println("blocking released={}, runtime unresponsive={}", b.released, r.unresponsive);
    assert(b.released);
    assert_eq(r.unresponsive, 0usize);
    return 0;
}
```

If you restart the pool after a clean manual `shutdown()`, automatic teardown at process exit re-arms itself automatically.

## Summary

- `task::TaskGroup` ties child coroutines to a lexical scope and returns a `completed`/`cancelled` report on `join()`.
- `task::within(duration, || { ... })` propagates a monotonic deadline to all waits and child tasks inside the scope.
- Compiled cancellation edges unwind RAII destructors and `defer(err)` blocks cleanly while masking cancellation inside `Free::free`.
- Network and timer I/O park coroutines transparently on the OS reactor with zero `async`/`await` coloring.
- The `main` wrapper shuts down linked `io`, `blocking`, and `runtime` subsystems automatically on exit; calling `io::shutdown()`, `blocking::shutdown()` / `try_shutdown`, and `runtime::shutdown()` / `try_shutdown` manually is optional for fine-grained control.
