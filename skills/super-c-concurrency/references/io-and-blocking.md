# Async I/O and Blocking Calls

## Async I/O

Task-aware sockets (`std::net`; `IoError` and `IoErrorKind` are prelude types), lean socket async I/O
(`std::parallel::io`), and async file/batch/ring primitives (`std::parallel::ring`) park coroutines
on a platform completion proactor or readiness reactor.

```superc
let listener = net::TcpListener::bind("127.0.0.1", 0).unwrap();  // (host, port); 0 = ephemeral
launch || {
    // One acceptor task; every connection gets its own task, parked on the I/O backend.
    loop {
        switch listener.accept() {               // parks the coroutine
            Ok(stream) => {
                launch || {
                    handle_connection(&stream);  // owned capture: use it, never move it out
                };
            },
            Err(_) => {
                break;
            },
        };
    }
};
```

`bind` takes host and port as separate arguments; `accept` returns
`Result<TcpStream, IoError>` (no peer-address tuple; the stream carries it). Consume
these Results with `switch` or `.unwrap()`: the `?` operator cannot move a `Free` payload
(like a `TcpStream`) out of the Result. A closure that owns a captured stream may call
its methods but not move it out. Pass `&stream` to helpers.

`net::TcpStream` accept/read/write/connect park the coroutine; `UdpSocket` too, IPv4 or IPv6,
with every failure a `Result<T, IoError>`.

**Backends by platform** (`std/parallel/proactor.spc`, `std/parallel/io.spc`, `std/parallel/ring.spc`,
`ffi/sc_uring.spc`, `ffi/sc_iocp.spc`, `ffi/sc_io.spc`):

- **Linux:** per-worker `io_uring` completion rings (`SINGLE_ISSUER | DEFER_TASKRUN | COOP_TASKRUN`
  probed at startup) hooked into the scheduler (`std/parallel/runtime.spc`), with automatic
  fallback to the readiness reactor (`io_uring` `POLL_ADD` or `epoll`, + blocking pool for files).
  Override with `SC_IO_BACKEND=auto|io_uring|epoll` or `SC_IO_NO_URING=1`.
- **Windows:** native IOCP overlapped completion proactor for sockets and `FILE_FLAG_OVERLAPPED`
  files (no `FD_SETSIZE` ceiling), with `WSAPoll` readiness fallback (dynamically grown, sockets
  only). Override with `SC_IO_BACKEND=auto|iocp|wsapoll`.
- **macOS / iOS:** batched `kqueue` readiness reactor for sockets/pipes + blocking pool for files.
- **Android / WASI:** `io_uring` / `epoll` + blocking pool on Android; synchronous fallback on WASI.

**Completion and zero-copy APIs** (`std/parallel/io.spc` and `std/parallel/ring.spc`):

- Lean core in `std/parallel/io.spc` (imported by `std::net` without pulling in `std::parallel::blocking`
  or file/ring types): `io::backend_name()`, `io::capabilities()` (`IoCaps`), `io::accept`, `io::send_zc`
  (`IORING_OP_SEND_ZC` waiting for `IORING_CQE_F_NOTIF`, falling back to normal send), and `io::splice`
  (`IORING_OP_SPLICE`, falling back to buffered copy).
- High-throughput file, batch, and dedicated-ring APIs in `std/parallel/ring.spc`:
  - `ring::AsyncFile`: positional/streaming async file I/O (`open`, `read_at`, `write_at`, `read`,
    `write`, `fsync`, `fdatasync`, `stat_size`, `close`); uses `io_uring` on Linux, overlapped IOCP
    on Windows, and `std::parallel::blocking` on readiness-only OSes.
  - `ring::IoBatch`: submits a batch of file/fd operations in one `io_uring_enter` (falls back to
    sequential execution on non-`io_uring` backends).
  - `ring::IoRing`: dedicated ring handle supporting registered fixed buffers (`READ_FIXED`/`WRITE_FIXED`),
    registered fixed files (`IOSQE_FIXED_FILE`), kernel-managed provided buffer rings (`BufRing` +
    auto-recycling `RecvBuf`), and multishot operations (`MultishotAccept`, `MultishotRecv`), all with
    portable fallbacks when kernel capabilities are absent.
- Zero-coroutine batched filesystem I/O in `std/platform/batch_fs.spc` (`stat_exists`, `read_files`,
  `publish_files`, `write_files_atomic`): shares a dedicated `io_uring` ring on Linux for multi-file
  compiler I/O (`src/link/ar.spc`, `src/driver/emit.spc`) with automatic single-file fallback on
  non-Linux targets or when `SC_BATCH_IO=0`, `SC_IO_BACKEND=epoll`, or `SC_IO_NO_URING=1`.

**Proactor contract** (`std/parallel/proactor.spc`, `std/parallel/runtime.spc`). On Linux, each
scheduler worker owns a ring lazily created on first use and polled via zero-overhead hooks
registered on `runtime` (gated by an unlikely flag when inactive). Every in-flight completion
operation parks on a stack-pinned wait record; on timeout, cancellation, or shutdown, the caller
issues an async cancel (`IORING_OP_ASYNC_CANCEL` / `CancelIoEx`) and stays parked until the
kernel delivers the completion before unwinding, keeping borrowed stack buffers sound. `io::close`
cancels pending operations on the fd across active worker rings / IOCP before closing.

**Readiness reactor contract** (`std/parallel/io.spc`, `ffi/sc_io.spc`). Used on macOS/iOS
(`kqueue`), Android (`io_uring`/`epoll`), and Linux/Windows fallback modes. The reactor thread
alone touches the per-descriptor records (never freed while the reactor runs) and waiter lists;
tasks reach it through a lock-free command list. A wait is a node in the waiting task's frame,
published by the park hand-off and carrying the park token the reactor claims like a timer or
cancellation does. `EV_MAX` is 256 events per poll, and `wake_pending` coalesces concurrent
`sc_io_wake` calls on all native backends so at most one write/send hits the wake channel per
poll cycle.

- **Registration paths by backend:** On all native backends (`!wasm`: macOS/iOS `kqueue`,
  Linux/Android `io_uring`/`epoll`, Windows `WSAPoll`), `commit_arm` pushes the command
  lock-free with zero kernel registration syscalls and wakes the reactor if sleeping;
  `reactor_main` batches up to `EV_MAX` one-shot entries into `sc_io_wait_batch` under
  `reg_enter`/`reg_leave` (flushing overflow batches into dedicated `fevs`/`fgens` buffers so
  blocking-poll events are never clobbered). On Linux `io_uring`, each `IORING_OP_POLL_ADD` SQE
  carries a per-fd generation bumped by `sc_io_forget` so stale CQEs from closed descriptors are
  dropped, and `sc_io_forget` submits `IORING_OP_POLL_REMOVE` for armed directions and wakes the
  reactor so `io_uring` releases its kernel `struct file` reference on close; the `epoll` fallback
  tracks the union of bits registered since the last event so neither direction drops the other.
- **Close and lifetime exclusion:** Interests are never removed one by one. A wait ending by
  deadline, cancel, or shutdown parks until the reactor acknowledges removal. Every `net` handle
  closes through `io::close`, which cancels proactor ops and excludes the close from in-flight
  reactor registrations (`reg_enter`/`reg_leave`; on macOS an overlapping `close` and `kevent` on
  the same socket wedges both threads in the kernel) before advancing the record's generation. The
  leaving mark (`G_USERS`) is cleared by CAS in `shutdown` and reactor startup, never by a store.
  A raw `close(2)` bypasses this exclusion.
- **Return values and shutdown:** `wait_until` reports `false` on deadline, cancellation,
  shutdown, or unwatchable descriptors (closed or internal poller/wake descriptors checked via
  `sc_io_is_internal` / `sc_io_set`); descriptors epoll cannot watch (regular files) report
  ready. `io::shutdown()` drains proactor completions and reactor waits and joins the
  reactor/IOCP thread. `io::pending_waits()` counts wait records (not kernel registrations);
  `io_stats()` returns counters when `IO_STATS` is true.

Measured reactor decisions: batching one-shot registrations in `reactor_main` via
`sc_io_wait_batch` eliminates cross-worker lock contention (`kqlock` on macOS, `CRITICAL_SECTION`
on Windows, `epoll_ctl` / `io_uring` SQ submission on Linux). A global live-wait counter added
cross-core traffic and a shutdown race, so stopping scans the task registry's wait records
(`admit`).

## Blocking Calls

```superc
extern "C" "unistd.h" {
    @blocking
    fn sleep(seconds: u32) u32;   // every call runs on the blocking pool; caller parks
}

// Or inline (import std::parallel::blocking as blocking):
let got = blocking::call(fn() i64 {
    return heavy_compute();       // runs on a separate blocking-pool thread
});
```

`@blocking` sits on the extern **function declaration** (inside the block, one per
function) and is rejected on variadics. `blocking::call<F: fn move() T + Send, T>` runs
the closure on a **separate blocking pool** while the calling coroutine parks. Use for C
library calls that block their OS thread.

**Blocking-pool contract** (`std/parallel/blocking.spc`). A `call` and a `@blocking`
call are not cancellable: their whole record (queue link, closure, result) lives in the
caller's frame and costs no allocation, and the pool thread's wake of the caller is its
last touch of that frame. `call_c` is a cancellation point: its record is heap-owned and
reference-counted (recycled within `CACHE_BUDGET` bytes), a cancellation abandons the
task's side without stopping the body, and whichever side ends with the value destroys
it exactly once; the task unwinds from the call as from any cancelled wait. From a plain
thread every form blocks for the value; from a pool thread (a body that calls again) the
body runs in place, so a saturated pool never waits on itself. wasm has no pool (one thread):
every form runs in place there. Bounds: at most
`MAX_THREADS` threads exist, creation reservations included (reserve under the lock,
create outside it, publish the handle before the thread takes work); at most
`MAX_PENDING` accepted calls wait for a thread, past which a coroutine parks for
admission on a node in its own frame and a plain thread blocks. Ordering across workers
is not FIFO. Idle threads exit after `set_idle_ns` (ten seconds by default; negative: never), announce
their handle first, and are joined at the next creation or at shutdown. The queue is a
spinlock, idle threads park on their own word, and one thread spins for the next job
with an adaptive budget: a stream of short calls costs no thread wake. A thread counts
itself out of a call and, with no spinner, becomes it BEFORE the caller is woken, so a
caller that calls again at once is covered instead of reserving a creation. `stats()`
reads the counters under the lock.

**Shutdown.** `try_shutdown(grace_ns)` closes the pool (a call made while it closes,
and every admission waiter, runs on its caller's own thread), drains accepted work and
joins announced exits until the deadline, and reports `{queued, running, threads,
released}`. What remains keeps its records, handles and the pool; an expired deadline
never means a foreign call stopped; a late completion still settles its caller; a later
attempt finishes the drain. `shutdown()` is `try_shutdown(SHUTDOWN_GRACE_NS)` and aborts
when the pool is not released. The first pool build registers an `atexit` handler that runs
`try_shutdown(SHUTDOWN_GRACE_NS)` (never from a pool thread): a program that returns from
`main` without calling `shutdown` releases an idle pool and stays leak-clean; outstanding
work keeps the pool, and the leak gate reports it. Call it before `runtime::shutdown()`: a task parked in a
call keeps its stack until the call returns, which the scheduler's own bounded shutdown
reports rather than frees, and pool threads left running are reported as leaked under
`SC_LEAK_CHECK`. Two rules keep a closing pool from releasing under a submitter still
inside its park hand-off tail (the caller's task is then reported unresponsive at the
scheduler's shutdown with its body already returned: `state 1 phase 0 done true handoff
1`, fields the report prints for this reason). A creation reservation (`starting`) stays
counted until the thread is on the live list: `spawn_thread` joins announced exits first
and those joins release the lock, so a reservation dropped before them left a shutdown
with nothing to wait for; it released and freed the pool, and the creator then took the
freed lock for good, its new thread parked on a publication that never came. A thread
popped from the idle stack is signalled only after the pool lock is released, by a worker
the scheduler may hold off for as long as it likes, and may meanwhile take the job on its
own timed wake, serve it, retire and be joined: `pop_idle` counts the wake owed
(`PThread.wakes`), `wake_thread` pays it off after releasing the thread's lock, and the
reap frees no record with a wake still owed.

**In-place execution was measured and rejected.** Moving the scheduling role off the
calling worker's OS thread (a replacement worker per blocking call, a permit to take
back before returning to compute) costs at least one thread wake in each direction, the
same floor as the hand-off it would replace, plus queue ownership transfer, TLS
restoration and cancellation masking per call. The hand-off's
own cost is the thread wake, not the records: with zero allocations per call the
round trip is bounded by the wake, and a spinning pool thread already removes that wake
for a stream of calls. Keep the pool. The measured residue is on the scheduler side:
pool threads' wakes reach workers through the injection queue one at a time, so under a
mixed compute-and-call load workers take one task per injection lock instead of a
share; that is the queue's take policy, not the pool.

Other measured pool decisions: an OS mutex for the queue spent fan-out in
`__psynch_mutexwait`, so the queue keeps its spinlock. Each idle pool thread parks on its own
inline 3-state futex word (`PThread.park`: `0` idle, `1` notified, `2` parked in kernel) via
`sc_rt_park` / `sc_rt_unpark_one`, skipping the kernel unpark syscall when popped before
entering the kernel wait and avoiding per-thread heap mutex/condvar allocation.
The spinner's ceiling (`SPIN_MAX`): 8192 cost the mixed lane 12%, 128 made fan-out worse,
no spinner made the round trip ten times slower, and an early yield of the pool lock cost
the mixed lane 13%. The spinner covers one queued job: covering every job starved a burst
behind one thread. A 16-thread pool measured worse (284 against 267 Mcycles).
