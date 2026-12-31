# Synchronization, Channels and select

## Synchronization Primitives

All primitives are **task-aware**: a coroutine that cannot proceed parks (yielding its
worker) instead of blocking the OS thread.

| Primitive | Description |
|-----------|-------------|
| `Mutex<T>` | Exclusive lock with RAII guard; the lock word lives in the value |
| `RwLock<T>` | Reader-writer lock with RAII guards |
| `Condvar` | Condition variable (both kinds of waiter queue a node in their own frame) |
| `Once` | One-time initialization |
| `WaitGroup` | Counter-based barrier |
| `Barrier` | Fixed-count synchronization point |
| `Semaphore` | Counting semaphore |

Timed forms: `acquire_timeout`, `wait_timeout`, `Condvar::wait_until`. `time::sleep`
parks on the scheduler's timer heap (`import std::time;`, `time::Duration::from_secs`/`from_millis`).

**Waiting costs no allocation, and neither does a primitive.** A `Mutex<T>` holds its lock
word inline and a `Condvar` holds its wait queue inline, so constructing either allocates
nothing. Beside the lock word sits a 4-byte identity that the lock-order checker (a profile with
`lockdep = true`) assigns and keys its history by, so a lock that moves keeps its history. A value
must not move while a waiter is queued against it, which nothing can do, since a waiter
only exists once a second thread shares the value through a pointer.
Every wait is a node in the waiter's own frame, queued under the paired mutex and unlinked
by its owner before that frame ends. A coroutine's node carries its park token; a plain
thread's node carries the address of a wake word in the same frame. A notify claims one
node under the mutex and wakes it, and passes the wake to the next node when it finds a
wait already over (a deadline or a cancellation got there first), so a wake is never
spent on a waiter that cannot use it. A wait (condvar or `select`) that consumed a notify
returns as notified even when a cancellation is pending: the consumed wake is never lost,
and the cancellation is taken at the next cancellation point. `sync_stats()` returns lock, wait and wake counters
when `SYNC_STATS` in `std/parallel/sync.spc` is true, and zeros otherwise.

**What a lock costs.** An uncontended acquisition and release are one atomic
read-modify-write each, and on a build with cross-module inlining (the release and bench
profiles) that is all they are: four instructions and one `cas` per side on arm64, with
no call, no barrier and no diagnostic left in the path. A contender spins with the
platform's spin hint for a bounded number of attempts and then queues. Every kind of
attempt is bounded: observations of a held lock by `MUTEX_SPIN`, the same observations
once another waiter is already queued by the shorter `MUTEX_SPIN_QUEUED`, and
acquisitions lost to another contender by `MUTEX_LOSSES`, after which the contender stops
spinning and takes the queue at its first opportunity. Bounding lost attempts is what
keeps a stream of hot re-acquirers from overtaking a waiter indefinitely: it cuts the
waiters' wait tail by about three quarters and levels their share of the lock. Spinning
less once someone is queued is worth another tenth to a half wherever waits reach the
queue at all, because a spinner there is waiting out a whole release it cannot shorten.
`try_lock` retries a bounded number of times too, so a `false` means "not taken" rather
than "was held": under contention it may refuse a lock that was free for an instant,
which is what lets it promise never to wait. Acquisition is otherwise
unfair by design, in that a woken waiter re-contends rather than being handed the lock,
because a hand-off would serialise every acquisition behind a wake. That wake is the
unlock's one release, spent on the waiter whose park it claimed: a `lock_c` waiter woken
that way re-contends even when a cancellation landed after the claim (the request is
taken at its next cancellation point, this loop's next park included). Giving the wait
up there left every waiter queued behind it parked for good; the test
`a_cancel_after_the_wake_claim_passes_the_release_on` pins the window with one busy
worker. The arm64 spin hint is `isb` (`sc_rt_cpu_relax`); `Mutex<T>` keeps its lock word
inline (no per-lock heap allocation).

OS-thread parking uses native futex primitives directly on the waiter's 4-byte wake word
(`os_sync_wait_on_address` / `os_sync_wake_by_address_*` on macOS/iOS, `SYS_futex`
`FUTEX_WAIT_PRIVATE` / `FUTEX_WAKE_PRIVATE` on Linux/Android, `WaitOnAddress` /
`WakeByAddress*` on Windows, `memory.atomic.wait32` / `memory.atomic.notify` on Wasm with
`+atomics`), retaining no per-thread heap parker. `MutexBucket` entries are
128-byte aligned to avoid false sharing across hash buckets. Wait records live in the parking
frame; `sc_rt_parked()` counts threads parked in kernel waits on POSIX (zero on Windows and
wasm). `Condvar::wait_raw_ex_unlock` lets lock-free callers (such as bounded `Channel<T>`)
skip mutex re-acquisition when a coroutine wake already unlinked its wait node (`WR_NOTIFY`).

For `Mutex`, `RwLock`, `Channel`, `WaitGroup`, `Condvar`, and `Arc` API syntax, see
[primitives.md](primitives.md).

## Channels

For channel construction and method signatures, see [primitives.md](primitives.md). Semantic
contracts:
- A borrow sent into a channel is stored in it: the channel, its senders, and its receivers
  hold it, so a `Channel<&i32>` cannot outlive what was sent (same for `Mutex<&T>`).
- **One allocation and lock-free bounded MPMC ring:** bounded channels place handle counts,
  cache-line-isolated Vyukov ring indices (`head`, `tail`) and inline `ChanSlot<T>` array (using
  2-step turn numbers `2*pos` / `2*pos+1` / `2*(pos+cap)` for exact logical capacity down to
  `cap == 1`, and cache-line-strided bit-rotated slot indexing for power-of-two `cap >= 256` to
  eliminate false sharing between adjacent slots), atomic `a_senders`/`a_receivers`/`a_closed`, and split cache-line-isolated
  `send_lock`+`not_full` / `recv_lock`+`not_empty` wait queues in one block freed by the last
  handle. Non-blocking sends and receives take no mutex; only slow-path parking/waking and
  `select` touch the split side locks. Unbounded channels move to a doubling heap ring on
  growth and halve below 25% occupancy above 16 slots. ZST payloads use no ring.
- **Batches wake what they can use:** bounded `send_batch` and `recv_batch` claim slots with a
  single CAS on the Vyukov ring, publish `seq` words in reverse (`fit-1` down to `0`) so peers
  observe full batches together, and wake at most as many waiters as items delivered or slots freed
  (unbounded channels take the state lock once); any remainder stays in order in the caller's vector.
  Blocking lock-free sends/receives spin briefly (`LF_WAIT_SPINS`) when no waiters are queued before
  locking the side wait mutex and parking; on AArch64, SeqCst `stlr`/`ldar` provides Dekker ordering
  without a standalone `dmb ish` per item.
- **Specialized channel patterns:**
  - `std::parallel::oneshot`: single-delivery `Sender<T>` / `Receiver<T>` (`send`, `recv`, `recv_until`, `recv_timeout`, `try_recv`, `close`); dropping `Sender` wakes `Receiver` with `None`; dropping `Receiver` returns `Err(value)` to `send`.
  - `std::parallel::watch`: latest-value coalescing `Sender<T>` / cloneable `Receiver<T>` (`send`, `get`, `get_and_update`, `has_changed`, `changed`, `changed_until`, `changed_timeout`, `subscribe`; requires `T: Send + Clone`).
  - `std::parallel::broadcast`: bounded ring fan-out `Sender<T>` / `Receiver<T>` with backpressure (`send`, `send_until`, `send_timeout`, `try_send`, `recv`, `recv_until`, `recv_timeout`, `try_recv`, `subscribe`, `close`; dropping a lagging subscriber reclaims its slots and unblocks senders).
  All three honor task cancellation and `task::within` scoped deadlines.

## select

Arms are separated by newlines (no commas). An arm operation is `ch.recv()`,
`ch.send(v)`, `timeout(d)`, or `default`; the optional binding gets exactly what the
operation returns (`Option<T>` for recv, `SendResult<T>` for send):

```superc
select {
    v = rx1.recv() => {                       // v: Option<i32>
        println("got {}", v.unwrap_or(-1));
    }
    rx2.recv() => {                           // binding is optional
        println("got from rx2");
    }
    tx.send(42) => {                          // bind `r =` for the SendResult
        println("sent");
    }
    timeout(time::Duration::from_secs(1)) => {
        println("timed out");
    }
}
```

`select` is a sugar keyword lowered in the desugar pass. Backed by
`std::parallel::selector`. Random fairness among ready arms; first-notifier-wins when
parked. A `default` arm fires immediately when nothing is ready. A `select` cannot have
both a `timeout` and a `default` arm. A closed channel makes its recv arm ready
(yielding `None`).

A wait registers one node per arm under every arm's lock (taken in address order, so two
selectors sharing channels cannot deadlock and one channel armed twice is locked once),
then waits ONCE: a coroutine parks under a single wake token, and a plain thread sleeps on
a single wake word in the same frame that every one of its nodes names. Neither polls. The
notify that wins names its arm, and that arm is retried first; the losing nodes are
unlinked in the same lock order before the frame ends.
