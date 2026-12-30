# Channels and select

*"Do not communicate by sharing memory; instead, share memory by communicating."* Rob Pike said it best, and Super-C makes it ridiculously fast: bounded `Channel<T>` uses a **single-allocation, lock-free Vyukov MPMC ring** under the hood, falling back to parking only when the ring is actually empty or full.

## Sending and Receiving with `Channel<T>`

Create a bounded (backpressure-aware) or unbounded channel, grab cloneable `sender()` and `receiver()` handles, and hand them to coroutines:

```superc
import std::parallel::channel as chan;

pub fn main() i32 {
    let ch = chan::Channel::<i64>::bounded(8);
    let tx = ch.sender();
    let rx = ch.receiver();

    launch || {
        for i in 1i64..=5 {
            let _ = tx.send(i * 10);
        }
        // Dropping `tx` at the end of the coroutine closes the channel!
    };

    let mut total: i64 = 0;
    while let Some(v) = rx.recv() {
        total += v;
    }

    println("Channel total = {}", total);
    assert_eq(total, 150);
    return 0;
}
```

Notice how clean shutdown works: once all `Sender` handles are dropped (or `.close()` is called), `rx.recv()` drains any remaining items and then returns `None`. No magic sentinel values like `-1` needed!

You also have specialized channels in `std::parallel` for common topologies:

- **`std::parallel::oneshot`:** single request/reply delivery (`Sender<T>` / `Receiver<T>`).
- **`std::parallel::watch`:** latest-value coalescing broadcast (great for live config reloads).
- **`std::parallel::broadcast`:** bounded ring fan-out to multiple subscribers with backpressure.

## Multiplexing with `select`

What if a coroutine needs to listen on *two* channels at once, or bail out if neither produces a message within 50 milliseconds?

Use the built-in **`select`** statement! Notice there are **no commas** between arms; each arm sits on its own line:

```superc
import std::parallel::channel as chan;
import std::time as time;

pub fn main() i32 {
    let ch1 = chan::Channel::<i32>::bounded(4);
    let ch2 = chan::Channel::<i32>::bounded(4);
    let tx1 = ch1.sender();
    let _tx2 = ch2.sender(); // keep ch2 open so rx2 doesn't immediately return None!
    let rx1 = ch1.receiver();
    let rx2 = ch2.receiver();

    launch || {
        let _ = tx1.send(99);
    };

    let mut got: i32 = 0;
    select {
        v = rx1.recv() => {
            got = v.unwrap_or(-1);
        }
        v = rx2.recv() => {
            got = v.unwrap_or(-2);
        }
        timeout(time::Duration::from_millis(500)) => {
            got = -3;
        }
    }

    println("select received: {}", got);
    assert_eq(got, 99);
    return 0;
}
```

Under the hood, `select` never busy-polls: if no arm is immediately ready, it locks every arm in ascending address order (so two competing `select`s can never deadlock!), registers one wait node per arm on your stack frame, and parks the coroutine **once**. The first ready channel (or timer) wins and wakes the coroutine immediately. If multiple arms are already ready at entry, `select` chooses among them with randomized fairness.

Want a non-blocking poll instead of waiting? Replace `timeout(...)` with a `default => { ... }` arm! (You can't combine `default` and `timeout` in the same `select`.)

## Summary

- `chan::Channel::<T>::bounded(n)` / `unbounded()` provide multi-producer, multi-consumer channels backed by a lock-free ring.
- Dropping all senders (or calling `tx.close()`) closes the channel and makes `rx.recv()` return `None` once drained.
- `select { ... }` waits cleanly on multiple `recv()`, `send(v)`, `timeout(d)`, or `default` arms with zero polling and zero heap allocation.
