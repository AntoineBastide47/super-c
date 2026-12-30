# 17.2 Scaling Out with Coroutines and Parallel Reductions

Our checked core handles one batch safely. Now suppose telemetry arrives continuously from multiple sensor producers while we also want to crunch huge historical slices across all CPU cores.

Let's combine **M:N `launch` coroutines + `Channel<T>`** for streaming ingestion with **`parallel::reduce`** for multi-core aggregation, with zero mutexes and zero data races!

```superc
import std::parallel::channel as chan;
import std::parallel::data as parallel;

struct BatchSummary {
    pub count: u64,
    pub sum: i64,
}

fn combine_summary(a: BatchSummary, b: BatchSummary) BatchSummary {
    return BatchSummary {
        count: a.count + b.count,
        sum: a.sum + b.sum,
    };
}

fn summarize_slice(xs: []i64) BatchSummary {
    return parallel::reduce(
        xs,
        fn() BatchSummary { return BatchSummary { count: 0, sum: 0 }; },
        fn(acc: BatchSummary, x: &i64) BatchSummary {
            return BatchSummary { count: acc.count + 1, sum: acc.sum + *x };
        },
        combine_summary,
    );
}

pub fn main() i32 {
    let ch = chan::Channel::<BatchSummary>::bounded(8);
    let rx = ch.receiver();

    // Launch 4 producer coroutines; each builds a batch and reduces it across workers.
    for worker_id in 1i64..=4 {
        let tx = ch.sender();
        launch || {
            let mut readings = Vector::<i64>::with_capacity(256);
            for i in 0i64..256 {
                readings.push(worker_id * 10 + (i % 5));
            }
            let summary = summarize_slice(readings[0..256]);
            let _ = tx.send(summary);
        };
    }

    let mut total = BatchSummary { count: 0, sum: 0 };
    while let Some(part) = rx.recv() {
        total = combine_summary(total, part);
    }

    println("Ingested {} readings across 4 streams, total sum = {}", total.count, total.sum);
    assert_eq(total.count, 1024u64);
    return 0;
}
```

Look how cleanly everything snaps together:

- Every producer coroutine owns its `tx` clone and its `readings` buffer: zero shared mutable state.
- When all 4 coroutines finish and drop their `tx` senders, the channel closes automatically and `rx.recv()` drains any buffered summaries and returns `None`!
- Inside each producer, `summarize_slice` fans out across the same M:N work-stealing pool without spawning extra OS threads or risking thread-pool starvation.

Now let's give our inner loop a 4x to 8x turbo boost with portable SIMD and verify its generated assembly with `super-c inspect`!
