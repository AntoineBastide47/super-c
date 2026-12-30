# 17.1 Designing the Checked Core

Welcome to **Part V**: our grand finale!

We've toured every corner of Super-C: ownership, borrowing, modules, generics, interfaces, compile-time proofs, M:N coroutines, `parallel for`, portable `Simd<T, N>`, `hotspot`, and `inspect`. Now let's wire them all together into one cohesive mini-project: **Pulse**, a verified, parallel, SIMD-accelerated telemetry aggregator that ingests sensor readings, proves its window invariants at compile time, scans batches in parallel across cores, and computes clamped statistics at full vector speed.

## Step 1: A Proved Ring-Window Core

First, let's build `SampleStats`, a struct that tracks a batch of bounded sensor readings (`min`, `max`, `sum`, `count`). Instead of hoping callers never divide by zero or observe `min > max`, we lock those guarantees into **struct invariants** and **function contracts**:

```superc
struct SampleStats
    invariant self.count <= 1_000_000 && (self.count == 0 || self.min_val <= self.max_val) && self.sum >= -(self.count as i64) * 10_000 && self.sum <= (self.count as i64) * 10_000
{
    pub(read) count: u64,
    pub(read) sum: i64,
    pub(read) min_val: i64,
    pub(read) max_val: i64,
}

extend SampleStats {
    pub fn empty() SampleStats
        ensures |r| r.count == 0
    {
        return SampleStats { count: 0, sum: 0, min_val: 0, max_val: 0 };
    }

    pub fn record(self: &mut Self, value: i64)
        requires value >= -10_000 && value <= 10_000
        requires self.count < 1_000_000
        ensures self.count == old(self.count) + 1
    {
        if self.count == 0 {
            self.min_val = value;
            self.max_val = value;
        } else {
            if value < self.min_val {
                self.min_val = value;
            }
            if value > self.max_val {
                self.max_val = value;
            }
        }
        self.sum += value;
        self.count += 1;
    }

    pub fn mean(self: &Self) i64
        requires self.count > 0
    {
        // Zero-overhead division: the prover knows `self.count > 0`!
        return self.sum / (self.count as i64);
    }
}

fn clamp_reading(raw: i64) i64
    ensures |r| r >= -10_000 && r <= 10_000
{
    if raw < -10_000 { return -10_000; }
    if raw > 10_000 { return 10_000; }
    return raw;
}

fn ingest_batch(batch: []i64) SampleStats
    requires batch.len() > 0 && batch.len() <= 1_000_000
    ensures |r| r.count == batch.len() as u64
{
    let mut stats = SampleStats::empty();
    let mut i: usize = 0;
    while i < batch.len()
        invariant i <= batch.len() && stats.count == i as u64
    {
        let safe_val = clamp_reading(batch[i]);
        stats.record(safe_val);
        i += 1;
    }
    return stats;
}

pub fn main() i32 {
    let batch: [i64; 5] = [120, -50, 99_999, 400, 30];
    let stats = ingest_batch(batch[0..5]);

    println("count={} min={} max={} mean={}", stats.count, stats.min_val, stats.max_val, stats.mean());
    assert_eq(stats.count, 5u64);
    assert_eq(stats.min_val, -50);
    assert_eq(stats.max_val, 10_000);
    return 0;
}
```

Pause and check what Super-C just proved for you **at compile time**:

1. `clamp_reading`'s postcondition `r >= -10_000 && r <= 10_000` feeds straight into `stats.record(safe_val)`'s precondition, with no duplicate checks!
2. `self.sum += value` is mathematically proved **overflow-free** for up to a million clamped samples.
3. `self.min_val <= self.max_val` holds across every non-empty `SampleStats` forever.
4. `stats.mean()` can never divide by zero, and emits **zero** runtime check instructions.

Next, let's scale Pulse across every CPU core using `launch`, channels, and `parallel::reduce`!
