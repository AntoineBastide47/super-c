// Scheduler evaluation benchmark suite covering core M:N runtime dimensions:
//
//   sched_fanout_fanin          balanced fan-out / fan-in via launch + WaitGroup
//   sched_work_stealing_skewed  skewed per-task work stressing work-stealing load balance
//   sched_channel_pingpong      two-coroutine ping-pong across bounded(1) channels
//   sched_channel_mpmc          4-producer / 4-consumer contention on a bounded(64) channel
//   sched_timer_churn           concurrent short timer arm/disarm/promote on the timer heap
//   sched_cancel_storm          cooperative cancellation sweep over a TaskGroup of parked tasks
//   sched_fork_join_nested      recursive binary fork-join tree of depth 10 (1024 leaves)
//
// Run with `super-c bench --filter=sched_`. Every lane validates a deterministic checksum or count
// via `b.tally`; a mismatch fails the benchmark.

import std::parallel::runtime as rt;
import std::parallel::sync as sync;
import std::parallel::channel as channel;
import std::parallel::atomics as atomics;
import std::parallel::arc as arc;
import std::parallel::task as task;
import std::time as time;
import std::testing::bench as bench;

const FANOUT_TASKS: i64 = 512;
const FANOUT_STEPS: i64 = 64;
const SKEWED_TASKS: i64 = 256;
const PINGPONG_ITERS: i64 = 4096;
const MPMC_PRODS: i64 = 4;
const MPMC_CONS: i64 = 4;
const MPMC_PER_PROD: i64 = 1024;
const TIMER_TASKS: i64 = 128;
const CANCEL_TASKS: i64 = 256;
const FORK_DEPTH: i32 = 10;

// Deterministic SplitMix64 mixing step used to produce verifiable non-trivial work.
const fn mix64(x0: u64) u64 {
    let mut x = x0.wrapping_add(0x9E3779B97F4A7C15u64);
    x = (x ^ x >> 30).wrapping_mul(0xBF58476D1CE4E5B9u64);
    x = (x ^ x >> 27).wrapping_mul(0x94D049BB133111EBu64);
    return x ^ x >> 31;
}

const fn work_steps(seed: u64, steps: i64) u64 {
    let mut acc = seed;
    for _ in 0..steps {
        acc = mix64(acc);
    }
    return acc;
}

@bench
/// Balanced fan-out / fan-in: 512 tasks each run 64 SplitMix64 steps and fold into a checksum.
pub fn sched_fanout_fanin(b: &mut bench::Bencher) {
    let mut expected: u64 = 0;
    for i in 0..FANOUT_TASKS {
        expected ^= work_steps(i as u64 + 1, FANOUT_STEPS);
    }
    b.each(FANOUT_TASKS);
    b.unit("task");
    while b.running() {
        let wg = sync::WaitGroup::new();
        wg.add(FANOUT_TASKS);
        let acc = arc::Arc::<atomics::Atomic<u64>>::new(atomics::Atomic::<u64>::new(0));
        for i in 0..FANOUT_TASKS {
            let w = wg.clone();
            let a = acc.clone();
            let id = i as u64 + 1;
            launch || {
                let v = work_steps(id, FANOUT_STEPS);
                let _ = a.get().fetch_xor(v, atomics::MemoryOrder::Relaxed);
                w.done();
            };
        }
        wg.wait();
        let got = acc.get().load(atomics::MemoryOrder::Acquire);
        bench::black_box(got);
        let ok = if got == expected {
            FANOUT_TASKS
        } else {
            0i64
        };
        b.tally(FANOUT_TASKS, ok);
    }
}

@bench
/// Skewed work-stealing: task `i` executes `(i + 1) * 16` steps with periodic yields.
pub fn sched_work_stealing_skewed(b: &mut bench::Bencher) {
    let mut expected: u64 = 0;
    for i in 0..SKEWED_TASKS {
        expected ^= work_steps(i as u64 + 7, (i + 1) * 16);
    }
    b.each(SKEWED_TASKS);
    b.unit("task");
    while b.running() {
        let wg = sync::WaitGroup::new();
        wg.add(SKEWED_TASKS);
        let acc = arc::Arc::<atomics::Atomic<u64>>::new(atomics::Atomic::<u64>::new(0));
        for i in 0..SKEWED_TASKS {
            let w = wg.clone();
            let a = acc.clone();
            let id = i as u64 + 7;
            let steps = (i + 1) * 16;
            launch || {
                let mut v = id;
                let mut rem = steps;
                while rem > 0 {
                    let chunk = if rem > 64 {
                        64i64
                    } else {
                        rem
                    };
                    v = work_steps(v, chunk);
                    rem -= chunk;
                    if rem > 0 {
                        rt::yield_now();
                    }
                }
                let _ = a.get().fetch_xor(v, atomics::MemoryOrder::Relaxed);
                w.done();
            };
        }
        wg.wait();
        let got = acc.get().load(atomics::MemoryOrder::Acquire);
        bench::black_box(got);
        let ok = if got == expected {
            SKEWED_TASKS
        } else {
            0i64
        };
        b.tally(SKEWED_TASKS, ok);
    }
}

@bench
/// Channel ping-pong: two coroutines bounce 4096 messages over bounded(1) channels.
pub fn sched_channel_pingpong(b: &mut bench::Bencher) {
    b.each(PINGPONG_ITERS * 2);
    b.unit("hop");
    while b.running() {
        let c1 = channel::Channel::<u64>::bounded(1);
        let c2 = channel::Channel::<u64>::bounded(1);
        let tx1 = c1.sender();
        let rx1 = c1.receiver();
        let tx2 = c2.sender();
        let rx2 = c2.receiver();
        let wg = sync::WaitGroup::new();
        wg.add(1);
        let w = wg.clone();
        launch || {
            for _ in 0..PINGPONG_ITERS {
                switch rx1.recv() {
                    Some(v) => {
                        let _ = tx2.send(v + 1);
                    },
                    None => {
                        break;
                    },
                }
            }
            w.done();
        };
        let mut cur: u64 = 0;
        for _ in 0..PINGPONG_ITERS {
            let _ = tx1.send(cur);
            cur = rx2.recv().unwrap_or(0);
        }
        wg.wait();
        bench::black_box(cur);
        let ok = if cur == PINGPONG_ITERS as u64 {
            PINGPONG_ITERS * 2
        } else {
            0i64
        };
        b.tally(PINGPONG_ITERS * 2, ok);
    }
}

@bench
/// MPMC channel contention: 4 producers and 4 consumers exchange 4096 items via bounded(64).
pub fn sched_channel_mpmc(b: &mut bench::Bencher) {
    let total = MPMC_PRODS * MPMC_PER_PROD;
    let expected = total as u64 * (total as u64 - 1) / 2;
    b.each(total);
    b.unit("msg");
    while b.running() {
        let ch = channel::Channel::<u64>::bounded(64);
        let wg = sync::WaitGroup::new();
        wg.add(MPMC_PRODS + MPMC_CONS);
        let sum = arc::Arc::<atomics::Atomic<u64>>::new(atomics::Atomic::<u64>::new(0));
        for p in 0..MPMC_PRODS {
            let tx = ch.sender();
            let w = wg.clone();
            let base = (p * MPMC_PER_PROD) as u64;
            launch || {
                for j in 0..MPMC_PER_PROD {
                    let _ = tx.send(base + j as u64);
                }
                w.done();
            };
        }
        for _ in 0..MPMC_CONS {
            let rx = ch.receiver();
            let w = wg.clone();
            let s = sum.clone();
            launch || {
                let mut local: u64 = 0;
                for _ in 0..MPMC_PER_PROD {
                    local = local.wrapping_add(rx.recv().unwrap_or(0));
                }
                let _ = s.get().fetch_add(local, atomics::MemoryOrder::Relaxed);
                w.done();
            };
        }
        wg.wait();
        let got = sum.get().load(atomics::MemoryOrder::Acquire);
        bench::black_box(got);
        let ok = if got == expected {
            total
        } else {
            0i64
        };
        b.tally(total, ok);
    }
}

@bench
/// Timer heap churn: 128 tasks arm and expire staggered short microsecond timers concurrently.
pub fn sched_timer_churn(b: &mut bench::Bencher) {
    b.each(TIMER_TASKS);
    b.unit("timer");
    b.set_rounds(20);
    while b.running() {
        let wg = sync::WaitGroup::new();
        wg.add(TIMER_TASKS);
        let done = arc::Arc::<atomics::Atomic<i64>>::new(atomics::Atomic::<i64>::new(0));
        for i in 0..TIMER_TASKS {
            let w = wg.clone();
            let d = done.clone();
            let us = (50 + i % 8 * 25) as u64;
            launch || {
                time::sleep(time::Duration::from_micros(us));
                let _ = d.get().fetch_add(1, atomics::MemoryOrder::Relaxed);
                w.done();
            };
        }
        wg.wait();
        let ok = done.get().load(atomics::MemoryOrder::Acquire);
        b.tally(TIMER_TASKS, ok);
    }
}

@bench
/// Cancellation storm: cancel 256 parked children simultaneously via TaskGroup and join cleanup.
pub fn sched_cancel_storm(b: &mut bench::Bencher) {
    b.each(CANCEL_TASKS);
    b.unit("task");
    while b.running() {
        let mut group = task::TaskGroup::new();
        let armed = arc::Arc::<atomics::Atomic<i64>>::new(atomics::Atomic::<i64>::new(0));
        for _ in 0..CANCEL_TASKS {
            let a = armed.clone();
            group.spawn(
                || {
                    let _ = a.get().fetch_add(1, atomics::MemoryOrder::Release);
                    time::sleep(time::Duration::from_secs(10));
                },
            );
        }
        while armed.get().load(atomics::MemoryOrder::Acquire) < CANCEL_TASKS {
            rt::yield_now();
        }
        group.cancel();
        let rep = group.join();
        let ok = (rep.completed + rep.cancelled) as i64;
        b.tally(CANCEL_TASKS, ok);
    }
}

// Recursive binary fork-join helper: splits down to `depth == 0`, accumulating into `acc`.
fn fork_join_node(depth: i32, seed: u64, acc: &arc::Arc<atomics::Atomic<u64>>, wg: &sync::WaitGroup) {
    if depth <= 0 {
        let v = mix64(seed);
        let _ = acc.get().fetch_xor(v, atomics::MemoryOrder::Relaxed);
        wg.done();
        return;
    }
    let a1 = acc.clone();
    let w1 = wg.clone();
    let d1 = depth - 1;
    let s1 = seed * 2 + 1;
    launch || {
        fork_join_node(d1, s1, &a1, &w1);
    };
    fork_join_node(depth - 1, seed * 2 + 2, acc, wg);
}

const fn fork_join_expected(depth: i32, seed: u64) u64 {
    if depth <= 0 {
        return mix64(seed);
    }
    return fork_join_expected(depth - 1, seed * 2 + 1) ^ fork_join_expected(depth - 1, seed * 2 + 2);
}

@bench
/// Deep nested fork-join: recursive binary tree of depth 10 (1024 leaves) launched in parallel.
pub fn sched_fork_join_nested(b: &mut bench::Bencher) {
    let leaves: i64 = 1i64 << FORK_DEPTH as u32;
    let expected = fork_join_expected(FORK_DEPTH, 1);
    b.each(leaves);
    b.unit("leaf");
    while b.running() {
        let wg = sync::WaitGroup::new();
        wg.add(leaves);
        let acc = arc::Arc::<atomics::Atomic<u64>>::new(atomics::Atomic::<u64>::new(0));
        fork_join_node(FORK_DEPTH, 1, &acc, &wg);
        wg.wait();
        let got = acc.get().load(atomics::MemoryOrder::Acquire);
        bench::black_box(got);
        let ok = if got == expected {
            leaves
        } else {
            0i64
        };
        b.tally(leaves, ok);
    }
}
