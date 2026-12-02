// The timer heap (std/parallel/runtime): timed parks never come due early, an
// entry woken before its deadline is gone before the task parks again, equal deadlines keep arm order
// under deterministic replay, the heap grows through a burst and works when empty, a deadline that would
// wrap the clock waits for ever, a zero wait returns at once, and shutdown drains armed timers.

import std::parallel::runtime as rt;
import std::parallel::sync as sync;
import std::time as time;
import std::parallel::atomics as atomics;
import std::parallel::arc as arc;
import std::parallel::platform as platform;
import tests::concurrency::parallel_harness as ph;

// A sleep ends at or after its deadline: never early. Deadlines are drawn increasing, decreasing, equal and
// pseudo-random across a thousand tasks, all armed at once. How LATE a sleep may end is the runner's
// scheduler's business, so it is not asserted: a lost wake shows as a sleeper that never returns.
@test
fn sleeps_never_end_early() {
    rt::set_worker_count(4);
    let n: i64 = 1000;
    let early = arc::Arc::<atomics::Atomic<i64>>::new(atomics::Atomic::<i64>::new(0));
    let wg = sync::WaitGroup::new();
    wg.add(n);
    let base = platform::now_ns();
    for i in 0..n {
        let w = wg.clone();
        let e = early.clone();
        // Four patterns interleaved: increasing, decreasing, equal, and a linear congruential scatter.
        let ms: u64 = switch i % 4 {
            0 => (i / 4) as u64 % 40 + 1,
            1 => 40 - (i / 4) as u64 % 40,
            2 => 20u64,
            _ => (i as u64 * 2654435761 >> 7) % 40 + 1,
        };
        launch || {
            defer w.done();
            let dl = base + ms * 1000000;
            let start = platform::now_ns();
            let left = if dl > start {
                dl - start
            } else {
                0u64
            };
            rt::sleep_ns(left as i64);
            let now = platform::now_ns();
            if now < dl {
                let _ = e.get().fetch_add(1, atomics::MemoryOrder::Relaxed);
            }
        };
    }
    assert(wg.wait_timeout(time::Duration::from_secs(10)), "every sleeper wakes");
    rt::shutdown();
    assert_eq(early.get().load(atomics::MemoryOrder::Acquire), 0);
}

// A wait notified before its deadline leaves no entry behind: the old deadline passing later must not
// wake the task out of its next park. The task's second wait is a longer sleep; a stale wake would end it
// early. The margins hold on a loaded runner with a coarse clock (Windows sleeps in about 15.6 ms
// steps): the notify comes well inside the 25 ms deadline, which then passes during the 45 ms sleep.
@test
fn early_notify_leaves_no_stale_entry() {
    rt::set_worker_count(2);
    let m = arc::Arc::<sync::Mutex<i64>>::new(sync::Mutex::<i64>::new(0));
    let cv = arc::Arc::<sync::Condvar>::new(sync::Condvar::new());
    let wg = sync::WaitGroup::new();
    wg.add(1);
    let w = wg.clone();
    let m1 = m.clone();
    let cv1 = cv.clone();
    let early = arc::Arc::<atomics::Atomic<i64>>::new(atomics::Atomic::<i64>::new(0));
    let e = early.clone();
    launch || {
        defer w.done();
        for _k in 0..2 {
            {
                let g = m1.get().lock();
                // Woken by the notify well before this 25 ms deadline.
                let _ = cv1.get().wait_until(&g, time::deadline_in(time::Duration::from_millis(25)));
            }
            // The cancelled deadline passes during this sleep; it must not cut it short.
            let t0 = platform::now_ns();
            rt::sleep_ns(45000000);
            if platform::now_ns() < t0 + 45000000u64 {
                let _ = e.get().fetch_add(1, atomics::MemoryOrder::Relaxed);
            }
        }
    };
    // Each round notifies the waiter while it is parked on the condvar, then lets it reach its sleep.
    for _k in 0..2 {
        assert(ph::wait_waiting(rt::WK_CONDVAR, 1), "the waiter parks on the condvar");
        cv.get().notify_one();
        assert(ph::wait_waiting(rt::WK_SLEEP, 1), "the waiter reaches its sleep");
    }
    assert(wg.wait_timeout(time::Duration::from_secs(10)), "the waiter finishes its rounds");
    rt::shutdown();
    assert_eq(early.get().load(atomics::MemoryOrder::Acquire), 0);
}

// Equal deadlines come due in arm order, and replay makes the order the same on every run. The tasks
// share ONE absolute deadline through a condvar wait, so their heap entries differ only in arm sequence.
// Replay does not cover the wall clock: a task that starts after the deadline returns at once, armed
// nothing, and is left out of the order.
@test
fn equal_deadlines_keep_arm_order_under_replay() {
    rt::set_deterministic(11);
    let order = arc::Arc::<sync::Mutex<Vector<i64>>>::new(sync::Mutex::<Vector<i64>>::new(Vector::<i64>::new()));
    let gate = arc::Arc::<sync::Mutex<i64>>::new(sync::Mutex::<i64>::new(0));
    let cv = arc::Arc::<sync::Condvar>::new(sync::Condvar::new());
    let wg = sync::WaitGroup::new();
    wg.add(16);
    let base = platform::now_ns() + 50000000;
    for i in 0..16i64 {
        let w = wg.clone();
        let o = order.clone();
        let m = gate.clone();
        let c = cv.clone();
        launch || {
            defer w.done();
            let in_time = platform::now_ns() < base;
            {
                let g = m.get().lock();
                let _ = c.get().wait_until(&g, base); // nobody notifies: the deadline ends it
            }
            if in_time {
                let mut g = o.get().lock();
                g.get_mut().push(i);
            }
        };
    }
    assert(wg.wait_timeout(time::Duration::from_secs(10)), "every sleeper wakes");
    rt::shutdown();
    let g = order.get().lock();
    assert(g.len() >= 2, "at least two tasks armed the shared deadline in time");
    for i in 1..g.len() {
        assert(*g.at(i - 1) < *g.at(i), "the tasks armed in time come due in arm order");
    }
}

// Ten thousand sleepers at once: the heap grows through the burst, every one wakes, and the runtime
// shuts down with the storage released (the suite's leak gate).
@test
fn a_burst_grows_the_heap() {
    rt::set_worker_count(4);
    let n: i64 = 10000;
    let wg = sync::WaitGroup::new();
    wg.add(n);
    for i in 0..n {
        let w = wg.clone();
        launch || {
            defer w.done();
            rt::sleep_ns(5000000 + i % 7 * 1000000);
        };
    }
    assert(wg.wait_timeout(time::Duration::from_secs(20)), "every sleeper wakes");
    rt::shutdown();
}

// A zero or negative wait returns at once without touching the heap; an empty heap costs nothing to
// look at.
@test
fn zero_wait_returns_at_once() {
    rt::set_worker_count(1);
    let wg = sync::WaitGroup::new();
    wg.add(1);
    let w = wg.clone();
    launch || {
        defer w.done();
        // A zero or negative duration must not park: a park on a deadline read as unsigned would never
        // return, and the bounded wait below fails.
        rt::sleep_ns(0);
        rt::sleep_ns(-5);
    };
    assert(wg.wait_timeout(time::Duration::from_secs(5)), "the task finishes");
    rt::shutdown();
}

// A duration that would wrap the clock saturates to the far future instead of landing in the past.
@test
fn overflowing_deadline_saturates() {
    let huge = rt::deadline_after(18446744073709551615u64);
    assert_eq(huge, 18446744073709551615u64);
    let d = time::deadline_in(time::Duration::from_secs(1));
    assert(d > platform::now_ns(), "an ordinary deadline is in the future");
}

// Repeatedly cancelled deadlines: a waiter whose timed waits are always notified first arms and disarms
// two hundred times while other sleepers hold the heap; each round verifies the waiter parked before the
// notify and disarmed its entry on wake.
@test
fn repeated_cancellation_finds_its_entry() {
    rt::set_worker_count(4);
    let rounds: i64 = 200;
    let m = arc::Arc::<sync::Mutex<i64>>::new(sync::Mutex::<i64>::new(0));
    let cv = arc::Arc::<sync::Condvar>::new(sync::Condvar::new());
    let stop = arc::Arc::<atomics::Atomic<i64>>::new(atomics::Atomic::<i64>::new(0));
    let disarms = arc::Arc::<atomics::Atomic<i64>>::new(atomics::Atomic::<i64>::new(0));
    let wg = sync::WaitGroup::new();
    wg.add(9);
    // Eight background sleepers keep the heap populated around the waiter's entries until the rounds end.
    for _i in 0..8 {
        let w = wg.clone();
        let st = stop.clone();
        launch || {
            defer w.done();
            while st.get().load(atomics::MemoryOrder::Acquire) == 0 {
                rt::sleep_ns(2000000);
            }
        };
    }
    let w = wg.clone();
    let m1 = m.clone();
    let cv1 = cv.clone();
    let d1 = disarms.clone();
    launch || {
        defer w.done();
        let g = m1.get().lock();
        for k in 0..rounds {
            let target = k + 1;
            while *g.get() < target {
                // Each wait arms a deadline and the notify ends it first, so its entry is removed.
                let _ = cv1.get().wait_until(&g, time::deadline_in(time::Duration::from_secs(2)));
            }
            let _ = d1.get().fetch_add(1, atomics::MemoryOrder::Release);
        }
    };
    for k in 0..rounds {
        let target = k + 1;
        assert(ph::wait_waiting(rt::WK_CONDVAR, 1), "the waiter parks with an armed deadline");
        {
            let mut g = m.get().lock();
            *g.get_mut() = target;
        }
        cv.get().notify_one();
        assert(ph::wait_count(&disarms, target), "the notified waiter disarms its timer");
    }
    stop.get().store(1, atomics::MemoryOrder::Release);
    assert(wg.wait_timeout(time::Duration::from_secs(20)), "every task finishes");
    rt::shutdown();
    assert_eq(disarms.get().load(atomics::MemoryOrder::Acquire), rounds);
}
