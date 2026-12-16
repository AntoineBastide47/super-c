// Bounded waits on runtime STATE, for the concurrency tests. A test that needs a task to be parked, a
// number of waiters to be queued, or a task to be gone waits for exactly that through the runtime's own
// snapshot; it never sleeps for a duration and hopes the scheduler got there first, because on a loaded
// runner it did not. Every wait is bounded (five seconds) and reports whether the state was reached, so a
// caller asserts on the result and a genuine hang fails with a name instead of stalling the job.

import sc_runtime;
import std::parallel::runtime as rt;
import std::parallel::arc as arc;
import std::parallel::atomics as atomics;
import std::parallel::platform as platform;

const BOUND_NS: u64 = 5000000000;

/// Short spin/yield followed by bounded backoff (50 us -> 200 us -> 1 ms) so fast state changes settle
/// without waiting a full 1 ms (or 15.6 ms Windows clock tick), while replay mode still yields the CPU.
pub fn poll_pause(spins: &mut u32) {
    let s = *spins;
    if s < 4 {
        *spins = s + 1;
        rt::yield_now();
        return;
    }
    if s < 12 {
        *spins = s + 1;
        rt::sleep_ns(50000);
        return;
    }
    if s < 20 {
        *spins = s + 1;
        rt::sleep_ns(200000);
        return;
    }
    rt::sleep_ns(1000000);
}

/// Whether the task `key` names is parked at a wait: its wait record is set and its park hand-off has
/// published `PH_PARKED`, so its waiter is registered, any paired lock is released, its timer is armed,
/// and `TaskInfo.masked` reflects `park_cancellable`.
fn parked(key: rt::TaskKey, rows: &mut Vector<rt::TaskInfo>) bool {
    rows.clear();
    rt::task_snapshot(rows);
    for i in 0..rows.len() {
        let r = rows.at(i);
        if r.key.slot == key.slot && r.key.gen == key.gen {
            return r.wait_kind != rt::WK_NONE && r.phase == rt::PH_PARKED;
        }
    }
    return false;
}

/// Wait until the task `key` names is parked at its wait.
pub fn wait_parked(key: rt::TaskKey) bool {
    let deadline = platform::now_ns() + BOUND_NS;
    let mut rows = Vector::<rt::TaskInfo>::new();
    let mut spins: u32 = 0;
    while !parked(key, &mut rows) {
        if platform::now_ns() > deadline {
            return false;
        }
        poll_pause(&mut spins);
    }
    return true;
}

/// Live tasks parked at a wait of kind `kind` (a `rt::WK_*` value): requires `PH_PARKED`, unlike
/// `rt::tasks_waiting`, which counts from `wait_note` for pool shutdown admission.
fn parked_waiting(kind: i32, rows: &mut Vector<rt::TaskInfo>) usize {
    rows.clear();
    rt::task_snapshot(rows);
    let mut n: usize = 0;
    for i in 0..rows.len() {
        let r = rows.at(i);
        if r.wait_kind == kind && r.phase == rt::PH_PARKED {
            n = n + 1;
        }
    }
    return n;
}

/// Wait until at least `want` live tasks are parked on `kind` (a `rt::WK_*` value).
pub fn wait_waiting(kind: i32, want: usize) bool {
    let deadline = platform::now_ns() + BOUND_NS;
    let mut rows = Vector::<rt::TaskInfo>::new();
    let mut spins: u32 = 0;
    while parked_waiting(kind, &mut rows) < want {
        if platform::now_ns() > deadline {
            return false;
        }
        poll_pause(&mut spins);
    }
    return true;
}

/// Whether no live task remains: a task that has signalled is not yet complete, and one that is complete
/// may not yet have retired, so a test that needs the task gone waits for this rather than for its signal.
fn live_tasks(rows: &mut Vector<rt::TaskInfo>) usize {
    rows.clear();
    rt::task_snapshot(rows);
    let mut n: usize = 0;
    for i in 0..rows.len() {
        if rows.at(i).state != rt::TS_COMPLETED {
            n = n + 1;
        }
    }
    return n;
}

/// Wait until the task `key` names has completed or retired.
pub fn wait_gone(key: rt::TaskKey) bool {
    let deadline = platform::now_ns() + BOUND_NS;
    let mut rows = Vector::<rt::TaskInfo>::new();
    let mut spins: u32 = 0;
    loop {
        rows.clear();
        rt::task_snapshot(&mut rows);
        let mut live = false;
        for i in 0..rows.len() {
            let r = rows.at(i);
            if r.key.slot == key.slot && r.key.gen == key.gen && r.state != rt::TS_COMPLETED {
                live = true;
            }
        }
        if !live {
            return true;
        }
        if platform::now_ns() > deadline {
            return false;
        }
        poll_pause(&mut spins);
    }
}

/// Wait until no live task remains.
pub fn wait_quiescent() bool {
    let deadline = platform::now_ns() + BOUND_NS;
    let mut rows = Vector::<rt::TaskInfo>::new();
    let mut spins: u32 = 0;
    while live_tasks(&mut rows) != 0 {
        if platform::now_ns() > deadline {
            return false;
        }
        poll_pause(&mut spins);
    }
    return true;
}

/// Wait until the idle task-block pool retains at most `bytes`: the finished tasks have handed their blocks
/// back and the pool released what is past its budget.
pub fn wait_pool_within(bytes: usize) bool {
    let deadline = platform::now_ns() + BOUND_NS;
    let mut spins: u32 = 0;
    while rt::pool_retained_bytes() > bytes {
        if platform::now_ns() > deadline {
            return false;
        }
        poll_pause(&mut spins);
    }
    return true;
}

/// Wait until a shared counter reaches `want`.
pub fn wait_count(c: &arc::Arc<atomics::Atomic<i64>>, want: i64) bool {
    let deadline = platform::now_ns() + BOUND_NS;
    let mut spins: u32 = 0;
    while c.get().load(atomics::MemoryOrder::Acquire) < want {
        if platform::now_ns() > deadline {
            return false;
        }
        poll_pause(&mut spins);
    }
    return true;
}

/// Whether a parked plain thread leaves a record `sc_rt_parked` counts. Windows parks through
/// `WaitOnAddress`, which keeps none and may also return with no wake.
@platform(!windows)
pub const fn parks_are_counted() bool {
    return true;
}

@platform(windows)
pub const fn parks_are_counted() bool {
    return false;
}

/// Wait until at least `want` plain threads are parked in the runtime's parking lot (a condvar or `select`
/// wait, a contended lock, a raw `sc_rt_park`), so a wake sent now finds each of them queued. True at once
/// where parks leave no record: there the wake still lands, on a thread that may not have slept yet.
pub fn wait_os_parked(want: usize) bool {
    if !parks_are_counted() {
        return true;
    }
    let deadline = platform::now_ns() + BOUND_NS;
    let mut spins: u32 = 0;
    while sc_runtime::sc_rt_parked() < want {
        if platform::now_ns() > deadline {
            return false;
        }
        poll_pause(&mut spins);
    }
    return true;
}
