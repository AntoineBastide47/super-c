// OS-thread ownership (std/parallel/thread): the result crosses the boundary exactly once, a dropped
// handle detaches, every substrate failure is fatal after releasing what it built, and repeated spawn and
// detach reach a steady state. The fatal paths run under `should_panic` with the substrate's failure hooks
// (`sc_runtime::sc_rt_fail_arm`); each test is a forked child, so an armed hook never outlives it.

import atomic;
import sc_runtime;
import std::parallel::thread as thread;
import std::parallel::runtime as rt;
import std::parallel::sync as sync;
import std::parallel::blocking as blocking;
import std::parallel::io as io;
import std::time as time;
import std::parallel::platform as platform;
import std::parallel::arc as arc;
import std::parallel::atomics as atomics;
import std::testing::bench_sys as sys;
import tests::concurrency::parallel_harness as ph;
import tests::cli_harness as cli;
import tests::harness as h;

// Exact-destruction counter: every `free` of a Tracked bumps it, so a test can prove one destruction.
static mut G_FREES: i64 = 0;

struct Tracked {
    pub n: i64,
}

extend Tracked as Free {
    pub fn free(self: &mut Tracked) {
        let _ = unsafe atomic::add_i64(&mut unsafe G_FREES, 1, 0);
    }
}

fn frees() i64 {
    return unsafe atomic::load_i64(&mut unsafe G_FREES, 1);
}

// Wait, bounded, until `frees()` reaches `want`.
fn wait_frees(want: i64) bool {
    let deadline = platform::now_ns() + 5000000000;
    while frees() < want {
        if platform::now_ns() > deadline {
            return false;
        }
        rt::sleep_ns(200000);
    }
    return true;
}

// Wait, bounded, until the thread behind `h` has finished.
fn wait_finished<T>(h: &thread::JoinHandle<T>) bool {
    let deadline = platform::now_ns() + 5000000000;
    while !h.is_finished() {
        if platform::now_ns() > deadline {
            return false;
        }
        rt::sleep_ns(200000);
    }
    return true;
}

// A gate a spawned thread waits at, bounded, until the test opens it.
static mut G_GATE: i64 = 0;

fn gate_wait() {
    let deadline = platform::now_ns() + 5000000000;
    while unsafe atomic::load_i64(&mut unsafe G_GATE, 1) == 0 && platform::now_ns() < deadline {
        rt::sleep_ns(200000);
    }
}

// --- the result crosses once -----------------------------------------------------------------------------

@test
fn join_after_completion_moves_the_value() {
    let h = thread::spawn(
        fn() Tracked {
            return Tracked { n: 7 };
        },
    );
    assert(wait_finished(&h), "the thread finishes before the join");
    let v = h.join();
    assert_eq(v.n, 7);
    assert_eq(frees(), 0); // moved, not destroyed
    let _ = v;
}

@test
fn join_before_completion_waits() {
    let gate = arc::Arc::<atomics::Atomic<i64>>::new(atomics::Atomic::<i64>::new(0));
    let started = arc::Arc::<atomics::Atomic<i64>>::new(atomics::Atomic::<i64>::new(0));
    let g1 = gate.clone();
    let s1 = started.clone();
    let h = thread::spawn(
        fn() Tracked {
            s1.get().store(1, atomics::MemoryOrder::Release);
            let _ = ph::wait_count(&g1, 1);
            return Tracked { n: 9 };
        },
    );
    assert(ph::wait_count(&started, 1), "the spawned thread is running");
    assert(!h.is_finished(), "the thread is still blocked at the gate before join");
    let g2 = gate.clone();
    let opener = thread::spawn(
        fn() i64 {
            rt::sleep_ns(2000000);
            g2.get().store(1, atomics::MemoryOrder::Release);
            return 0;
        },
    );
    let v = h.join();
    assert_eq(v.n, 9);
    assert_eq(frees(), 0);
    let _ = v;
    assert_eq(opener.join(), 0);
}

@test
fn value_destroyed_once_after_join() {
    {
        let h = thread::spawn(
            fn() Tracked {
                return Tracked { n: 1 };
            },
        );
        let v = h.join();
        assert_eq(v.n, 1);
    }
    assert_eq(frees(), 1);
}

@test
fn drop_before_completion_detaches_and_the_thread_frees() {
    {
        let _h = thread::spawn(
            fn() Tracked {
                gate_wait();
                return Tracked { n: 2 };
            },
        );
    }
    assert_eq(frees(), 0); // still running at the gate when the handle went
    unsafe atomic::store_i64(&mut unsafe G_GATE, 1, 2);
    assert(wait_frees(1), "the detached thread destroys its unclaimed result");
    rt::sleep_ns(10000000);
    assert_eq(frees(), 1);
}

@test
fn drop_after_completion_frees_here() {
    let h = thread::spawn(
        fn() Tracked {
            return Tracked { n: 3 };
        },
    );
    assert(wait_finished(&h), "the thread finishes");
    assert_eq(frees(), 0); // the thread finished but the handle still owns the value
    {
        let _h = h;
    }
    assert_eq(frees(), 1);
}

@test
fn zero_sized_result() {
    let h = thread::spawn(|| {});
    h.join();
    {
        // Detached: the thread reports through the counter, and the test waits for it so the exit
        // leak check sees a finished thread rather than one still holding its payload.
        let _d = thread::spawn(
            || {
                let _ = unsafe atomic::add_i64(&mut unsafe G_FREES, 1, 0);
            },
        );
    }
    assert(wait_frees(1), "the detached zero-sized thread finishes");
}

// --- failures are fatal, after release ------------------------------------------------------------------

// A program whose first armed operation fails spawns a thread over an owning capture: the spawn releases
// the capture, then the process ends with its panic. A child process, so the panic's text is checked. Its
// argument count picks the failure: none for the thread's creation, one for its handle's allocation.
const SPAWN_FAILURE: str = M"(import sc_runtime;
import std::parallel::thread as thread;
struct T { pub n: i32 }
extend T as Free {
    pub fn free(self: &mut T) { eprintln("released"); }
}
fn main(args: Vector<str>) i32 {
    let t = T { n: 4 };
    let fail = if args.len() == 1 { sc_runtime::FAIL_THREAD_CREATE } else { sc_runtime::FAIL_ALLOC };
    unsafe sc_runtime::sc_rt_fail_arm(fail, 1);
    let _h = thread::spawn(|| t.n);
    return 0;
}
)";

@test
fn spawn_fails_when_the_os_refuses_a_thread_or_the_handle_cannot_be_allocated() {
    if h::simd_lane() || cli::on_wasm() {
        return; // WASI has no threads: a spawn there ends the process at once
    }
    let b = h::diff_build(SPAWN_FAILURE, []);
    assert(b.built, b.diag.as_str());
    for args in ["", "alloc"] {
        let r = h::diff_run(&b, args);
        let out = r.err.as_str();
        let rel = out.find("released");
        let pan = out.find("panic: thread::spawn: the OS cannot create a thread");
        if r.exit == 0 || rel < 0 || pan < rel {
            eprintln("'{}': exit {}: {}{}", args, r.exit, r.out.as_str(), out);
        }
        assert(r.exit != 0 && rel >= 0 && pan > rel, "the capture is released, then the spawn panics");
    }
}

@test(should_panic)
fn join_failure_is_fatal() {
    let h = thread::spawn(
        fn() i32 {
            return 1;
        },
    );
    unsafe sc_runtime::sc_rt_fail_arm(sc_runtime::FAIL_THREAD_JOIN, 1);
    let _ = h.join();
}

@test(should_panic)
fn detach_failure_is_fatal() {
    let h = thread::spawn(
        fn() i32 {
            return 1;
        },
    );
    unsafe sc_runtime::sc_rt_fail_arm(sc_runtime::FAIL_THREAD_DETACH, 1);
    let _h = h;
}

fn deep_frames(n: i64) i64 {
    let mut pad = Array::<i64, 512>::new(); // 4 KiB per frame
    pad[0] = n;
    // Publish the frame's address: a C compiler that sees `Array::new` (a pack or unity unit) would
    // otherwise drop the unread array, and 100k 48-byte frames fit in a thread's 8 MiB stack.
    unsafe sys::sc_bs_sink((pad.as_ptr() as usize) as u64);
    if n <= 0 {
        return pad[0];
    }
    return deep_frames(n - 1) + pad[0];
}

// A spawned thread that runs out of stack ends the process through the overflow report, which the
// runner counts as a panic, never as a bare fault.
@test(should_panic)
fn thread_stack_overflow_ends_as_a_panic() {
    let depth = 100000 + platform::ncpu() as i64; // 400 MiB of frames, and not const-foldable
    let h = thread::spawn(
        fn() i64 {
            return deep_frames(depth);
        },
    );
    let _ = h.join();
}

// A blocking-pool thread runs the call's code on its own stack, armed the same way.
@test(should_panic)
fn blocking_call_stack_overflow_ends_as_a_panic() {
    let depth = 100000 + platform::ncpu() as i64;
    let _ = blocking::call(
        fn() i64 {
            return deep_frames(depth);
        },
    );
}

@test(should_panic)
fn task_stack_map_failure_is_fatal() {
    unsafe sc_runtime::sc_rt_fail_arm(sc_runtime::FAIL_STACK_MAP, 1);
    launch || {};
}

@test(should_panic)
fn task_stack_guard_failure_is_fatal() {
    unsafe sc_runtime::sc_rt_fail_arm(sc_runtime::FAIL_STACK_GUARD, 1);
    launch || {};
}

@test(should_panic)
fn task_stack_release_failure_is_fatal() {
    let wg = sync::WaitGroup::new();
    wg.add(1);
    let w = wg.clone();
    launch || {
        w.done();
    };
    if !wg.wait_timeout(time::Duration::from_secs(5)) {
        return;
    }
    unsafe sc_runtime::sc_rt_fail_arm(sc_runtime::FAIL_STACK_RELEASE, 1);
    rt::shutdown(); // drains the pool: the first stack release fails
}

@test(should_panic)
fn scheduler_without_any_worker_is_fatal() {
    rt::set_worker_count(1);
    unsafe sc_runtime::sc_rt_fail_arm(sc_runtime::FAIL_THREAD_CREATE, 1);
    launch || {};
}

@test(should_panic)
fn worker_handle_allocation_failure_is_fatal() {
    rt::set_worker_count(1);
    // The timer lock and futex parkers live inline (no heap allocation), so the first substrate allocation
    // of a one-worker start-up is the worker's thread handle. Failing it leaves zero workers, which is fatal.
    unsafe sc_runtime::sc_rt_fail_arm(sc_runtime::FAIL_ALLOC, 1);
    let wg = sync::WaitGroup::new();
    wg.add(1);
    let w = wg.clone();
    launch || {
        w.done();
    };
    let _ = wg.wait_timeout(time::Duration::from_millis(500));
}

// Failing the second worker's thread-handle allocation leaves the first worker running cleanly.
@test
fn second_worker_handle_allocation_failure_keeps_first_worker() {
    rt::set_worker_count(2);
    unsafe sc_runtime::sc_rt_fail_arm(sc_runtime::FAIL_ALLOC, 2);
    let wg = sync::WaitGroup::new();
    wg.add(20);
    for _i in 0..20 {
        let w = wg.clone();
        launch || {
            w.done();
        };
    }
    assert(wg.wait_timeout(time::Duration::from_secs(5)), "the surviving worker should drain the tasks");
    rt::shutdown();
}

// A worker the OS refuses after others started: the pool runs on with the workers it has.
@test
fn scheduler_keeps_the_workers_it_started() {
    rt::set_worker_count(3);
    unsafe sc_runtime::sc_rt_fail_arm(sc_runtime::FAIL_THREAD_CREATE, 2);
    let wg = sync::WaitGroup::new();
    wg.add(50);
    for _i in 0..50 {
        let w = wg.clone();
        launch || {
            w.done();
        };
    }
    wg.wait();
    assert_eq(rt::worker_count(), 1usize); // the live count (creation stops at the refused second worker), not the three asked for
    rt::shutdown();
}

@test(should_panic)
fn blocking_pool_lock_allocation_failure_is_fatal() {
    // The scheduler's allocations come first (it starts on the first launch); arm after it is up.
    rt::set_worker_count(1);
    let wg = sync::WaitGroup::new();
    wg.add(1);
    let w = wg.clone();
    launch || {
        w.done();
    };
    if !wg.wait_timeout(time::Duration::from_secs(5)) {
        return;
    }
    unsafe sc_runtime::sc_rt_fail_arm(sc_runtime::FAIL_ALLOC, 1);
    let _ = blocking::call(
        fn() i32 {
            return 1;
        },
    );
}

@test(should_panic)
fn blocking_pool_without_any_thread_is_fatal() {
    unsafe sc_runtime::sc_rt_fail_arm(sc_runtime::FAIL_THREAD_CREATE, 1);
    let _ = blocking::call(
        fn() i32 {
            return 1;
        },
    );
}

@platform(macos | linux)
@test(should_panic)
fn reactor_thread_failure_is_fatal() {
    unsafe sc_runtime::sc_rt_fail_arm(sc_runtime::FAIL_THREAD_CREATE, 1);
    let _ = io::ensure_reactor();
}

// --- steady state -----------------------------------------------------------------------------------------

// Detached threads a steady-state loop keeps in flight at most: each spawn first waits until the thread
// this many spawns back has destroyed its result.
const IN_FLIGHT: i64 = 48;

// Two hundred detached and two hundred joined threads: every cell, payload and handle block comes back
// (the suite's leak gate checks the child at exit), the task stacks are untouched, and the resident set
// does not keep growing.
@test
fn repeated_spawn_and_detach_reach_a_steady_state() {
    let stk0 = platform::stack_bytes();
    let rss0 = unsafe sys::sc_bs_rss_now();
    for i in 0..200 {
        // Bound the threads alive at once: an unbounded burst runs the process to many threads.
        assert(wait_frees(i as i64 - IN_FLIGHT), "an earlier detached thread destroyed its result");
        let _h = thread::spawn(
            fn() Tracked {
                return Tracked { n: 5 };
            },
        );
    }
    assert(wait_frees(200), "every detached thread destroyed its result");
    let rss1 = unsafe sys::sc_bs_rss_now();
    for i in 0..200 {
        let h = thread::spawn(
            fn() i64 {
                return i;
            },
        );
        assert_eq(h.join(), i);
    }
    let rss2 = unsafe sys::sc_bs_rss_now();
    assert_eq(platform::stack_bytes(), stk0);
    if rss0 >= 0 {
        // Thread stacks the OS caches after exit are bounded; unreleased cells or handles would not be.
        assert(rss2 - rss1 < 8 * 1048576, "the second wave of threads does not grow the resident set");
    }
    assert_eq(frees(), 200);
}

// --- the compile-time rule -------------------------------------------------------------------------------

// A closure that captures nothing is Send, so the old bound let it return a raw pointer built inside it:
// a non-Send value crossing back over the thread boundary. `T: Send` closes that.
@test
fn spawn_rejects_a_non_send_result() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import std::parallel::thread as thread;
fn main() i32 {
    let h = thread::spawn(fn() *mut i32 {
        let mut x: i32 = 5;
        return &mut x as *mut i32;
    });
    let _ = h.join();
    return 0;
}
)",
    );
    let r = p.compile("main.spc");
    assert(r.exit != 0, "returning a raw pointer from a spawned thread is rejected");
    assert(r.out_has("Send"), "the rejection cites the Send bound");
}
