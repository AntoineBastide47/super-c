// CLI tests for concurrency, scheduler, runtime, and async I/O.
import tests::cli_harness as cli;

@test
fn inline_for_and_parallel_for() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import std::parallel::atomics as atom;
import std::parallel::runtime as rt;
fn sum_upto<const N: usize>() usize {
  let mut t: usize = 0;
  inline for i in 0..N { t += i; }
  return t;
}
struct Pt { pub x: i32, pub y: u8, }
fn field_names<T>() usize {
  let ti = Reflect::type_info::<T>();
  let mut seen: usize = 0;
  inline for i in 0..Reflect::type_info::<T>().fields.len {
    print("field {}\n", ti.fields.get(i).name);
    seen += 1;
  }
  return seen;
}
fn main() i32 {
  let mut s = 0;
  inline for i in 0..4 { s += i; }
  if s != 6 { return 1; }
  if sum_upto::<10>() != 45 { return 3; }
  if field_names::<Pt>() != 2 { return 4; }
  if field_names::<i64>() != 0 { return 5; }
  let sum = atom::Atomic::<i64>::new(0);
  let sp = &sum;
  parallel for i in 0..100 {
    let _ = sp.fetch_add(i as i64, atom::MemoryOrder::Relaxed);
  }
  if sum.load(atom::MemoryOrder::SeqCst) != 4950 { return 2; }
  print("ok\n");
  rt::shutdown();
  return 0;
}
)",
    );
    // Check inline-for C unrolling on a tiny unit without pulling std::parallel into --emit-c.
    p.mkfile(
        "unroll.spc",
        "fn main() i32 {\n  let mut s = 0;\n  inline for i in 0..4 { s += i; }\n  return s - 6;\n}\n",
    );
    let r = p.compile("unroll.spc");
    assert(r.ok());
    assert(p.gen_has("unroll.c", "(s, 2LL);"), "the inline for physically unrolled");
    assert(!p.gen_has("unroll.c", "__sc_inline_for"), "constant bounds folded");
    let cc = p.native_build("", "main.spc");
    assert(cc.ok());
    let rr = p.run_bin_env("");
    assert(rr.ok());
    assert(rr.out_shows("ok"), "the parallel for summed through the atomic");
    assert(rr.out_shows("field y"), "a generic body unrolled over type_info fields");
}

// OS threads (std/parallel): an owning closure (a moved-in String) returns its value through the
// JoinHandle, and four threads share one Atomic<i64> through an Arc: the Send-safe way, and race on
// fetch_add, so the total is exact. Leak-checked, so the String, the Arc block and every payload/slot are
// accounted for.
@test
fn threads_and_atomics() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import std::parallel::thread as thread;
import std::parallel::atomics as atom;
import std::parallel::arc as arc;

fn main() i32 {
    let msg = String::from_str("payload");
    let owned = thread::spawn(fn() usize { return msg.len(); });

    let counter = arc::Arc::<atom::Atomic<i64>>::new(atom::Atomic::<i64>::new(0));
    let mut handles = Vector::<thread::JoinHandle<i32>>::new();
    for _t in 0..4 {
        let c = counter.clone();
        handles.push(thread::spawn(fn() i32 {
            for _i in 0..1000 {
                let _ = c.get().fetch_add(1, atom::MemoryOrder::Relaxed);
            }
            return 0;
        }));
    }
    while handles.len() > 0 {
        let _ = handles.pop().unwrap().join();
    }

    let n = owned.join();
    let total = counter.get().load(atom::MemoryOrder::SeqCst);
    return (n as i32 - 7) + (total - 4000) as i32;
}
)",
    );
    let r = p.native_build("", "main.spc");
    assert(r.ok());
    let run = p.run_bin_env("SC_LEAK_CHECK=fatal ");
    assert(run.ok());
}

// Spawn requires F: Send, and a raw pointer is not Send (nor is a closure that captures one), so sending a
// stack borrow to another thread is rejected at compile time: the single-threaded escape hatch is closed.
@test
fn thread_send_rejects_raw_pointer() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import std::parallel::thread as thread;
fn main() i32 {
    let mut x: i32 = 5;
    let ptr = &mut x as *mut i32;
    let h = thread::spawn(fn() i32 { return unsafe { ptr[0] }; });
    return h.join();
}
)",
    );
    let r = p.compile("main.spc");
    assert(r.exit != 0, "capturing a raw pointer into a spawned thread is rejected");
    assert(r.out_has("Send"), "the rejection cites the Send bound");
}

// A detached task may outlive the call that launched it, so it may not borrow the launcher's frame: the
// escape rule of the design. `Send` does not catch this (a `&T` IS Send when `T` is Sync), so `launch` and
// `thread::spawn` require `F: 'static`, and that bound looks THROUGH the closure at its captures, which its
// type erases. Both spellings of a borrowed capture are rejected: an explicit `&local`, and a mutated
// capture (which the capture analysis turns into an implicit `&mut` into the launcher's frame).
@test
fn launch_rejects_borrowed_capture() {
    // The programs import std::parallel, which the in-process compile does not load: a build.
    let mut b = cli::Batch::new("", "");
    b.add(
        "launching a closure that captures a borrow is rejected, citing the 'static bound",
        M"(import std::parallel::runtime as rt;
import std::parallel::atomics as atom;

fn main() i32 {
    let counter = atom::Atomic::<i64>::new(0);
    let cp = &counter;
    launch fn() {
        let _ = cp.fetch_add(1, atom::MemoryOrder::Relaxed);
    };
    rt::shutdown();
    return 0;
}
)",
        "'static",
    );
    b.add(
        "spawning a closure that mutates a capture is rejected, naming the mutated capture",
        M"(import std::parallel::thread as thread;

fn main() i32 {
    let mut total: i64 = 0;
    let h = thread::spawn(fn() i64 {
        total = total + 1; // a mutated capture is an implicit `&mut` into this frame
        return total;
    });
    return h.join() as i32;
}
)",
        "or mutates a capture, which captures `&mut`",
    );
    let p = cli::proj_new();
    p.expect_batch(b);
}

// Preemption: the scheduler is cooperative, so a task that never blocks would own its worker
// forever. Codegen emits a `__sc_spc` countdown at every loop backedge, but ONLY in a program that uses the
// coroutine runtime, and the scheduler installs a hook that yields when the worker has other work queued.
// Proven here with one worker and a task that spins on a flag only a SECOND task can set: without
// preemption the first task never yields, the second never runs, and the flag never flips.
@test
fn preemption_yields_a_spinning_task() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import std::parallel::runtime as rt;
import std::parallel::sync as sync;
import std::parallel::arc as arc;
import std::parallel::atomics as atom;
import std::time as time;

fn main() i32 {
    rt::set_worker_count(1);
    let flag = arc::Arc::<atom::Atomic<i64>>::new(atom::Atomic::<i64>::new(0));
    let wg = sync::WaitGroup::new();
    wg.add(2);
    let fa = flag.clone();
    let wa = wg.clone();
    launch fn() {
        // A pure compute loop: it blocks on nothing, so only a safepoint can take the worker back.
        let mut spins: i64 = 0;
        while fa.get().load(atom::MemoryOrder::Relaxed) == 0 {
            spins = spins + 1;
        }
        wa.done();
    };
    let fb = flag.clone();
    let wb = wg.clone();
    launch fn() {
        fb.get().store(1, atom::MemoryOrder::Relaxed);
        wb.done();
    };
    let ok = wg.wait_timeout(time::Duration::from_secs(30));
    rt::shutdown();
    if !ok {
        return 1;
    }
    return 0;
}
)",
    );
    let r = p.compile("main.spc");
    assert(r.ok());
    assert(
        p.gen_has("main.c", "if (__builtin_expect(--__sc_spc == 0, 0)) __sc_spc = __sc_preempt_check();"),
        "a loop in a program that never cancels gets the plain safepoint",
    );
    assert(!p.gen_has("main.c", "__sc_cancel_tick"), "no cancellation tick without a cancellation requester");
    assert(p.gen_has("main.c", "int32_t __sc_spc = "), "the function-local preemption tick is declared");
    // The substrate's spin, park and signal-handler loops hold locks a preemption must not cross.
    assert(!p.gen_has("sc_runtime.c", "__sc_spc"), "the runtime substrate never ticks");
    let cc = p.native_build("", "main.spc");
    assert(cc.ok());
    let run = p.run_bin_env("SC_LEAK_CHECK=fatal ");
    assert(run.ok());

    // ... and a program that never launches pays nothing: no safepoint is emitted at all.
    let q = cli::proj_new();
    q.mkfile(
        "main.spc",
        M"(fn main() i32 {
    let mut t: i64 = 0;
    for i in 0..10 {
        t = t + i as i64;
    }
    return (t - 45) as i32;
}
)",
    );
    let r2 = q.compile("main.spc");
    assert(r2.ok());
    assert(!q.gen_has("main.c", "__sc_spc"), "a program that never launches gets no safepoints");
}

// The coroutine-reachability scan pins every call inside a launched body to a declaration; a call to a
// fn value it cannot trace reaches every fn value of the program. An explicit `x.free()` on a value
// whose destructor is synthesized resolves to no declaration: it is a drop, not a fn-value call.
@test
fn explicit_drop_in_a_task_keeps_safepoints_scoped() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import std::parallel::runtime as rt;
import std::parallel::sync as sync;

struct Bag {
    pub items: Vector<i64>,
}

fn main() i32 {
    rt::set_worker_count(1);
    let wg = sync::WaitGroup::new();
    wg.add(1);
    let wa = wg.clone();
    launch fn() {
        let mut bag = Bag { items: Vector::<i64>::new() };
        bag.items.push(1);
        bag.free();
        wa.done();
    };
    wg.wait();
    rt::shutdown();
    let mut t: i64 = 0;
    for i in 0..10 {
        t = t + i as i64;
    }
    return (t - 45) as i32;
}
)",
    );
    let r = p.compile("main.spc");
    assert(r.ok());
    assert(!p.gen_has("main.c", "__sc_spc"), "a loop outside every launched body gets no safepoint");
    let cc = p.native_build("", "main.spc");
    assert(cc.ok());
    let run = p.run_bin_env("SC_LEAK_CHECK=fatal ");
    assert(run.ok());
}

// A user module whose name merely begins with `std` is user code, not std: its loops reached from a
// launched body get their safepoints.
@test
fn std_prefixed_user_module_keeps_safepoints() {
    let p = cli::proj_new();
    p.mkfile(
        "stdx.spc",
        M"(pub fn spin(n: i64) i64 {
    let mut t: i64 = 0;
    for i in 0..n {
        t = t + i;
    }
    return t;
}
)",
    );
    p.mkfile(
        "main.spc",
        M"(import std::parallel::runtime as rt;
import std::parallel::sync as sync;
import stdx;

fn main() i32 {
    rt::set_worker_count(1);
    let wg = sync::WaitGroup::new();
    wg.add(1);
    let wa = wg.clone();
    launch fn() {
        let _ = stdx::spin(10);
        wa.done();
    };
    wg.wait();
    rt::shutdown();
    return 0;
}
)",
    );
    let r = p.compile("main.spc");
    assert(r.ok());
    assert(p.gen_has("stdx.c", "__sc_spc"), "a launched body's loop in a std-prefixed user module is marked");
}

// Build `src` as main.spc and run it under the leak gate. The programs below run a task that never
// All seven preemption-reachability entry paths in one compiled binary (dispatched by CASE=0..6 so each
// runs with a fresh single-worker runtime): TaskGroup::spawn spin, TaskGroup::cancel compute loop,
// std callback by fn name, bound-dispatched Iterator::next, std loop driving a loop-free user iterator,
// user Free::free called by container clear, and a value-position loop.
@test
fn preemption_reachability_cases() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import stdlib;
import std::iter as iter;
import std::parallel::runtime as rt;
import std::parallel::sync as sync;
import std::parallel::task as task;
import std::parallel::arc as arc;
import std::parallel::atomics as atom;
import std::time as time;

static mut G_FLAG: *const atom::Atomic<i64> = null;

fn raised() bool {
    return unsafe (*G_FLAG).load(atom::MemoryOrder::Relaxed) != 0;
}

fn body_cb(x: &i32) {
    let _ = x;
    while !raised() {}
}

struct SlowBound {
    pub n: i32,
}

extend SlowBound as Iterator<i32> {
    pub fn next(self: &mut SlowBound) Option<i32> {
        if self.n == 0 {
            return Option::<i32>::None;
        }
        self.n = self.n - 1;
        while !raised() {}
        return Option::<i32>::Some(self.n);
    }
}

struct SlowStd {
    pub n: i32,
}

extend SlowStd as Iterator<i32> {
    pub fn next(self: &mut SlowStd) Option<i32> {
        if raised() {
            return Option::<i32>::None;
        }
        self.n = self.n + 1;
        return Option::<i32>::Some(self.n);
    }
}

struct SpinDrop {
    pub k: i32,
}

extend SpinDrop as Free {
    pub fn free(self: &mut SpinDrop) {
        let _ = self.k;
        while !raised() {}
    }
}

fn ignore_i32(_x: i32) {}

fn main() i32 {
    let c = unsafe stdlib::atoi(stdlib::getenv("CASE"));
    rt::set_worker_count(1);
    let flag = arc::Arc::<atom::Atomic<i64>>::new(atom::Atomic::<i64>::new(0));
    unsafe G_FLAG = flag.get() as *const atom::Atomic<i64>;

    if c == 0 {
        let wg = sync::WaitGroup::new();
        wg.add(2);
        let wa = wg.clone();
        let wb = wg.clone();
        let mut g = task::TaskGroup::new();
        g.spawn(fn() {
            while !raised() {}
            wa.done();
        });
        let fb = flag.clone();
        g.spawn(fn() {
            fb.get().store(1, atom::MemoryOrder::Relaxed);
            wb.done();
        });
        if !wg.wait_timeout(time::Duration::from_secs(30)) {
            unsafe stdlib::exit(1);
        }
        let r = g.join();
        rt::shutdown();
        return r.completed as i32 - 2;
    }
    if c == 1 {
        let wg = sync::WaitGroup::new();
        wg.add(1);
        let wa = wg.clone();
        let mut g = task::TaskGroup::new();
        g.spawn(fn() {
            defer wa.done();
            let mut x: u64 = 88172645463325252;
            loop {
                x = x ^ x << 13;
                x = x ^ x >> 7;
                x = x ^ x << 17;
                if x == 0 {
                    break;
                }
            }
        });
        g.cancel();
        if !wg.wait_timeout(time::Duration::from_secs(30)) {
            unsafe stdlib::exit(1);
        }
        let r = g.join();
        rt::shutdown();
        return r.cancelled as i32 - 1;
    }

    let wg = sync::WaitGroup::new();
    wg.add(2);
    let wa = wg.clone();
    let wb = wg.clone();
    if c == 2 {
        launch fn() {
            let mut v = Vector::<i32>::new();
            v.push(1);
            iter::for_each(v.iter(), body_cb);
            wa.done();
        };
    } else if c == 3 {
        launch fn() {
            iter::for_each(SlowBound { n: 2 }, ignore_i32);
            wa.done();
        };
    } else if c == 4 {
        launch fn() {
            iter::for_each(SlowStd { n: 0 }, ignore_i32);
            wa.done();
        };
    } else if c == 5 {
        launch fn() {
            let mut v = Vector::<SpinDrop>::new();
            v.push(SpinDrop { k: 1 });
            v.clear();
            wa.done();
        };
    } else {
        launch fn() {
            let n = loop {
                if raised() {
                    break 1;
                }
            };
            let _ = n;
            wa.done();
        };
    }
    let fb = flag.clone();
    launch fn() {
        fb.get().store(1, atom::MemoryOrder::Relaxed);
        wb.done();
    };
    if !wg.wait_timeout(time::Duration::from_secs(30)) {
        unsafe stdlib::exit(1);
    }
    rt::shutdown();
    return 0;
}
)",
    );
    let r = p.native_build("", "main.spc");
    assert(r.ok(), "preemption reachability batch builds");
    for c in 0..7 {
        let env = format("SC_LEAK_CHECK=fatal CASE={} ", c);
        let run = p.run_bin_env(&env);
        assert(run.ok(), format("preemption case {}", c).as_str());
    }
}

// A std body that runs user code only through bound dispatch ticks only in the instances binding a
// type whose methods can be user code: `Map<u64, u64>` probes are bounded by the table and stay
// tick-free, a map keyed by a user type and a `for_each` over a user function tick.
@test
fn std_instance_ticks_follow_its_type_arguments() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import std::iter as iter;
import std::parallel::runtime as rt;
import std::parallel::sync as sync;
import std::spec::seq as *;

struct Key {
    pub k: u64,
}

extend Key as Hash {
    spec fn hash_chunks(self: &Key) Seq<Seq<u8>> {
        return Seq::<Seq<u8>>::empty().push(le_u64(self.k));
    }

    lemma hash_equiv(a: &Key, b: &Key) {}

    pub fn hash_into<H: Hasher>(self: &Key, h: &mut H) {
        after_one(&*h, le_u64(self.k));
        h.write_u64(self.k);
    }
}

extend Key as Eq {
    pub fn eq(self: &Key, other: &Key) bool {
        return self.k == other.k;
    }
}

fn keep(_x: &i32) {}

fn main() i32 {
    let wg = sync::WaitGroup::new();
    wg.add(1);
    let wa = wg.clone();
    launch fn() {
        let mut m = Map::<u64, u64>::new();
        m.insert(1, 2);
        let mut u = Map::<Key, u64>::new();
        u.insert(Key { k: 1 }, 2);
        let mut v = Vector::<i32>::new();
        v.push(1);
        iter::for_each(v.iter(), keep);
        let _ = m.get(&1);
        let _ = u.get(&Key { k: 1 });
        let mut w = Vector::<u64>::new();
        w.push(1);
        let mut kw = Vector::<Key>::new();
        kw.push(Key { k: 1 });
        let _ = w.contains(&1);
        let _ = kw.contains(&Key { k: 1 });
        wa.done();
    };
    wg.wait();
    rt::shutdown();
    return 0;
}
)",
    );
    let r = p.compile("main.spc");
    assert(r.ok());
    assert(
        p.gen_fn_has(
            "__std/map__inst.c",
            "Table__u64__u64__slot_h__DefaultHash",
            "Table__u64__u64__slot_h__DefaultHash",
        ),
        "the std-typed probe is emitted",
    );
    assert(
        !p.gen_fn_has("__std/map__inst.c", "Table__u64__u64__slot_h__DefaultHash", "__sc_spc"),
        "a std-typed probe loop has no tick",
    );
    assert(
        p.gen_fn_has("__std/map__inst.c", "Table__main__Key__u64__slot_h__DefaultHash", "__sc_spc"),
        "a user-keyed probe loop ticks",
    );
    assert(
        p.gen_fn_has("__std/iter__inst.c", "for_each__VecIter__i32__ptr_i32__main__keep", "__sc_spc"),
        "a std loop over a user function ticks",
    );
    // `==` on a type parameter dispatches to `eq` at emission: the instance binding a user type
    // ticks once per chunk of its counted loop; the instance that prints no tick ends its only
    // chunk at the loop's end. Without inlining, so each instance keeps its own function.
    let r2 = p.compile_flags_env("", "main.spc", "SC_INLINE=0");
    assert(r2.ok());
    assert(
        p.gen_fn_has("__std/vector__inst.c", "Vector__main__Key__contains", "__sc_chunk_end(&__sc_spc, "),
        "a user-typed == ticks",
    );
    assert(!p.gen_fn_has("__std/vector__inst.c", "Vector__u64__contains", "__sc_spc"), "a std-typed == has no tick");
    assert(
        p.gen_fn_has("__std/vector__inst.c", "Vector__u64__contains", "Vector__u64__contains"),
        "the std-typed instance is emitted",
    );
}

// A fn value handed to std::parallel from a task is reached even when it was built outside every
// task, and so is one stored in a field and called later: the only loop of each program is in that
// closure.
@test
fn fn_values_handed_to_std_parallel_or_stored_are_reached() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import std::parallel::runtime as rt;
import std::parallel::sync as sync;
import std::parallel::data as data;

fn main() i32 {
    rt::set_worker_count(1);
    // Built outside any task: only its hand-off to std::parallel inside the task reaches it.
    let body = |i: usize| {
        let mut k: usize = 0;
        while k < i {
            k = k + 1;
        }
    };
    let wg = sync::WaitGroup::new();
    wg.add(1);
    let wa = wg.clone();
    launch fn() {
        data::range(0..4, body);
        wa.done();
    };
    wg.wait();
    rt::shutdown();
    return 0;
}
)",
    );
    let r = p.compile("main.spc");
    assert(r.ok());
    assert(p.gen_has("main.c", "__sc_spc"), "the closure handed to data::range ticks");
    let cc = p.native_build("", "main.spc");
    assert(cc.ok());
    let run = p.run_bin_env("SC_LEAK_CHECK=fatal ");
    assert(run.ok());
    let q = cli::proj_new();
    q.mkfile(
        "main.spc",
        M"(import std::parallel::runtime as rt;
import std::parallel::sync as sync;

struct Job {
    pub f: fn(usize) usize,
}

fn count(n: usize) usize {
    let mut k: usize = 0;
    while k < n {
        k = k + 1;
    }
    return k;
}

fn main() i32 {
    let job = Job { f: count };
    let wg = sync::WaitGroup::new();
    wg.add(1);
    let wa = wg.clone();
    launch fn() {
        let _ = (job.f)(4);
        wa.done();
    };
    wg.wait();
    rt::shutdown();
    return 0;
}
)",
    );
    let r2 = q.compile("main.spc");
    assert(r2.ok());
    assert(q.gen_fn_has("main.c", "main__count", "__sc_spc"), "a stored fn value called in a task ticks");
}

// Whether generated file `rel` of `p` holds `a` with `b` next after it, whitespace aside.
fn gen_followed_by(p: &cli::Proj, rel: str, a: str, b: str) bool {
    let text = cli::read_text(format("{}/build/debug/raw/{}", p.dir(), rel).as_str());
    let t = text.as_str();
    let k = t.find(a);
    if k < 0 {
        return false;
    }
    let mut at = k as usize + a.len();
    while at < t.len() && (t.byte_at(at) == b' ' || t.byte_at(at) == b'\n' || t.byte_at(at) == b'\t') {
        at += 1;
    }
    return t.slice(at, t.len()).starts_with(b);
}

// A counted loop (a range over a builtin integer, a slice) whose body runs no call is strip-mined:
// one safepoint per chunk of at most the tick budget left, then a chunk loop with no tick. The
// spinner below holds the only worker in such a loop: the second task runs only if a chunk top
// yields, and the group's cancellation lands only at a chunk top. `break`, `continue` and labels
// inside such loops, across many chunk ends, give what the same loops written with `while` (a
// tick per iteration) give. A body with a call, and a `for mut` binding the body can assign, keep
// the tick per iteration.
@test
fn counted_loop_ticks_once_per_chunk() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import stdlib;
import std::parallel::runtime as rt;
import std::parallel::sync as sync;
import std::parallel::task as task;
import std::parallel::arc as arc;
import std::parallel::atomics as atom;
import std::time as time;

fn flow(n: i64) i64 {
    let mut s: i64 = 0;
    'outer: for i in 0 - n..n {
        if i % 100 == 99 {
            continue;
        }
        for j in 0..600i64 {
            if j == 500 {
                continue 'outer;
            }
            if i == n - 7 && j == 11 {
                break 'outer;
            }
            if j % 7 != 0 {
                continue;
            }
            s = s + (j ^ i);
        }
    }
    return s;
}

fn flow_while(n: i64) i64 {
    let mut s: i64 = 0;
    let mut i = 0 - n;
    'outer: while i < n {
        let ci = i;
        i = i + 1;
        if ci % 100 == 99 {
            continue;
        }
        let mut j: i64 = 0;
        while j < 600 {
            let cj = j;
            j = j + 1;
            if cj == 500 {
                continue 'outer;
            }
            if ci == n - 7 && cj == 11 {
                break 'outer;
            }
            if cj % 7 != 0 {
                continue;
            }
            s = s + (cj ^ ci);
        }
    }
    return s;
}

fn picks(v: []u32) u64 {
    let mut s: u64 = 0;
    for x in v {
        if x % 3 == 0 {
            continue;
        }
        if x == 1801 {
            break;
        }
        s = s + x as u64;
    }
    return s;
}

fn picks_while(v: []u32) u64 {
    let mut s: u64 = 0;
    let mut k: usize = 0;
    while k < v.len() {
        let x = v[k];
        k = k + 1;
        if x % 3 == 0 {
            continue;
        }
        if x == 1801 {
            break;
        }
        s = s + x as u64;
    }
    return s;
}

fn narrow() i64 {
    let mut c: i64 = 0;
    for b in 0..255u8 {
        c = c + b as i64;
    }
    let lo: i8 = -127;
    for i in lo - 1..127i8 {
        c = c + i as i64;
    }
    return c;
}

fn twice(x: i32) i32 {
    return x * 2;
}

fn calls(n: i32) i32 {
    let mut c: i32 = 0;
    for i in 0..n {
        c = c + twice(i);
    }
    return c;
}

fn stride(n: i32) i32 {
    let mut c: i32 = 0;
    for mut i in 0..n {
        i = i + 1;
        c = c + i;
    }
    return c;
}

fn main() i32 {
    rt::set_worker_count(1);
    let mut g = task::TaskGroup::new();
    g.spawn(fn() {
        // Ends only by cancellation; holds the only worker unless a chunk top yields.
        let mut x: u64 = 88172645463325252;
        for i in 0..0x7FFFFFFFFFFFFFFFu64 {
            x = x ^ (x << 13);
            x = x ^ (x >> 7);
            x = x ^ (x << 17) ^ i;
            if x == 0 {
                break;
            }
        }
    });
    let wg = sync::WaitGroup::new();
    wg.add(1);
    let wb = wg.clone();
    launch fn() {
        wb.done();
    };
    if !wg.wait_timeout(time::Duration::from_secs(30)) {
        unsafe stdlib::exit(1);
    }
    g.cancel();
    let r = g.join();
    if r.cancelled != 1 {
        unsafe stdlib::exit(2);
    }
    let res = arc::Arc::<atom::Atomic<i64>>::new(atom::Atomic::<i64>::new(0));
    let rc = res.clone();
    let wd = sync::WaitGroup::new();
    wd.add(1);
    let wc = wd.clone();
    launch fn() {
        let mut v = Vector::<u32>::new();
        for k in 0..2000u32 {
            v.push(k);
        }
        let sl = v.index_range(0..v.len());
        let mut bad: i64 = 0;
        if flow(400) != flow_while(400) {
            bad = bad | 4;
        }
        if picks(sl) != picks_while(sl) {
            bad = bad | 8;
        }
        if narrow() != 32385 - 255 {
            bad = bad | 16;
        }
        if calls(100) != 9900 {
            bad = bad | 32;
        }
        if stride(10) != 25 {
            bad = bad | 64;
        }
        rc.get().store(bad, atom::MemoryOrder::Relaxed);
        wc.done();
    };
    wd.wait();
    rt::shutdown();
    return res.get().load(atom::MemoryOrder::Relaxed) as i32;
}
)",
    );
    let r = p.compile("main.spc");
    assert(r.ok());
    assert(
        gen_followed_by(&p, "main.c", "(uint64_t)__sc_chunk_end(&__sc_spc, i, 0x7FFFFFFFFFFFFFFFULL);", "for (; i < _"),
        "the spinner's chunk loop follows its chunk end with no tick",
    );
    assert(p.gen_has("main.c", " = __sc_cancel_tick(); }\n"), "the chunk top carries the combined safepoint");
    assert(
        p.gen_fn_has("main.c", "main__flow", "(int64_t)__sc_chunk_end(&__sc_spc, (uint64_t)j, (uint64_t)"),
        "a signed index counts through 64-bit two's complement",
    );
    assert_eq(p.gen_fn_count("main.c", "main__flow", "__sc_chunk_end"), 1);
    assert(p.gen_fn_has("main.c", "main__picks", "__sc_chunk_end(&__sc_spc, "), "a slice loop is strip-mined");
    assert(!p.gen_fn_has("main.c", "main__flow_while", "__sc_chunk_end"), "a while loop ticks per iteration");
    assert(!p.gen_fn_has("main.c", "main__calls", "__sc_chunk_end"), "a loop with a call ticks per iteration");
    assert(p.gen_fn_has("main.c", "main__calls", "__sc_preempt_check()"), "a loop with a call still ticks");
    assert(!p.gen_fn_has("main.c", "main__stride", "__sc_chunk_end"), "an assignable index ticks per iteration");
    assert(p.gen_fn_has("main.c", "main__stride", "__sc_preempt_check()"), "an assignable index still ticks");
    let cc = p.native_build("", "main.spc");
    assert(cc.ok());
    let run = p.run_bin_env("SC_LEAK_CHECK=fatal ");
    assert(run.ok());
}

// Blocking FFI: a worker thread belongs to the scheduler, so a call that blocks it; a
// legacy library, a slow syscall: must move off the pool. `blocking::call` runs the closure on a separate
// pool of plain threads and PARKS the calling coroutine until it returns. Proven by ORDER rather than by the
// clock, which is what makes it reliable under a loaded machine: with ONE worker, four tasks each make a
// blocking call that holds until a gate opens, and a fifth task, which does no blocking at all, opens it.
// Because the calls park, the fifth task runs while they wait; if they held the worker, it could only run
// after each call gave up waiting (ten seconds). Leak-checked, so both pools tear down clean.
@test
fn blocking_call_frees_the_worker() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import std::parallel::runtime as rt;
import std::parallel::blocking as blocking;
import std::parallel::sync as sync;
import std::parallel::arc as arc;
import std::parallel::atomics as atom;
import std::time as time;

fn main() i32 {
    rt::set_worker_count(1);
    let order = arc::Arc::<atom::Atomic<i64>>::new(atom::Atomic::<i64>::new(0));
    let plain_at = arc::Arc::<atom::Atomic<i64>>::new(atom::Atomic::<i64>::new(-1));
    let sum = arc::Arc::<atom::Atomic<i64>>::new(atom::Atomic::<i64>::new(0));
    let gate = arc::Arc::<atom::Atomic<i64>>::new(atom::Atomic::<i64>::new(0));
    let wg = sync::WaitGroup::new();
    wg.add(5);
    for _i in 0..4 {
        let w = wg.clone();
        let o = order.clone();
        let s = sum.clone();
        let g = gate.clone();
        launch fn() {
            let gc = g.clone();
            let got = blocking::call(fn() i64 {
                // Off a coroutine: blocks this thread until the gate opens, ten seconds at most.
                let mut k = 0;
                while gc.get().load(atom::MemoryOrder::Acquire) == 0 && k < 10000 {
                    time::sleep(time::Duration::from_millis(1));
                    k += 1;
                }
                return 7;
            });
            let _ = s.get().fetch_add(got, atom::MemoryOrder::Relaxed);
            let _ = o.get().fetch_add(1, atom::MemoryOrder::SeqCst);
            w.done();
        };
    }
    let w2 = wg.clone();
    let o2 = order.clone();
    let p2 = plain_at.clone();
    let g2 = gate.clone();
    launch fn() {
        // Whatever this reads is how many blocking calls had already finished when it ran.
        p2.get().store(o2.get().load(atom::MemoryOrder::SeqCst), atom::MemoryOrder::SeqCst);
        g2.get().store(1, atom::MemoryOrder::Release);
        w2.done();
    };
    let ok = wg.wait_timeout(time::Duration::from_secs(60));
    let n = sum.get().load(atom::MemoryOrder::SeqCst);
    let at = plain_at.get().load(atom::MemoryOrder::SeqCst);
    blocking::shutdown();
    rt::shutdown();
    if !ok || n != 28 {
        return 1;
    }
    if at != 0 {
        return 2; // the worker was held: the non-blocking task had to queue behind the blocking ones
    }
    return 0;
}
)",
    );
    let r = p.native_build("", "main.spc");
    assert(r.ok());
    let run = p.run_bin_env("SC_LEAK_CHECK=fatal ");
    assert(run.ok());
}

// A coroutine stack that runs out must SAY so. The guard page turns an overflow into a fault, and without
// a handler that is a bare SIGSEGV/SIGBUS with no message: the failure mode this test exists to prevent.
// The other half matters as much: a wild pointer is NOT a stack overflow and must still crash as one,
// or the diagnosis would be a lie that hides real bugs. `set_stack_size` is what makes the first program
// pass rather than die, so all three are checked against the same recursion.
@test
fn stack_overflow_is_reported() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import stdlib;
import std::mem::ptr;
import std::parallel::runtime as rt;
import std::parallel::sync as sync;
import std::parallel::platform as platform;

fn deep(n: i64) i64 {
    let mut pad = Array::<i64, 512>::new(); // 4 KiB per frame
    pad[0] = n;
    if n <= 0 {
        return pad[0];
    }
    return deep(n - 1) + pad[0];
}

fn main() i32 {
    let m = stdlib::getenv("SO_MODE");
    let mode = if m == null { "" } else { unsafe str::from_cstr(m) };
    if mode == "big" {
        rt::set_stack_size(4194304); // 4 MiB, and the pages behind it still arrive only as they are used
    }
    let wg = sync::WaitGroup::new();
    wg.add(1);
    let w = wg.clone();
    if mode == "wild" {
        launch fn() {
            let bad = ptr::from_addr_mut::<i64>(4096 + platform::ncpu());
            unsafe *bad = 1;
            w.done();
        };
    } else {
        launch fn() {
            let depth = 190 + platform::ncpu() as i64; // ~800 KiB of frames, and not const-foldable
            let _ = deep(depth);
            w.done();
        };
    }
    wg.wait();
    rt::shutdown();
    return 0;
}
)",
    );
    let r = p.native_build("", "main.spc");
    assert(r.ok(), "the program compiles");
    let over = p.run_bin_env("SO_MODE=over ");
    assert(over.exit != 0, "a 256 KiB stack cannot hold 800 KiB of frames");
    assert(over.out_has("stack overflow"), "and it says so instead of dying silently");
    // The same recursion fits once the task is given room for it (4 MiB).
    assert(p.run_bin_env("SO_MODE=big ").ok(), "4 MiB is enough");
    // A wild pointer is a crash, not a stack overflow: the message must not appear.
    let wild = p.run_bin_env("SO_MODE=wild ");
    assert(wild.exit != 0, "a wild write still crashes");
    assert(!wild.out_has("stack overflow"), "and is NOT reported as a stack overflow");
}

// A thread's own stack reports its overflow too, the main thread's (armed before main) and a spawned
// one's (armed by the runtime): the message names the stack and the exit status is 134, which the test
// runner reads as a panic. A null write on the main thread and a wild write on a spawned thread are
// crashes, not overflows, and must not say otherwise.
@test
fn thread_stack_overflow_is_reported() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import std::mem::ptr;
import stdlib;
import std::parallel::thread as thread;
import std::parallel::platform as platform;

fn deep(n: i64) i64 {
    let mut pad = Array::<i64, 512>::new(); // 4 KiB per frame
    pad[0] = n;
    if n <= 0 {
        return pad[0];
    }
    return deep(n - 1) + pad[0];
}

@arch(aarch64)
fn illegal() {
    unsafe { asm("udf #0"); }
}

@arch(x86_64)
fn illegal() {
    unsafe { asm("ud2"); }
}

@arch(wasm32)
fn illegal() {}

fn mode() str<'static> {
    let m = stdlib::getenv("SO_MODE");
    if m == null {
        return "";
    }
    return unsafe str::from_cstr(m);
}

fn main() i32 {
    let depth = 100000 + platform::ncpu() as i64; // 400 MiB of frames, and not const-foldable
    if mode() == "main" {
        return deep(depth) as i32;
    }
    if mode() == "thread" {
        let h = thread::spawn(
            fn() i64 {
                return deep(depth);
            },
        );
        return h.join() as i32;
    }
    if mode() == "ill" {
        illegal();
        return 0;
    }
    if mode() == "null" {
        let bad = ptr::from_addr_mut::<i64>(platform::ncpu() - platform::ncpu());
        unsafe *bad = 1;
        return 0;
    }
    if mode() == "wild" {
        let h = thread::spawn(
            fn() i64 {
                let bad = ptr::from_addr_mut::<i64>(4096 + platform::ncpu());
                unsafe *bad = 1;
                return 0;
            },
        );
        return h.join() as i32;
    }
    return 3;
}
)",
    );
    let r = p.native_build("", "main.spc");
    assert(r.ok(), "the program compiles");
    let main_over = p.run_bin_env("SO_MODE=main ");
    assert_eq(main_over.exit, 134);
    assert(main_over.out_shows("stack overflow in the main thread"), "the main thread's overflow says so");
    let thread_over = p.run_bin_env("SO_MODE=thread ");
    assert_eq(thread_over.exit, 134);
    assert(thread_over.out_shows("stack overflow in a thread"), "a spawned thread's overflow says so");
    let null_write = p.run_bin_env("SO_MODE=null ");
    assert(null_write.exit != 0, "a null write still crashes");
    assert(null_write.exit != 134, "with its own status");
    assert(!null_write.out_has("stack overflow"), "and is NOT reported as a stack overflow");
    let wild = p.run_bin_env("SO_MODE=wild ");
    assert(wild.exit != 0, "a wild write on a thread still crashes");
    assert(wild.exit != 134, "with its own status");
    assert(!wild.out_has("stack overflow"), "and is NOT reported as a stack overflow");
    if !cli::on_windows() && !cli::on_wasm() {
        let ill = p.run_bin_env("SO_MODE=ill ");
        assert(ill.exit != 0, "an illegal instruction still ends the process");
        assert(ill.exit != 134, "by its signal, not as an overflow");
        assert(ill.out_shows("super-c: illegal instruction at 0x"), "and names the address");
    }
}

// Diagnostics: every task carries a process-unique id, the runtime accounts for tasks created
// versus finished, and a panic inside a task names it instead of only saying the process died.
@test
fn task_diagnostics() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import std::parallel::runtime as rt;
import std::parallel::sync as sync;
import std::parallel::arc as arc;
import std::parallel::atomics as atom;

fn main() i32 {
    if rt::current_id() != 0 {
        return 1; // the main thread is not a task
    }
    let ids = arc::Arc::<atom::Atomic<i64>>::new(atom::Atomic::<i64>::new(0));
    let wg = sync::WaitGroup::new();
    wg.add(3);
    for _i in 0..3 {
        let w = wg.clone();
        let d = ids.clone();
        launch fn() {
            if rt::current_id() != 0 {
                let _ = d.get().fetch_add(1, atom::MemoryOrder::Relaxed);
            }
            w.done();
        };
    }
    wg.wait();
    let named = ids.get().load(atom::MemoryOrder::SeqCst);
    if rt::spawned_tasks() < 3 || named != 3 {
        return 2;
    }
    rt::shutdown();
    if rt::live_tasks() != 0 {
        return 3; // every task was awaited, so none may be left parked
    }
    return 0;
}
)",
    );
    let r = p.native_build("", "main.spc");
    assert(r.ok());
    let run = p.run_bin_env("SC_LEAK_CHECK=fatal ");
    assert(run.ok());

    // A panic inside a coroutine is attributed to it.
    let q = cli::proj_new();
    q.mkfile(
        "main.spc",
        M"(import std::parallel::runtime as rt;
import std::parallel::sync as sync;

fn main() i32 {
    let wg = sync::WaitGroup::new();
    wg.add(1);
    let w = wg.clone();
    launch fn() {
        w.done();
        panic("from inside a task");
    };
    wg.wait();
    rt::shutdown();
    return 0;
}
)",
    );
    let r2 = q.native_build("", "main.spc");
    assert(r2.ok());
    let run2 = q.run_bin_env("");
    assert(run2.exit != 0, "the panic takes the process down");
    assert(run2.out_has("[task "), "the panic names the task it happened in");

    // Tracing is off unless asked for, and then reports the scheduler's events.
    let quiet = p.run_bin_env("");
    assert(!quiet.out_has("[task "), "no trace output without SC_TASK_TRACE");
    let zero = p.run_bin_env("SC_TASK_TRACE=0 ");
    assert(!zero.out_has("[task "), "SC_TASK_TRACE=0 leaves tracing off");
    let traced = p.run_bin_env("SC_TASK_TRACE=1 ");
    assert(traced.out_has("spawn coroutine"), "SC_TASK_TRACE reports spawns");
    assert(traced.out_has("complete"), "SC_TASK_TRACE reports completions");

    // A spawn past the registry's slots (one per live task) panics; `SC_TASK_LIMIT` lowers the limit.
    q.mkfile(
        "main.spc",
        M"(import std::parallel::runtime as rt;
import std::parallel::sync as sync;

fn main() i32 {
    let gate = sync::WaitGroup::new();
    gate.add(1);
    let wg = sync::WaitGroup::new();
    for _i in 0..40 {
        wg.add(1);
        let g = gate.clone();
        let w = wg.clone();
        launch fn() {
            g.wait();
            w.done();
        };
    }
    gate.done();
    wg.wait();
    rt::shutdown();
    return 7;
}
)",
    );
    assert(q.native_build("", "main.spc").ok());
    assert(q.run_bin_env("").exit == 7, "40 live tasks fit the registry");
    assert(q.run_bin_env("SC_TASK_LIMIT=100 ").exit == 7, "40 live tasks fit a limit of 100");
    let full = q.run_bin_env("SC_TASK_LIMIT=16 ");
    assert(full.exit != 0 && full.exit != 7, "a spawn past 16 live tasks stops the program");
    assert(full.out_has("the task registry is full"), "the spawn past the limit names the full registry");
}

// UDP and typed failures. Every operation that can fail returns `Result<T, IoError>`, so the caller can
// say WHICH failure it was: a connect to a dead port is `Refused`, a second bind of the same port is
// `AddressInUse`, and the raw errno is kept alongside the kind. The datagram half is exercised end to end,
// both sides parking on the reactor.
@test
fn reactor_udp_and_typed_errors() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import std::parallel::runtime as rt;
import std::net;
import std::parallel::io;
import std::parallel::sync;
import std::parallel::arc;
import std::parallel::atomics as atom;

fn main() i32 {
    let server = net::UdpSocket::bind("127.0.0.1", 0).unwrap();
    let port = server.port();
    let got = arc::Arc::<atom::Atomic<i64>>::new(atom::Atomic::<i64>::new(0));
    let wg = sync::WaitGroup::new();
    wg.add(2);

    let gs = got.clone();
    let ws = wg.clone();
    launch fn() {
        let mut buf = Vector::<u8>::new();
        buf.resize_default(32);
        let cap: usize = 32;
        switch server.recv(buf.index_range_mut(0..cap)) {
            Ok(n) => {
                let _ = gs.get().fetch_add(n as i64, atom::MemoryOrder::Relaxed);
            },
            Err(_) => {},
        }
        ws.done();
    };

    let gc = got.clone();
    let wc = wg.clone();
    launch fn() {
        switch net::UdpSocket::bind("127.0.0.1", 0) {
            Ok(c) => {
                let msg: [u8; 5] = [1u8; 5];
                switch c.send_to(msg, "127.0.0.1", port) {
                    Ok(n) => {
                        let _ = gc.get().fetch_add(100 * n as i64, atom::MemoryOrder::Relaxed);
                    },
                    Err(_) => {},
                }
            },
            Err(_) => {},
        }
        wc.done();
    };

    wg.wait();
    let total = got.get().load(atom::MemoryOrder::SeqCst);
    io::shutdown();
    rt::shutdown();
    return (total - 505) as i32;
}
)",
    );
    let r = p.native_build("", "main.spc");
    assert(r.ok());
    let run = p.run_bin_env("SC_LEAK_CHECK=fatal ");
    assert(run.ok());

    let q = cli::proj_new();
    q.mkfile(
        "main.spc",
        M"(import std::parallel::runtime as rt;
import std::net;
import std::parallel::io;

fn main() i32 {
    // Nothing is listening on this port: the failure should say so, not just fail.
    let mut score = 0;
    switch net::TcpStream::connect("127.0.0.1", 9) {
        Ok(c) => {
            c.free();
        },
        Err(e) => {
            switch e.kind() {
                Refused => {
                    score = score + 1;
                },
                Unreachable => {
                    score = score + 1;
                },
                _ => {},
            }
            if e.code == 0 {
                score = score - 10;
            }
        },
    }
    // Binding a port twice: the second one is in use.
    let a = net::TcpListener::bind("127.0.0.1", 0).unwrap();
    let p = a.port();
    switch net::TcpListener::bind("127.0.0.1", p) {
        Ok(b) => {
            b.free();
        },
        Err(e) => {
            switch e.kind() {
                AddressInUse => {
                    score = score + 1;
                },
                _ => {},
            }
        },
    }
    a.free();
    io::shutdown();
    rt::shutdown();
    return score - 2;
}
)",
    );
    let r2 = q.native_build("", "main.spc");
    assert(r2.ok());
    let run2 = q.run_bin_env("SC_LEAK_CHECK=fatal ");
    assert(run2.ok());
}

// What the reactor is FOR: a hundred simultaneous connections served by two workers and one poller thread,
// each connection its own task. `blocking::call` would need a hundred threads for the same shape; here they
// are a hundred parked coroutines and a registration each. Exact counts on both ends, leak-checked.
@test
fn reactor_many_connections() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import std::parallel::runtime as rt;
import std::net as net;
import std::parallel::io as io;
import std::parallel::sync as sync;
import std::parallel::arc as arc;
import std::parallel::atomics as atom;

const CONNS: i64 = 100;

fn main() i32 {
    rt::set_worker_count(2); // 200 connections on two workers and one reactor thread
    let l = net::TcpListener::bind("127.0.0.1", 0).unwrap();
    let port = l.port();
    let served = arc::Arc::<atom::Atomic<i64>>::new(atom::Atomic::<i64>::new(0));
    let echoed = arc::Arc::<atom::Atomic<i64>>::new(atom::Atomic::<i64>::new(0));
    let wg = sync::WaitGroup::new();
    wg.add(1);

    let ls = served.clone();
    let lw = wg.clone();
    launch fn() {
        // One acceptor task; every connection gets its own task, all parked on the reactor.
        let inner = sync::WaitGroup::new();
        for _i in 0..CONNS {
            switch l.accept() {
                Ok(s) => {
                    let cs = ls.clone();
                    let iw = inner.clone();
                    inner.add(1);
                    launch fn() {
                        let mut buf = Vector::<u8>::new();
                        for _k in 0..8 {
                            buf.push(0u8);
                        }
                        let mut got: usize = 0;
                        while got < 4 {
                            let n = s.read(buf.index_range_mut(got..4));
                            if n <= 0 {
                                break;
                            }
                            got = got + n as usize;
                        }
                        if got == 4 {
                            let w = s.write(buf[0..4]);
                            if w == 4 {
                                let _ = cs.get().fetch_add(1, atom::MemoryOrder::Relaxed);
                            }
                        }
                        iw.done();
                    };
                },
                Err(_) => {},
            }
        }
        inner.wait();
        lw.done();
    };

    let cwg = sync::WaitGroup::new();
    cwg.add(CONNS);
    for _c in 0..CONNS {
        let ce = echoed.clone();
        let cw = cwg.clone();
        launch fn() {
            switch net::TcpStream::connect("127.0.0.1", port) {
                Ok(c) => {
                    let msg: [u8; 4] = [112u8, 105u8, 110u8, 103u8];
                    let w = c.write(msg);
                    let mut back = Vector::<u8>::new();
                    for _k in 0..8 {
                        back.push(0u8);
                    }
                    let mut got: usize = 0;
                    if w == 4 {
                        while got < 4 {
                            let n = c.read(back.index_range_mut(got..4));
                            if n <= 0 {
                                break;
                            }
                            got = got + n as usize;
                        }
                    }
                    if got == 4 && *back.at(3) == 103u8 {
                        let _ = ce.get().fetch_add(1, atom::MemoryOrder::Relaxed);
                    }
                },
                Err(_) => {},
            }
            cw.done();
        };
    }
    cwg.wait();
    wg.wait();
    let s = served.get().load(atom::MemoryOrder::SeqCst);
    let e = echoed.get().load(atom::MemoryOrder::SeqCst);
    io::shutdown();
    rt::shutdown();
    if s != CONNS || e != CONNS {
        println("served={} echoed={}", s, e);
        return 1;
    }
    return 0;
}
)",
    );
    let r = p.native_build("", "main.spc");
    assert(r.ok());
    let run = p.run_bin_env("SC_LEAK_CHECK=fatal ");
    assert(run.ok());
}

// `@blocking`: the attribute makes a call to an extern function go through a generated
// wrapper that hands it to the blocking pool, so the call site is unchanged but the coroutine parks instead
// of holding its worker. Two blocking calls on ONE worker return only once a third task has opened their
// gate: that task runs only on the worker, so the calls return the open gate only if they did not hold
// it (a held worker keeps the gate shut until the C side gives up, and the calls report that). The
// emitted C is checked for the wrapper too.
@test
fn blocking_attribute() {
    if !cli::has_cc() {
        return; // the C compiler builds it
    }
    let p = cli::proj_new();
    p.mkfile("gate.h", "int gate_wait(void);\nvoid gate_open(void);\n");
    p.mkfile(
        "gate.c",
        M"(#include "gate.h"
#include <stdatomic.h>
#if defined(_WIN32)
#include <windows.h>
static void nap(void) { Sleep(1); }
#else
#include <time.h>
static void nap(void) {
  struct timespec t = {0, 1000000};
  nanosleep(&t, 0);
}
#endif
static atomic_int gate;
/* 1 once the gate opens; 0 when it stays shut for twenty seconds (the hang guard). */
int gate_wait(void) {
  for (int i = 0; i < 20000; i++) {
    if (atomic_load(&gate))
      return 1;
    nap();
  }
  return 0;
}
void gate_open(void) { atomic_store(&gate, 1); }
)",
    );
    p.mkfile(
        "main.spc",
        M"(import std::parallel::runtime as rt;
import std::parallel::blocking as blocking;
import std::parallel::sync as sync;
import std::parallel::arc as arc;
import std::parallel::atomics as atom;
import std::time as time;

extern "C" "gate.h" {
    @blocking
    pub fn gate_wait() i32;
    pub fn gate_open();
}

fn main() i32 {
    rt::set_worker_count(1);
    let done = arc::Arc::<atom::Atomic<i64>>::new(atom::Atomic::<i64>::new(0));
    let wg = sync::WaitGroup::new();
    wg.add(3);
    for _i in 0..2 {
        let d = done.clone();
        let w = wg.clone();
        launch fn() {
            // a blocking call that returns once the task below has run: it must not hold the only worker
            let _ = d.get().fetch_add(unsafe gate_wait() as i64, atom::MemoryOrder::Relaxed);
            w.done();
        };
    }
    let d2 = done.clone();
    let w2 = wg.clone();
    launch fn() {
        let _ = d2.get().fetch_add(100, atom::MemoryOrder::Relaxed);
        unsafe gate_open();
        w2.done();
    };
    let ok = wg.wait_timeout(time::Duration::from_secs(60));
    let n = done.get().load(atom::MemoryOrder::SeqCst);
    blocking::shutdown();
    rt::shutdown();
    if !ok || n != 102 {
        return 1;
    }
    return 0;
}
)",
    );
    let r = p.compile("main.spc");
    assert(r.ok());
    assert(p.gen_has("main.c", "__sc_blk_main__gate_wait("), "the call goes through the generated wrapper");
    let cc = p.cc_build_with("", "gate.c");
    assert(cc.ok());
    let run = p.run_bin_env("SC_LEAK_CHECK=fatal ");
    assert(run.ok());
}

// A plain program that calls through the blocking pool and never shuts it down: the pool is
// released at normal exit, so the leak gate finds nothing (a `@blocking` extern and `call`).
@test
fn blocking_pool_released_at_exit() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import std::parallel::blocking as blocking;

@platform(macos | linux)
extern "C" "unistd.h" {
    @blocking
    pub fn sleep(s: u32) u32;
}

fn main() i32 {
    let v = blocking::call(fn() i64 {
        return 4;
    });
    if PLATFORM == Platform::MacOS || PLATFORM == Platform::Linux {
        let _ = unsafe sleep(0);
    }
    return (v - 4) as i32;
}
)",
    );
    assert(p.native_build("", "main.spc").ok());
    if cli::on_wasm() {
        return;
    }
    assert(p.run_bin_env("SC_LEAK_CHECK=fatal ").ok());
}

// Two modules that bind one C function as `@blocking` get a wrapper each: the wrappers are named by
// their module, so the program links (one name for both was a duplicate symbol).
@test
fn blocking_wrappers_of_one_function_in_two_modules() {
    let p = cli::proj_new();
    p.mkfile(
        "other.spc",
        M"(@platform(macos | linux)
extern "C" "unistd.h" {
    @blocking
    pub fn sleep(s: u32) u32;
}

pub fn nap() u32 {
    if PLATFORM == Platform::MacOS || PLATFORM == Platform::Linux {
        return unsafe sleep(0);
    }
    return 0;
}
)",
    );
    p.mkfile(
        "main.spc",
        M"(import other;

@platform(macos | linux)
extern "C" "unistd.h" {
    @blocking
    pub fn sleep(s: u32) u32;
}

fn main() i32 {
    let mut r: u32 = other::nap();
    if PLATFORM == Platform::MacOS || PLATFORM == Platform::Linux {
        r += unsafe sleep(0);
    }
    return r as i32;
}
)",
    );
    assert(p.native_build("", "main.spc").ok());
    if cli::on_wasm() {
        return;
    }
    assert(p.run_bin_env("").ok());
}

// Guided scheduling: each claim takes a share of what REMAINS rather than a fixed grain, so early claims
// are large (few trips to the shared cursor) and late ones small (no worker left holding a long tail).
// `@blocking` packs a call's arguments into a frame for the pool thread to run from, which a variadic call
// has no fixed shape for. Saying so beats codegen quietly emitting an ordinary worker-blocking call.
@test
fn blocking_attribute_rejects_variadic() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(extern "C" "fcntl.h" {
    @blocking
    pub fn open(path: *const char, flags: i32, ...) i32;
}

fn main() i32 {
    return 0;
}
)",
    );
    let r = p.compile("main.spc");
    assert(r.exit != 0, "@blocking on a variadic is rejected");
    assert(r.out_has("variadic"), "the message says why");
}

// Deterministic replay (std/parallel/runtime): `SC_SCHED_SEED` pins the pool to one worker and hands every
// preemption decision to the seed, so the SAME binary run twice with the same seed takes the same
// interleaving. Proven by the interleaving itself, not by a summary: four tasks compete for one mutex and
// each append their id, so the logged order IS the schedule. Two runs at one seed must match byte for byte,
// and the same must hold at a second seed: one matching pair could be a program with only one possible
// order. Not asserted: that two DIFFERENT seeds disagree; nothing promises a given seed pair diverges.
@test
fn deterministic_replay() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import std::parallel::runtime as rt;
import std::parallel::sync as sync;
import std::parallel::arc as arc;

fn main() i32 {
    let log = arc::Arc::<sync::Mutex<String>>::new(sync::Mutex::<String>::new(String::new()));
    let wg = sync::WaitGroup::new();
    wg.add(4);
    for t in 0..4 {
        let l = log.clone();
        let w = wg.clone();
        launch fn() {
            for _r in 0..15 {
                // Real backedges, because a safepoint is what gives the seed somewhere to preempt.
                let mut spin: i64 = 0;
                for k in 0..20000 {
                    spin = spin + k;
                }
                let mut g = l.get().lock();
                g.get_mut().push_i64(t + spin - spin);
            }
            w.done();
        };
    }
    wg.wait();
    let g = log.get().lock();
    println("order={}", g.get().as_str());
    rt::shutdown();
    return 0;
}
)",
    );
    let r = p.native_build("", "main.spc");
    assert(r.ok());
    for s in 0..2 {
        let env = if s == 0 {
            "SC_SCHED_SEED=7 "
        } else {
            "SC_SCHED_SEED=1234567 "
        };
        let a = p.run_bin_env(env);
        assert(a.ok());
        let b = p.run_bin_env(env);
        assert(b.ok());
        let sa = unsafe str::from_cstr(a.out);
        let sb = unsafe str::from_cstr(b.out);
        assert(sa.len() > 60, "the fixture logged an order");
        assert(sa == sb, "the same seed replays the same interleaving");
    }
}

// Lock-order tracking (`SC_LOCK_ORDER`): a deadlock is reported the first time two locks are taken in
// OPPOSITE orders, not the first time the program hangs. That is what makes it testable at all: this
// program takes A then B, releases both, then takes B then A, and never blocks for a moment. Off by
// default (silent, exit 0), reporting at `=1`, aborting at `=fatal`.
@test
fn lock_order_inversion() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import std::parallel::sync as sync;

fn main() i32 {
    let a = sync::Mutex::<i64>::new(0);
    let b = sync::Mutex::<i64>::new(0);
    {
        let ga = a.lock();
        let gb = b.lock();
    }
    {
        let gb = b.lock();
        let ga = a.lock();
    }
    return 0;
}
)",
    );
    // The profile's `lockdep` (the build constant LOCKDEP) is what compiles the hooks in at all: they sit
    // on a lock fast path of one CAS, so an ungated call to check an env flag tripled `mutex_uncontended`.
    p.mkfile("build.toml", "bin = \"bin\"\nroot = \"main.spc\"\n\n[profile.debug]\nlockdep = true\n");
    assert(cli::superc_in(p.dir(), "build -o bin").ok(), "the build with `lockdep`");
    // Compiled in but not switched on: an inversion costs nothing and says nothing.
    let quiet = p.run_bin_env("");
    assert(quiet.ok() && !quiet.out_has("lock order inversion"), "off by default is silent");
    let on = p.run_bin_env("SC_LOCK_ORDER=1 ");
    assert(on.ok());
    assert(on.out_has("lock order inversion"), "expected the inversion to be reported");
    let fatal = p.run_bin_env("SC_LOCK_ORDER=fatal ");
    assert(
        cli::aborted(fatal.exit) && fatal.out_has("lock order inversion"),
        "fatal mode reports and aborts on inversion",
    );
}

// Batched channel traffic (`send_batch` / `recv_batch`): 100 items through a bounded(8) ring, so the batch
// send fills the buffer, blocks, and resumes mid-batch several times while the batched receiver drains it:
// the interleaving the per-item path never exercises. Three properties are checked: every item arrives
// exactly once (count and sum), a batch the channel refuses outright leaves its items in the caller's vector
// IN THE ORIGINAL ORDER (the method reverses internally to pop in O(1), and must reverse back), and nothing
// Batched std::parallel channel, timer, lock, deadline-race, and selector runtime tests: one
// std::parallel build, seven isolated subprocess runs under SC_LEAK_CHECK=fatal (`CASE=0..6`).
@test
fn parallel_channel_sync_and_timer_cases() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import stdlib;
import std::parallel::runtime as rt;
import std::parallel::channel as chan;
import std::parallel::selector as selector;
import std::parallel::sync as sync;
import std::time as time;
import std::parallel::platform as platform;
import std::parallel::arc as arc;
import std::parallel::atomics as atom;

fn case_batch_send_recv() i32 {
    let ch = chan::Channel::<i64>::bounded(8);
    let rx = ch.receiver();
    let tx = ch.sender();
    launch fn() {
        let mut v = Vector::<i64>::new();
        for i in 0..100 {
            v.push(i);
        }
        let _ = tx.send_batch(&mut v);
        tx.close();
    };
    let mut got = Vector::<i64>::new();
    let mut total: i64 = 0;
    let mut n: i64 = 0;
    loop {
        let k = rx.recv_batch(&mut got, 16);
        if k == 0 {
            break;
        }
        n = n + k as i64;
        for i in 0..got.len() {
            total = total + got[i];
        }
        got.clear();
    }
    let c2 = chan::Channel::<i64>::bounded(4);
    let r2 = c2.receiver();
    let t2 = c2.sender();
    t2.close();
    let mut rest = Vector::<i64>::new();
    for i in 0..5 {
        rest.push(i);
    }
    let kept = t2.send_batch(&mut rest);
    let mut ordered = 0;
    for i in 0..rest.len() {
        if rest[i] != i as i64 {
            ordered = 1;
        }
    }
    let bad = kept as i32 + (rest.len() - 5) as i32 + ordered;
    rt::shutdown();
    return (n - 100) as i32 + (total - 4950) as i32 + bad;
}

fn case_parking_oversubscribed() i32 {
    let ch = chan::Channel::<i64>::bounded(2);
    let cnt = arc::Arc::<atom::Atomic<i64>>::new(atom::Atomic::<i64>::new(0));
    let wg = sync::WaitGroup::new();
    wg.add(16);
    let mut senders = Vector::<chan::Sender<i64>>::new();
    for _p in 0..10 {
        senders.push(ch.sender());
    }
    let mut recvs = Vector::<chan::Receiver<i64>>::new();
    for _c in 0..6 {
        recvs.push(ch.receiver());
    }
    while senders.len() > 0 {
        let s = senders.pop().unwrap();
        let w = wg.clone();
        launch fn() {
            for _i in 0..6 {
                let _ = s.send(7);
            }
            w.done();
        };
    }
    while recvs.len() > 0 {
        let r = recvs.pop().unwrap();
        let ct = cnt.clone();
        let w = wg.clone();
        launch fn() {
            loop {
                switch r.recv() {
                    Some(_) => {
                        let _ = ct.get().fetch_add(1, atom::MemoryOrder::Relaxed);
                    },
                    None => {
                        break;
                    },
                }
            }
            w.done();
        };
    }
    wg.wait();
    let n = cnt.get().load(atom::MemoryOrder::SeqCst);
    rt::shutdown();
    return (n - 60) as i32;
}

fn case_sleep_and_timers() i32 {
    rt::set_worker_count(1);
    let t0 = platform::now_ns();
    time::sleep(time::Duration::from_millis(5));
    if platform::now_ns() - t0 < 4000000 {
        return 1;
    }
    let order = arc::Arc::<atom::Atomic<i64>>::new(atom::Atomic::<i64>::new(0));
    let wg = sync::WaitGroup::new();
    wg.add(2);
    let oa = order.clone();
    let wa = wg.clone();
    let t1 = platform::now_ns();
    launch fn() {
        let mut k = 0;
        while oa.get().load(atom::MemoryOrder::SeqCst) == 0 && k < 500 {
            time::sleep(time::Duration::from_millis(20));
            k += 1;
        }
        let _ = oa.get().compare_exchange(0, 1, atom::MemoryOrder::SeqCst, atom::MemoryOrder::Relaxed);
        wa.done();
    };
    let ob = order.clone();
    let wb = wg.clone();
    launch fn() {
        let _ = ob.get().compare_exchange(0, 2, atom::MemoryOrder::SeqCst, atom::MemoryOrder::Relaxed);
        wb.done();
    };
    wg.wait();
    let waited = platform::now_ns() - t1;
    let first = order.get().load(atom::MemoryOrder::SeqCst);
    rt::shutdown();
    if first != 2 {
        return 2;
    }
    if waited < 20000000 {
        return 3;
    }
    return 0;
}

fn case_task_aware_locks() i32 {
    rt::set_worker_count(1);
    let m = arc::Arc::<sync::Mutex<i64>>::new(sync::Mutex::<i64>::new(0));
    let rw = arc::Arc::<sync::RwLock<i64>>::new(sync::RwLock::<i64>::new(0));
    let sem = sync::Semaphore::new(0);
    let wg = sync::WaitGroup::new();
    wg.add(3);
    let ma = m.clone();
    let sa = sem.clone();
    let wa = wg.clone();
    launch fn() {
        let mut g = ma.get().lock();
        sa.acquire();
        let v = g.get_mut();
        *v = *v + 1;
        wa.done();
    };
    let mb = m.clone();
    let rb = rw.clone();
    let wb = wg.clone();
    launch fn() {
        let mut g = mb.get().lock();
        let v = g.get_mut();
        *v = *v + 10;
        let mut w = rb.get().write();
        let n = w.get_mut();
        *n = *n + 5;
        wb.done();
    };
    let contended = arc::Arc::<atom::Atomic<i64>>::new(atom::Atomic::<i64>::new(0));
    let cs = contended.clone();
    let sc = sem.clone();
    let rc = rw.clone();
    let wc = wg.clone();
    launch fn() {
        {
            let g = rc.get().read();
            let _ = *g.get();
        }
        let mut k = 0;
        while rt::tasks_waiting(rt::WK_MUTEX) < 1 && k < 10000 {
            time::sleep(time::Duration::from_millis(1));
            k += 1;
        }
        cs.get().store((k < 10000) as i64, atom::MemoryOrder::SeqCst);
        sc.release();
        wc.done();
    };
    wg.wait();
    let lg = m.get().lock();
    let total = *lg.get();
    lg.free();
    let rg = rw.get().read();
    let written = *rg.get();
    rg.free();
    let flags = arc::Arc::<atom::Atomic<i64>>::new(atom::Atomic::<i64>::new(0));
    let wg2 = sync::WaitGroup::new();
    wg2.add(1);
    let s2 = sem.clone();
    let fl = flags.clone();
    let w2 = wg2.clone();
    launch fn() {
        if !s2.acquire_timeout(time::Duration::from_millis(10)) {
            let _ = fl.get().fetch_add(1, atom::MemoryOrder::Relaxed);
        }
        s2.release();
        if s2.acquire_timeout(time::Duration::from_millis(2000)) {
            let _ = fl.get().fetch_add(10, atom::MemoryOrder::Relaxed);
        }
        w2.done();
    };
    wg2.wait();
    let f = flags.get().load(atom::MemoryOrder::SeqCst);
    rt::shutdown();
    if total != 11 {
        return 1;
    }
    if written != 5 {
        return 2;
    }
    if f != 11 {
        return 3;
    }
    if contended.get().load(atom::MemoryOrder::SeqCst) != 1 {
        return 4;
    }
    return 0;
}

fn case_unbounded_and_timeouts() i32 {
    let ch = chan::Channel::<i64>::unbounded();
    let rx = ch.receiver();
    let tx = ch.sender();
    let mut sum: i64 = 0;
    for i in 0..100 {
        switch tx.send(i) {
            Sent => {},
            Rejected(_) => {
                return 1;
            },
        }
    }
    for _i in 0..100 {
        switch rx.recv() {
            Some(v) => {
                sum = sum + v;
            },
            None => {
                return 2;
            },
        }
    }
    let t0 = platform::now_ns();
    switch rx.recv_timeout(time::Duration::from_millis(10)) {
        Some(_) => {
            return 3;
        },
        None => {},
    }
    if platform::now_ns() - t0 < 9000000 {
        return 4;
    }
    let _ = tx.send(41);
    switch rx.recv_timeout(time::Duration::from_millis(2000)) {
        Some(v) => {
            sum = sum + v;
        },
        None => {
            return 5;
        },
    }
    let b = chan::Channel::<i64>::bounded(1);
    let brx = b.receiver();
    let btx = b.sender();
    let _ = btx.send(1);
    switch btx.send_timeout(2, time::Duration::from_millis(10)) {
        Sent => {
            return 6;
        },
        Rejected(v) => {
            sum = sum + v;
        },
    }
    rt::shutdown();
    return (sum - 4993) as i32;
}

fn case_deadline_races() i32 {
    let sem = sync::Semaphore::new(0);
    let m = arc::Arc::<sync::Mutex<i64>>::new(sync::Mutex::<i64>::new(0));
    let wg = sync::WaitGroup::new();
    let ch = chan::Channel::<i64>::bounded(1);
    let rxs = ch.receiver();
    let txs = ch.sender();
    wg.add(20);
    for _i in 0..20 {
        let s = sem.clone();
        let w = wg.clone();
        let mm = m.clone();
        let tx = txs.clone();
        let rx = rxs.clone();
        launch fn() {
            for _k in 0..15 {
                let _ = s.acquire_timeout(time::Duration::from_nanos(1));
                let _ = rx.recv_timeout(time::Duration::from_nanos(1));
                let _ = tx.send_timeout(1, time::Duration::from_nanos(1));
                time::sleep(time::Duration::from_nanos(1));
                rt::yield_now();
                {
                    let mut g = mm.get().lock();
                    let v = g.get_mut();
                    *v = *v + 1;
                }
            }
            w.done();
        };
    }
    if !wg.wait_timeout(time::Duration::from_secs(120)) {
        return 9;
    }
    let lg = m.get().lock();
    let locked = *lg.get();
    lg.free();
    loop {
        switch rxs.try_recv() {
            Some(_) => {},
            None => {
                break;
            },
        }
    }
    rt::shutdown();
    return (locked - 300) as i32;
}

fn case_select_waits() i32 {
    let a = chan::Channel::<i64>::bounded(1);
    let arx = a.receiver();
    let atx = a.sender();
    let b = chan::Channel::<i64>::bounded(1);
    let brx = b.receiver();
    let btx = b.sender();
    let total = arc::Arc::<sync::Mutex<i64>>::new(sync::Mutex::<i64>::new(0));
    let wg = sync::WaitGroup::new();
    wg.add(1);
    {
        let rx1 = arx.clone();
        let rx2 = brx.clone();
        let w = wg.clone();
        let acc = total.clone();
        launch fn() {
            let mut s = selector::Selector::new();
            let i1 = s.arm_recv(&rx1);
            let _ = s.arm_recv(&rx2);
            let mut sum: i64 = 0;
            let mut n = 0;
            while n < 200 {
                switch s.wait_timeout(time::Duration::from_secs(60)) {
                    Ready(i) => {
                        let v = if i == i1 {
                            rx1.try_recv()
                        } else {
                            rx2.try_recv()
                        };
                        switch v {
                            Some(x) => {
                                sum = sum + x;
                                n = n + 1;
                            },
                            None => {},
                        }
                    },
                    TimedOut => {
                        n = 1000;
                    },
                }
            }
            {
                let mut g = acc.get().lock();
                let p = g.get_mut();
                *p = sum;
            }
            w.done();
        };
    }
    wg.add(2);
    {
        let tx = atx.clone();
        let w = wg.clone();
        launch fn() {
            for i in 0..100 {
                let _ = tx.send(i);
            }
            w.done();
        };
    }
    {
        let tx = btx.clone();
        let w = wg.clone();
        launch fn() {
            for i in 0..100 {
                let _ = tx.send(1000 + i);
            }
            w.done();
        };
    }
    if !wg.wait_timeout(time::Duration::from_secs(120)) {
        return 1;
    }
    let mut sum: i64 = 0;
    {
        let g = total.get().lock();
        sum = *g.get();
    }
    if sum != 109900 {
        return 2;
    }
    let res = arc::Arc::<sync::Mutex<i64>>::new(sync::Mutex::<i64>::new(-1));
    wg.add(1);
    {
        let rx1 = arx.clone();
        let rx2 = brx.clone();
        let w = wg.clone();
        let out = res.clone();
        launch fn() {
            let mut s = selector::Selector::new();
            let _ = s.arm_recv(&rx1);
            let i2 = s.arm_recv(&rx2);
            let mut r: i64 = -2;
            switch s.wait_timeout(time::Duration::from_secs(60)) {
                Ready(i) => {
                    if i == i2 {
                        r = rx2.try_recv().unwrap_or(-3);
                    } else {
                        r = -4;
                    }
                },
                TimedOut => {
                    r = -5;
                },
            }
            {
                let mut g = out.get().lock();
                let p = g.get_mut();
                *p = r;
            }
            w.done();
        };
    }
    let deadline = platform::now_ns() + 10000000000;
    while rt::tasks_waiting(rt::WK_SELECT) < 1 {
        if platform::now_ns() > deadline {
            return 6;
        }
        time::sleep(time::Duration::from_millis(1));
    }
    let _ = btx.send(42);
    if !wg.wait_timeout(time::Duration::from_secs(120)) {
        return 3;
    }
    let mut got: i64 = 0;
    {
        let g = res.get().lock();
        got = *g.get();
    }
    rt::shutdown();
    if got != 42 {
        return 4;
    }
    return 0;
}

fn main() i32 {
    let c = stdlib::get_env("CASE").unwrap_or(String::new());
    let s = c.as_str();
    if s == "0" { return case_batch_send_recv(); }
    if s == "1" { return case_parking_oversubscribed(); }
    if s == "2" { return case_sleep_and_timers(); }
    if s == "3" { return case_task_aware_locks(); }
    if s == "4" { return case_unbounded_and_timeouts(); }
    if s == "5" { return case_deadline_races(); }
    if s == "6" { return case_select_waits(); }
    return 99;
}
)",
    );
    let r = p.native_build("-fno-prove", "main.spc");
    assert(r.ok());
    for c in 0..7 {
        let env = format("SC_LEAK_CHECK=fatal CASE={} ", c);
        let run = p.run_bin_env(&env);
        if !run.ok() {
            run.show();
        }
        assert(run.ok(), env.as_str());
    }
}

// The rest of the selector's surface. A send arm on a FULL channel is not ready until a drainer makes room
// 60ms later, and the wait must have blocked for it. A closed, drained receive arm is ready at once (its
// `try_recv` reports `None`), which is what stops a select from hanging on a dead channel. And with two
// arms permanently ready, 200 waits must pick BOTH: the uniform pick among ready arms is what keeps a
// busy channel from starving a quiet one (declaration order would return arm 0 every time). Leak-checked.
@test
fn select_arms_and_fairness() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import std::parallel::runtime as rt;
import std::parallel::arc as arc;
import std::parallel::channel as chan;
import std::parallel::selector as selector;
import std::parallel::sync as sync;
import std::parallel::atomics as atom;
import std::time as time;
import std::parallel::platform as platform;

fn main() i32 {
    let a = chan::Channel::<i64>::bounded(1);
    let arx = a.receiver();
    let atx = a.sender();
    let _ = atx.send(1); // full: the send arm cannot proceed
    let drained = arc::Arc::<atom::Atomic<i64>>::new(atom::Atomic::<i64>::new(0));
    let res = arc::Arc::<atom::Atomic<i64>>::new(atom::Atomic::<i64>::new(0));
    let wg = sync::WaitGroup::new();
    wg.add(1);
    {
        let tx = atx.clone();
        let w = wg.clone();
        let dp = drained.clone();
        let rp = res.clone();
        launch fn() {
            let mut s = selector::Selector::new();
            let si = s.arm_send(&tx);
            let code: i64 = switch s.wait_timeout(time::Duration::from_secs(60)) {
                Ready(i) => if i != si {
                    1
                } else if dp.get().load(atom::MemoryOrder::Acquire) == 0 {
                    3
                } else {
                    0
                },
                TimedOut => 2,
            };
            rp.get().store(code, atom::MemoryOrder::Release);
            w.done();
        };
    }
    let deadline = platform::now_ns() + 10000000000;
    while rt::tasks_waiting(rt::WK_SELECT) < 1 {
        if platform::now_ns() > deadline {
            return 3;
        }
        time::sleep(time::Duration::from_millis(1));
    }
    drained.get().store(1, atom::MemoryOrder::Release);
    let _ = arx.try_recv();
    if !wg.wait_timeout(time::Duration::from_secs(120)) {
        return 4;
    }
    let code = res.get().load(atom::MemoryOrder::Acquire);
    if code != 0 {
        return code as i32;
    }

    let c = chan::Channel::<i64>::bounded(1);
    let crx = c.receiver();
    let ctx = c.sender();
    ctx.close();
    let mut s2 = selector::Selector::new();
    let _ = s2.arm_recv(&crx);
    switch s2.wait_timeout(time::Duration::from_millis(10)) {
        Ready(_) => {
            switch crx.try_recv() {
                Some(_) => {
                    return 5;
                },
                None => {},
            }
        },
        TimedOut => {
            return 6; // a closed channel is ready, not a timeout
        },
    }

    let d = chan::Channel::<i64>::unbounded();
    let drx = d.receiver();
    let dtx = d.sender();
    let e = chan::Channel::<i64>::unbounded();
    let erx = e.receiver();
    let etx = e.sender();
    for _i in 0..200 {
        let _ = dtx.send(1);
        let _ = etx.send(2);
    }
    let mut s3 = selector::Selector::new();
    let di = s3.arm_recv(&drx);
    let ei = s3.arm_recv(&erx);
    let mut hits_d = 0;
    let mut hits_e = 0;
    for _i in 0..200 {
        switch s3.poll() {
            Ready(i) => {
                if i == di {
                    hits_d = hits_d + 1;
                    let _ = drx.try_recv();
                } else if i == ei {
                    hits_e = hits_e + 1;
                    let _ = erx.try_recv();
                }
            },
            TimedOut => {
                return 7;
            },
        }
    }
    if hits_d == 0 || hits_e == 0 {
        return 8; // one arm never won: the pick is not fair
    }
    loop {
        switch drx.try_recv() {
            Some(_) => {},
            None => {
                break;
            },
        }
    }
    loop {
        switch erx.try_recv() {
            Some(_) => {},
            None => {
                break;
            },
        }
    }
    rt::shutdown();
    return 0;
}
)",
    );
    let r = p.native_build("", "main.spc");
    assert(r.ok());
    let run = p.run_bin_env("SC_LEAK_CHECK=fatal ");
    assert(run.ok());
}

// The `select` keyword end to end: it lowers (src/hir) to the same `Selector` the test above drives by
// hand, so what is checked here is the LOWERING: an arm binds exactly what its operation returns, only the
// winning arm's body runs, a `timeout` arm bounds the wait, a `default` arm makes it never wait at all, the
// sent value is evaluated only in the branch that won, and a select nested inside an arm body works (the
// desugar lowers inner markers first). Also covers a field-path channel and a select that PARKS inside a
// coroutine. Leak-checked.
@test
fn select_keyword() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import std::parallel::runtime as rt;
import std::parallel::channel as chan;
import std::parallel::sync as sync;
import std::time as time;
import std::parallel::arc as arc;

struct Pair {
    pub rx: chan::Receiver<i64>,
    pub tx: chan::Sender<i64>,
}

fn main() i32 {
    let a = chan::Channel::<i64>::bounded(4);
    let pair = Pair { rx: a.receiver(), tx: a.sender() };
    let b = chan::Channel::<i64>::bounded(1);
    let brx = b.receiver();
    let btx = b.sender();
    let c = chan::Channel::<i64>::bounded(4);
    let crx = c.receiver();
    let ctx = c.sender();
    let _ = btx.send(1); // b is now FULL: its send arm cannot proceed, its recv arm can

    // Exactly one arm is ever ready, so the winner is not a coin flip: `c` stays empty throughout.
    let _ = pair.tx.send(7);
    let mut got: i64 = -1;
    select {
        v = pair.rx.recv() => {
            got = v.unwrap_or(-2);
            // a select nested in an arm body: the desugar lowers the inner marker first
            select {
                w = brx.recv() => {
                    got = got + 10 * w.unwrap_or(0);
                }
                timeout(time::Duration::from_secs(60)) => {
                    got = -3;
                }
            }
        }
        crx.recv() => {
            got = -4;
        }
        timeout(time::Duration::from_secs(60)) => {
            got = -5;
        }
    }
    if got != 17 {
        return 1;
    }

    // A send arm: the nested recv above drained `b`, so there is room and the send wins.
    select {
        crx.recv() => {
            got = -6;
        }
        r = btx.send(9) => {
            got = switch r {
                Sent => 42i64,
                Rejected(_) => -7i64,
            };
        }
    }
    if got != 42 {
        return 2;
    }
    switch brx.try_recv() {
        Some(x) => {
            if x != 9 {
                return 3;
            }
        },
        None => {
            return 4;
        },
    }

    // A `default` arm: nothing is ready, so it fires at once instead of waiting.
    select {
        crx.recv() => {
            got = -8;
        }
        default => {
            got = 99;
        }
    }
    if got != 99 {
        return 5;
    }

    // A select that PARKS: nothing arrives until the task waits in it.
    let out = arc::Arc::<sync::Mutex<i64>>::new(sync::Mutex::<i64>::new(-1));
    let wg = sync::WaitGroup::new();
    wg.add(1);
    {
        let rx = pair.rx.clone();
        let rx2 = crx.clone();
        let w = wg.clone();
        let o = out.clone();
        launch fn() {
            let mut r: i64 = -9;
            select {
                v = rx.recv() => {
                    r = v.unwrap_or(-10);
                }
                v = rx2.recv() => {
                    r = 1000 + v.unwrap_or(0);
                }
                timeout(time::Duration::from_secs(60)) => {
                    r = -11;
                }
            }
            {
                let mut g = o.get().lock();
                let p = g.get_mut();
                *p = r;
            }
            w.done();
        };
    }
    let mut k = 0;
    while rt::tasks_waiting(rt::WK_SELECT) < 1 && k < 10000 {
        time::sleep(time::Duration::from_millis(1));
        k += 1;
    }
    if k == 10000 {
        return 8; // the select never parked
    }
    let _ = pair.tx.send(77);
    if !wg.wait_timeout(time::Duration::from_secs(120)) {
        return 6;
    }
    let mut parked: i64 = 0;
    {
        let g = out.get().lock();
        parked = *g.get();
    }
    rt::shutdown();
    if parked != 77 {
        return 7;
    }
    return 0;
}
)",
    );
    let r = p.native_build("", "main.spc");
    assert(r.ok());
    let run = p.run_bin_env("SC_LEAK_CHECK=fatal ");
    assert(run.ok());
}

// A `select` whose arms are malformed. Each one is reported on its own: a bad arm still consumes its
// `=> { .. }`, so one mistake does not cascade into the rest of the function, and the whole-statement
// rules (at least one channel arm; `timeout` and `default` are mutually exclusive) are checked too.
@test
fn select_keyword_diagnostics() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import std::parallel::channel as chan;

fn make() chan::Receiver<i64> {
    let a = chan::Channel::<i64>::bounded(1);
    let r = a.receiver();
    return r;
}

fn main() i32 {
    let rx = make();
    select {
        v = rx.poll() => {}
        v = rx.recv() => {}
    }
    select {
        timeout(1) => {}
    }
    select {
        v = make().recv() => {}
    }
    select {
        v = rx.recv() => {}
        timeout(1) => {}
        default => {}
    }
    return 0;
}
)",
    );
    let r = p.compile("main.spc");
    assert(r.exit != 0, "a malformed select is an error");
    assert(r.out_has("a 'select' arm operation is"), "the bad operation is named");
    assert(r.out_has("needs at least one"), "a select with no channel arm is rejected");
    assert(r.out_has("must be a name or a field path"), "a computed channel is rejected");
    assert(r.out_has("cannot have both a 'timeout' and a 'default'"), "the conflicting arms are rejected");
}

// A module whose functions are only PARTLY used. Codegen expands nested instantiations by borrowing the
// defining module's ast and truncating the instances it added back off it, but the types interned during
// that pass survive, so a leftover type can name an instance that is gone. Reading it crashed the compiler
// (`Vector::at: index out of bounds`) rather than emitting anything. `std::parallel::selector` reaches that
// shape whenever a program touches only part of it, which a plain `Selector::new()` does.
@test
fn partial_module_use_after_foreign_expansion() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import std::parallel::selector as selector;

fn main() i32 {
    let s = selector::Selector::new();
    return s.len() as i32;
}
)",
    );
    let r = p.native_build("", "main.spc");
    assert(r.ok());
    let run = p.run_bin_env("");
    assert(run.ok());
}

// The data-parallel API (std/parallel/data): the whole surface over 5000 elements; `each` reading every
// element, `each_mut` mutating disjoint partitions in place, `chunks_mut` handing out whole `[]mut T`
// Batched std::parallel::data runtime tests (`data_parallel_api`, `data_parallel_guided_schedule`,
// and `data_parallel_wakes_a_second_worker`): one build, three isolated subprocess runs.
@test
fn data_parallel_runtime_cases() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import stdlib;
import atomic;
import std::parallel::runtime as rt;
import std::parallel::data as parallel;
import std::parallel::atomics as atom;
import std::parallel::platform as platform;
import std::time as time;

fn case_api() i32 {
    let n: usize = 512;
    let mut v = Vector::<i64>::new();
    for i in 0..n {
        v.push(i as i64);
    }
    let sum = atom::Atomic::<i64>::new(0);
    let sp = &sum;
    parallel::each(v[0..n], fn(x: &i64) {
        let _ = sp.fetch_add(*x, atom::MemoryOrder::Relaxed);
    });
    if sum.load(atom::MemoryOrder::SeqCst) != 130816 {
        return 1;
    }
    parallel::each_mut(v.index_range_mut(0..n), fn(x: &mut i64) {
        *x = *x + 1;
    });
    if *v.at(0) != 1 || *v.at(n - 1) != n as i64 {
        return 2;
    }
    let seen = atom::Atomic::<i64>::new(0);
    let cp = &seen;
    parallel::chunks_mut(v.index_range_mut(0..n), 64, fn(c: []mut i64) {
        let _ = cp.fetch_add(c.len() as i64, atom::MemoryOrder::Relaxed);
        for i in 0..c.len() {
            c.set(i, *c.get(i) + 1);
        }
    });
    if seen.load(atom::MemoryOrder::SeqCst) != n as i64 || *v.at(0) != 2 {
        return 3;
    }
    let total = parallel::reduce(v[0..n], fn() i64 {
        return 0;
    }, fn(a: i64, x: &i64) i64 {
        return a + *x;
    }, fn(a: i64, b: i64) i64 {
        return a + b;
    });
    if total != 130816 + 2 * n as i64 {
        return 4;
    }
    let hits = atom::Atomic::<i64>::new(0);
    let hp = &hits;
    parallel::range_with(0..n, parallel::Options { schedule: parallel::Schedule::Dynamic, grain_size: 32 }, fn(i: usize) {
        let mut acc: i64 = 0;
        for k in 0..(i % 17) {
            acc = acc + k as i64;
        }
        let _ = hp.fetch_add(1 + acc * 0, atom::MemoryOrder::Relaxed);
    });
    if hits.load(atom::MemoryOrder::SeqCst) != n as i64 {
        return 5;
    }
    let marks = atom::Atomic::<i64>::new(0);
    let mp = &marks;
    parallel::sections(fn(s: &mut parallel::Sections) {
        s.add(fn() {
            let _ = mp.fetch_add(1, atom::MemoryOrder::Relaxed);
        });
        s.add(fn() {
            let _ = mp.fetch_add(10, atom::MemoryOrder::Relaxed);
        });
        s.add(fn() {
            let _ = mp.fetch_add(100, atom::MemoryOrder::Relaxed);
        });
    });
    if marks.load(atom::MemoryOrder::SeqCst) != 111 {
        return 6;
    }
    parallel::range(0..0usize, fn(_i: usize) {});
    let empty = parallel::reduce(v[0..0], fn() i64 {
        return 7;
    }, fn(a: i64, x: &i64) i64 {
        return a + *x;
    }, fn(a: i64, b: i64) i64 {
        return a + b;
    });
    if empty != 7 {
        return 7;
    }
    rt::shutdown();
    return 0;
}

fn case_guided() i32 {
    let n: usize = 512;
    let hits = atom::Atomic::<i64>::new(0);
    let hp = &hits;
    parallel::range_with(0..n, parallel::Options { schedule: parallel::Schedule::Guided, grain_size: 8 }, fn(i: usize) {
        let mut acc: i64 = 0;
        for k in 0..(i % 23) {
            acc = acc + k as i64;
        }
        let _ = hp.fetch_add(1 + acc * 0, atom::MemoryOrder::Relaxed);
    });
    let got = hits.load(atom::MemoryOrder::SeqCst);
    rt::shutdown();
    return (got - n as i64) as i32;
}

fn meet(c: &atom::Atomic<i64>, want: i64) bool {
    let _ = c.fetch_add(1, atom::MemoryOrder::AcqRel);
    let deadline = platform::now_ns() + 5000000000;
    while c.load(atom::MemoryOrder::Acquire) < want {
        if platform::now_ns() > deadline {
            return false;
        }
    }
    return true;
}

fn wait_both_parked(sched: *mut rt::Scheduler) bool {
    let deadline = platform::now_ns() + 5000000000;
    while (unsafe atomic::load_u64(unsafe (*sched).idle.as_mut_ptr(), 1) & 3) != 3 {
        if platform::now_ns() > deadline {
            return false;
        }
        time::sleep(time::Duration::from_millis(1));
    }
    return true;
}

fn case_wakes_second_worker() i32 {
    rt::set_worker_count(2);
    let sched = rt::ensure_started();
    for round in 0..4 {
        if !wait_both_parked(sched) {
            rt::shutdown();
            return 10 + round;
        }
        let arrived = atom::Atomic::<i64>::new(0);
        let ap = &arrived;
        let mut met = Vector::<bool>::new();
        met.push(false);
        met.push(false);
        let one = parallel::Options { schedule: parallel::Schedule::Dynamic, grain_size: 1 };
        parallel::chunks_mut_with(met.index_range_mut(0..2), 1, one, fn(m: []mut bool) {
            m[0] = meet(ap, 2);
        });
        if !met[0] || !met[1] {
            rt::shutdown();
            return 1 + round;
        }
    }
    if !wait_both_parked(sched) {
        rt::shutdown();
        return 19;
    }
    let both = atom::Atomic::<i64>::new(0);
    let bp = &both;
    let ok = atom::Atomic::<i64>::new(0);
    let op = &ok;
    parallel::sections(fn(s: &mut parallel::Sections) {
        s.add(fn() {
            if meet(bp, 2) {
                let _ = op.fetch_add(1, atom::MemoryOrder::Relaxed);
            }
        });
        s.add(fn() {
            if meet(bp, 2) {
                let _ = op.fetch_add(1, atom::MemoryOrder::Relaxed);
            }
        });
    });
    rt::shutdown();
    return if ok.load(atom::MemoryOrder::SeqCst) == 2 {
        0
    } else {
        9
    };
}

fn main() i32 {
    let c = stdlib::get_env("CASE").unwrap_or(String::new());
    let s = c.as_str();
    if s == "0" { return case_api(); }
    if s == "1" { return case_guided(); }
    if s == "2" { return case_wakes_second_worker(); }
    return 99;
}
)",
    );
    let r = p.native_build("-fno-prove", "main.spc");
    assert(r.ok());
    for c in 0..3 {
        let env = format("SC_LEAK_CHECK=fatal CASE={} ", c);
        let run = p.run_bin_env(&env);
        if !run.ok() {
            run.show();
        }
        assert(run.ok(), env.as_str());
    }
}

// Two chunks (grain 1) that each wait (bounded, spinning: a job cannot park) until both run: a batch
// submitted from off the pool wakes a parked worker per job, so the second chunk starts while the first
// waits. Each round first lets the workers park (the window the missed wake needed). Then the same
// through `sections`, whose two sections are two chunks (one per claim), not one inline run.
// A parallel body is copied to every worker and run from several at once, so it may not mutate a capture. The
// plain `fn(..)` bound makes the body borrow what it captures; a mutated capture is a `&mut` borrow, and a
// closure holding one is not `Sync`, so the classic data race (`|i| values.set(i, ..)`, a `&mut` capture
// shared across workers) is a compile error rather than a documented hazard.
@test
fn data_parallel_rejects_mutating_body() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import std::parallel::data as parallel;

fn main() i32 {
    let mut v = Vector::<i64>::new();
    v.push(0);
    parallel::range(0..1usize, fn(i: usize) {
        v.set(i, 1);
    });
    return 0;
}
)",
    );
    let r = p.compile("main.spc");
    assert(r.exit != 0, "a body that mutates a capture is rejected");
    assert(r.out_has("does not satisfy bound 'Sync'"), "the rejection cites the Sync bound");
}

// Programs using `launch` or `parallel for` tear down the runtime automatically when `main`
// returns (both native and C backends), while manual `shutdown()` / `try_shutdown()` remain
// idempotent and non-overridden.
@test
fn parallel_runtime_auto_shutdown_at_exit() {
    // 1. Native and C builds omitting `runtime::shutdown()` both exit cleanly under SC_LEAK_CHECK.
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import std::parallel::sync as sync;
import std::parallel::disjoint;

fn main() i32 {
    let wg = sync::WaitGroup::new();
    for _ in 0..4 {
        wg.add(1);
        let w = wg.clone();
        launch || {
            defer w.done();
        };
    }
    wg.wait();

    let mut out = Vector::<i64>::with_capacity(8);
    for _ in 0..8 { out.push(0); }
    parallel for i in 0..8 {
        out[i] = (i as i64) * 3;
    }
    if out[7] != 21 {
        return 1;
    }
    return 0;
}
)",
    );
    assert(p.native_build("", "main.spc").ok(), "native auto-shutdown build must succeed");
    if !cli::on_wasm() {
        assert(p.run_bin_env("SC_LEAK_CHECK=fatal ").ok(), "native auto-shutdown must leak nothing");
    }
    let cr = p.compile("main.spc");
    assert(cr.ok(), "C emit auto-shutdown compile must succeed");
    assert(
        p.gen_has("main.c", "__sc_parallel_runtime_auto_shutdown();"),
        "C main wrapper must call runtime auto-shutdown",
    );
    if !cli::on_wasm() && cli::has_cc() {
        assert(p.cc_build("").ok(), "C auto-shutdown build must succeed");
        assert(p.run_bin_env("SC_LEAK_CHECK=fatal ").ok(), "C auto-shutdown must leak nothing");
    }

    // 2. Explicit `runtime::shutdown()` followed by a second wave of tasks is still auto-cleaned at exit.
    let p2 = cli::proj_new();
    p2.mkfile(
        "main.spc",
        M"(import std::parallel::runtime as rt;
import std::parallel::sync as sync;

fn main() i32 {
    let wg1 = sync::WaitGroup::new();
    wg1.add(1);
    let w1 = wg1.clone();
    launch || {
        defer w1.done();
    };
    wg1.wait();
    rt::shutdown();

    let wg2 = sync::WaitGroup::new();
    wg2.add(1);
    let w2 = wg2.clone();
    launch || {
        defer w2.done();
    };
    wg2.wait();
    return 0;
}
)",
    );
    assert(p2.native_build("", "main.spc").ok(), "restart after shutdown build must succeed");
    if !cli::on_wasm() {
        assert(p2.run_bin_env("SC_LEAK_CHECK=fatal ").ok(), "restarted pool must auto-shutdown cleanly");
    }

    // 3. Explicit `try_shutdown` with `abort_on_unresponsive = false` is not overridden by the wrapper.
    if !cli::on_wasm() {
        let p3 = cli::proj_new();
        p3.mkfile(
            "main.spc",
            M"(import std::parallel::arc as arc;
import std::parallel::runtime as rt;
import std::parallel::sync as sync;

fn main() i32 {
    let started = sync::WaitGroup::new();
    started.add(1);
    let gate = arc::Arc::<sync::Mutex<i32>>::new(sync::Mutex::<i32>::new(0));
    let _guard = gate.get().lock();
    let s = started.clone();
    let g = gate.clone();
    launch || {
        rt::cancel_mask_enter();
        s.done();
        let _h = g.get().lock();
        rt::cancel_mask_exit();
    };
    started.wait();
    let mut opts = rt::ShutdownOptions::defaults();
    opts.grace_ns = 1000000;
    opts.report_unresponsive = false;
    opts.abort_on_unresponsive = false;
    let res = rt::try_shutdown(opts);
    if res.unresponsive != 1 || !rt::shutdown_attempted() {
        return 1;
    }
    return 0;
}
)",
        );
        assert(p3.native_build("", "main.spc").ok(), "try_shutdown opt-out build must succeed");
        assert(p3.run_bin_env("SC_LEAK_CHECK=0 ").ok(), "main wrapper must not abort after explicit try_shutdown");
    }
}
