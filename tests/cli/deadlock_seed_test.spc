// Runtime deadlock cycle detection (`SC_DEADLOCK_DETECT=1`, `deadlock_report`) and deterministic
// seeded scheduling (`SC_TASK_SEED=n`).
import tests::cli_harness as cli;

@test
fn deadlock_detect_reports_mutex_cycle() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import std::parallel::runtime as rt;
import std::parallel::sync as sync;
import std::parallel::arc as arc;

fn main() i32 {
    let m1 = arc::Arc::<sync::Mutex<i32>>::new(sync::Mutex::<i32>::new(1));
    let m2 = arc::Arc::<sync::Mutex<i32>>::new(sync::Mutex::<i32>::new(2));
    let bar = arc::Arc::<sync::Barrier>::new(sync::Barrier::new(2));
    let wg = sync::WaitGroup::new();
    wg.add(2);
    {
        let a = m1.clone();
        let b = m2.clone();
        let br = bar.clone();
        let w = wg.clone();
        launch fn() {
            let _g1 = a.get().lock();
            br.get().wait();
            let _g2 = b.get().lock();
            w.done();
        };
    }
    {
        let a = m1.clone();
        let b = m2.clone();
        let br = bar.clone();
        let w = wg.clone();
        launch fn() {
            let _g2 = b.get().lock();
            br.get().wait();
            let _g1 = a.get().lock();
            w.done();
        };
    }
    wg.wait();
    rt::shutdown();
    return 0;
}
)",
    );
    let b = p.native_build("", "main.spc");
    assert(b.ok(), "mutex deadlock fixture builds");
    let r = p.run_bin_env("SC_DEADLOCK_DETECT=1 ");
    assert(r.exit != 0, "deadlock detector aborts deadlocked process");
    assert(r.out_shows("deadlock detected (cycle of 2 task(s))"), "reports 2-task cycle");
    assert(r.out_shows("waiting on mutex"), "names mutex wait");
    assert(r.out_shows("held by task"), "names lock holder task");
}

@test
fn deadlock_detect_reports_channel_quiescent_deadlock() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import std::parallel::runtime as rt;
import std::parallel::sync as sync;
import std::parallel::channel as chan;

fn main() i32 {
    let c1 = chan::Channel::<i32>::bounded(1);
    let c2 = chan::Channel::<i32>::bounded(1);
    let s1 = c1.sender();
    let r1 = c1.receiver();
    let s2 = c2.sender();
    let r2 = c2.receiver();
    let wg = sync::WaitGroup::new();
    wg.add(2);
    {
        let w = wg.clone();
        launch fn() {
            let _ = r1.recv();
            let _ = s2.send(1);
            w.done();
        };
    }
    {
        let w = wg.clone();
        launch fn() {
            let _ = r2.recv();
            let _ = s1.send(2);
            w.done();
        };
    }
    wg.wait();
    rt::shutdown();
    return 0;
}
)",
    );
    let b = p.native_build("", "main.spc");
    assert(b.ok(), "channel deadlock fixture builds");
    let r = p.run_bin_env("SC_DEADLOCK_DETECT=1 ");
    assert(r.exit != 0, "channel deadlock aborts");
    assert(r.out_shows("deadlock detected"), "reports channel deadlock");
    assert(r.out_shows("waiting on channel recv"), "names channel recv");
    assert(r.out_shows("senders=1, receivers=1"), "reports honest handle counts");
}

@test
fn deadlock_detect_ignores_timed_sleep() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import std::parallel::runtime as rt;
import std::parallel::sync as sync;
import std::time;

fn main() i32 {
    let wg = sync::WaitGroup::new();
    wg.add(1);
    {
        let w = wg.clone();
        launch fn() {
            time::sleep(time::Duration::from_millis(15));
            w.done();
        };
    }
    wg.wait();
    rt::shutdown();
    return 0;
}
)",
    );
    let b = p.native_build("", "main.spc");
    assert(b.ok(), "sleep fixture builds");
    let r = p.run_bin_env("SC_DEADLOCK_DETECT=1 ");
    assert(r.ok(), "timed sleep never triggers false-positive deadlock");
}

@test
fn task_seed_replays_identical_interleaving_and_explores_orders() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import std::parallel::runtime as rt;
import std::parallel::sync as sync;
import std::parallel::arc as arc;

fn main() i32 {
    let log = arc::Arc::<sync::Mutex<String>>::new(sync::Mutex::<String>::new(String::new()));
    let wg = sync::WaitGroup::new();
    wg.add(6);
    for t in 0..6 {
        let l = log.clone();
        let w = wg.clone();
        launch fn() {
            for _step in 0..4 {
                rt::yield_now();
                let mut g = l.get().lock();
                g.get_mut().push_i64(t);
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
    let b = p.native_build("", "main.spc");
    assert(b.ok(), "seeded scheduler fixture builds");

    // Identical seed replays byte-for-byte identically.
    let a1 = p.run_bin_env("SC_TASK_SEED=42 ");
    let a2 = p.run_bin_env("SC_TASK_SEED=42 ");
    assert(a1.ok() && a2.ok(), "seed 42 runs succeed");
    assert(a1.text() == a2.text(), "same SC_TASK_SEED replays exact same interleaving");

    // Different seeds produce at least two distinct schedules across a small sweep.
    let mut saw_diff = false;
    for seed in 1..9 {
        let env = format("SC_TASK_SEED={} ", seed);
        let r = p.run_bin_env(&env);
        assert(r.ok(), "seeded run succeeds");
        if r.text() != a1.text() {
            saw_diff = true;
            break;
        }
    }
    assert(saw_diff, "different SC_TASK_SEED values explore distinct interleavings");
}
