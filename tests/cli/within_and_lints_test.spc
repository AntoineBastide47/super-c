// Scoped deadlines (`task::within`), deadline inheritance across spawned children, and the
// concurrency lints (unbounded wait in `Free::free`, loop arm ignoring wait cancellation/close).
import tests::cli_harness as cli;

@test
fn within_bounds_channel_sleep_nested_and_spawned_children() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import std::parallel::runtime as rt;
import std::parallel::channel as chan;
import std::parallel::task as task;
import std::parallel::sync as sync;
import std::parallel::arc as arc;
import std::time;

fn main() i32 {
    let ch = chan::Channel::<i32>::bounded(1);
    let _tx = ch.sender();
    let rx = ch.receiver();

    // 1. Channel recv inside within returns None when deadline expires.
    let r1 = task::within(time::Duration::from_millis(25), || {
        return rx.recv();
    });
    if r1.is_some() {
        return 1;
    }

    // 2. Nested within takes min(outer, inner): outer 25ms caps inner 2s.
    let t0 = time::deadline_in(time::Duration::from_millis(500));
    let r2 = task::within(time::Duration::from_millis(25), || {
        return task::within(time::Duration::from_secs(2), || {
            return rx.recv();
        });
    });
    if r2.is_some() || time::remaining_ns(t0) == 0 {
        return 2;
    }

    // 3. Sleep inside within stops at the scoped deadline.
    let t1 = time::deadline_in(time::Duration::from_millis(500));
    task::within(time::Duration::from_millis(25), || {
        time::sleep(time::Duration::from_secs(5));
    });
    if time::remaining_ns(t1) == 0 {
        return 3;
    }

    // 4. Child task spawned inside within inherits the scoped deadline.
    let got = arc::Arc::<sync::Mutex<i32>>::new(sync::Mutex::<i32>::new(-1));
    let wg = sync::WaitGroup::new();
    wg.add(1);
    let t2 = time::deadline_in(time::Duration::from_millis(600));
    task::within(time::Duration::from_millis(30), || {
        let rx2 = rx.clone();
        let g = got.clone();
        let w = wg.clone();
        launch fn() {
            let v = rx2.recv();
            let mut m = g.get().lock();
            *m.get_mut() = if v.is_none() { 0 } else { 99 };
            w.done();
        };
    });
    wg.wait();
    let final_m = got.get().lock();
    if *final_m.get() != 0 || time::remaining_ns(t2) == 0 {
        return 4;
    }

    rt::shutdown();
    return 0;
}
)",
    );
    let b = p.native_build("", "main.spc");
    assert(b.ok(), "within fixture builds");
    assert_eq(p.run_bin(), 0);
}

@test
fn concurrency_lints_flag_free_wait_and_cancel_spin_and_accept_clean_code() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile(
        "src/main.spc",
        M"(import std::parallel::channel as chan;

struct BadDrop {
    tx: chan::Sender<i32>,
}

extend BadDrop as Free {
    pub fn free(self: &mut BadDrop) {
        let _ = self.tx.send(1);
    }
}

fn bad_loop(rx: &chan::Receiver<i32>) {
    loop {
        switch rx.recv() {
            Some(v) => {
                if v == 0 {
                    break;
                }
            },
            None => {
                let _x = 1;
            },
        }
    }
}

fn main() i32 {
    let ch = chan::Channel::<i32>::bounded(1);
    let bd = BadDrop { tx: ch.sender() };
    let rx = ch.receiver();
    if false {
        bad_loop(&rx);
    }
    let _ = bd;
    return 0;
}
)",
    );
    let root = p.dir();
    let bad = cli::superc_in(root, "lint");
    assert_eq(bad.exit, 1);
    assert(bad.out_shows("unbounded blocking wait 'send' inside Free::free"), "flags Free::free wait");
    assert(bad.out_shows("loop arm matches 'None' from a blocking wait"), "flags cancel/close spin loop");

    // Clean version using `try_send` in `Free::free` and `break` on `None` passes cleanly.
    p.mkfile(
        "src/main.spc",
        M"(import std::parallel::channel as chan;

struct GoodDrop {
    tx: chan::Sender<i32>,
}

extend GoodDrop as Free {
    pub fn free(self: &mut GoodDrop) {
        let _ = self.tx.try_send(1);
    }
}

fn good_loop(rx: &chan::Receiver<i32>) {
    let mut running = true;
    while running {
        switch rx.recv() {
            Some(v) => {
                if v == 0 {
                    running = false;
                }
            },
            None => {
                running = false;
            },
        }
    }
}

fn main() i32 {
    let ch = chan::Channel::<i32>::bounded(1);
    let gd = GoodDrop { tx: ch.sender() };
    let rx = ch.receiver();
    if rx.try_recv().is_some() {
        good_loop(&rx);
    }
    let _ = gd;
    return 0;
}
)",
    );
    let ok = cli::superc_in(root, "lint");
    assert(ok.ok(), "clean try_send and condition-updating loop pass lint");
}

@test
fn drop_wait_ms_bounds_masked_destructor_wait() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import std::parallel::runtime as rt;
import std::parallel::channel as chan;
import std::parallel::task as task;
import std::time;

struct BlockingDrop {
    rx: chan::Receiver<i32>,
}

extend BlockingDrop as Free {
    pub fn free(self: &mut BlockingDrop) {
        let _ = self.rx.recv();
    }
}

fn main() i32 {
    let ch = chan::Channel::<i32>::bounded(1);
    let _tx = ch.sender();
    let rx = ch.receiver();
    let mut g = task::TaskGroup::new();
    g.spawn(move || {
        let _guard = BlockingDrop { rx: rx.clone() };
        time::sleep(time::Duration::from_secs(5));
    });
    time::sleep(time::Duration::from_millis(20));
    g.cancel();
    let _ = g.join();
    rt::shutdown();
    return 0;
}
)",
    );
    let b = p.native_build("", "main.spc");
    assert(b.ok(), "drop_wait_ms fixture builds");
    let r = p.run_bin_env("SC_DROP_WAIT_MS=40 ");
    assert(r.exit != 0, "SC_DROP_WAIT_MS aborts stuck destructor");
    assert(r.out_shows("destructor wait exceeded SC_DROP_WAIT_MS"), "reports SC_DROP_WAIT_MS");
}
