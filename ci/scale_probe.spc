import std::parallel::runtime as rt;
import std::parallel::sync;
import std::parallel::channel;
import std::parallel::io;
import std::parallel::blocking;
import std::parallel::atomics as atomics;
import std::parallel::arc;
import std::net;
import std::time;
import sc_io;
import sc_runtime;

@platform(macos | linux)
extern "C" "unistd.h" {
    fn pipe(fds: *mut i32) i32;
}

@platform(macos | linux)
extern "C" "sys/socket.h" {
    fn socketpair(domain: i32, ty: i32, proto: i32, sv: *mut i32) i32;
}

@platform(macos | linux)
fn make_nb_pipe() (i32, i32) {
    let mut fds: [i32; 2] = [0, 0];
    assert(unsafe pipe(&mut fds[0]) == 0, "pipe failed");
    assert(unsafe sc_io::sc_io_set_nonblocking(fds[0]) == 0, "nonblock r");
    assert(unsafe sc_io::sc_io_set_nonblocking(fds[1]) == 0, "nonblock w");
    return (fds[0], fds[1]);
}

@platform(macos | linux)
fn make_nb_sockpair() (i32, i32) {
    let mut fds: [i32; 2] = [0, 0];
    assert(unsafe socketpair(1, 1, 0, &mut fds[0]) == 0, "socketpair failed");
    assert(unsafe sc_io::sc_io_set_nonblocking(fds[0]) == 0, "nonblock s0");
    assert(unsafe sc_io::sc_io_set_nonblocking(fds[1]) == 0, "nonblock s1");
    return (fds[0], fds[1]);
}

@platform(macos | linux)
fn read_exact_fd(fd: i32, buf: []mut u8) bool {
    let mut got: usize = 0;
    while got < buf.len() {
        let n = io::read(fd, buf[got..buf.len()]);
        if n <= 0 {
            return false;
        }
        got = got + n as usize;
    }
    return true;
}

@platform(windows)
fn read_exact_tcp(s: &net::TcpStream, buf: []mut u8) bool {
    let mut got: usize = 0;
    while got < buf.len() {
        let n = s.read(buf[got..buf.len()]);
        if n <= 0 {
            return false;
        }
        got = got + n as usize;
    }
    return true;
}

@platform(windows)
fn write_all_tcp(s: &net::TcpStream, buf: []u8) bool {
    let mut sent: usize = 0;
    while sent < buf.len() {
        let n = s.write(buf[sent..buf.len()]);
        if n <= 0 {
            return false;
        }
        sent = sent + n as usize;
    }
    return true;
}

fn report(name: str, dt_ns: u64, detail: str) {
    let ms = dt_ns as f64 / 1000000.0;
    println("SCALE {} {:.2} ms {}", name, ms, detail);
}

// --- Category A: Non-I/O (all platforms) ---

fn bench_a1_burst_50k() {
    let n: usize = 50000;
    let wg = sync::WaitGroup::new();
    let counter = arc::Arc::<atomics::Atomic<u64>>::new(atomics::Atomic::<u64>::new(0));
    let t0 = sc_runtime::sc_rt_now_ns();
    wg.add(n as i64);
    for _i in 0..n {
        let w = wg.clone();
        let c = counter.clone();
        launch || {
            let _ = c.get().fetch_add(1, atomics::MemoryOrder::Relaxed);
            w.done();
        };
    }
    wg.wait();
    let dt = sc_runtime::sc_rt_now_ns() - t0;
    assert(counter.get().load(atomics::MemoryOrder::Acquire) == n as u64, "A1 mismatch");
    report("A1_nonio_burst_50k", dt, "50k tasks");
}

fn skynet(num: u64, size: u64, div: u64, out: &channel::Sender<u64>) {
    if size == 1 {
        let _ = out.send(num);
        return;
    }
    let sub = size / div;
    let ch = channel::Channel::<u64>::bounded(div as usize);
    let rx = ch.receiver();
    for i in 0..div {
        let tx = ch.sender();
        let child_num = num + i * sub;
        launch || {
            skynet(child_num, sub, div, &tx);
        };
    }
    let mut sum: u64 = 0;
    for _i in 0..div {
        sum = sum + rx.recv().unwrap();
    }
    let _ = out.send(sum);
}

fn bench_a2_skynet_100k() {
    let ch = channel::Channel::<u64>::bounded(1);
    let tx = ch.sender();
    let rx = ch.receiver();
    let t0 = sc_runtime::sc_rt_now_ns();
    launch || {
        skynet(0, 100000, 10, &tx);
    };
    let sum = rx.recv().unwrap();
    let dt = sc_runtime::sc_rt_now_ns() - t0;
    assert(sum == 4999950000u64, "A2 skynet sum mismatch");
    report("A2_nonio_skynet_100k", dt, "100k leaves");
}

fn bench_a3_whispers_20k() {
    let n: usize = 20000;
    let t0 = sc_runtime::sc_rt_now_ns();
    let first = channel::Channel::<u64>::bounded(1);
    let first_tx = first.sender();
    let mut prev_rx = first.receiver();
    for _i in 0..n {
        let next = channel::Channel::<u64>::bounded(1);
        let next_tx = next.sender();
        let my_rx = prev_rx;
        launch || {
            let v = my_rx.recv().unwrap();
            let _ = next_tx.send(v + 1);
        };
        prev_rx = next.receiver();
    }
    let _ = first_tx.send(1);
    let got = prev_rx.recv().unwrap();
    let dt = sc_runtime::sc_rt_now_ns() - t0;
    assert(got == n as u64 + 1, "A3 whispers mismatch");
    report("A3_nonio_whispers_20k", dt, "20k live");
}

fn bench_a4_timers_20k() {
    let n: usize = 20000;
    let wg = sync::WaitGroup::new();
    let done = arc::Arc::<atomics::Atomic<u64>>::new(atomics::Atomic::<u64>::new(0));
    let t0 = sc_runtime::sc_rt_now_ns();
    wg.add(n as i64);
    for i in 0..n {
        let w = wg.clone();
        let d = done.clone();
        let us = (i % 50) as u64 * 100 + 1000;
        launch || {
            time::sleep(time::Duration::from_micros(us));
            let _ = d.get().fetch_add(1, atomics::MemoryOrder::Relaxed);
            w.done();
        };
    }
    wg.wait();
    let dt = sc_runtime::sc_rt_now_ns() - t0;
    assert(done.get().load(atomics::MemoryOrder::Acquire) == n as u64, "A4 timers mismatch");
    report("A4_nonio_timers_20k", dt, "20k timers");
}

fn bench_a5_mpmc_storm_200k() {
    let producers: usize = 32;
    let consumers: usize = 32;
    let per_prod: usize = 6250; // 200,000 msgs
    let total: u64 = (producers * per_prod) as u64;
    let ch = channel::Channel::<u64>::bounded(64);
    let wg_p = sync::WaitGroup::new();
    let wg_c = sync::WaitGroup::new();
    let cnt = arc::Arc::<atomics::Atomic<u64>>::new(atomics::Atomic::<u64>::new(0));
    let t0 = sc_runtime::sc_rt_now_ns();
    wg_c.add(consumers as i64);
    for _c in 0..consumers {
        let rx = ch.receiver();
        let wc = wg_c.clone();
        let s = cnt.clone();
        launch || {
            let mut local: u64 = 0;
            while let Some(_v) = rx.recv() {
                local = local + 1;
            }
            let _ = s.get().fetch_add(local, atomics::MemoryOrder::Relaxed);
            wc.done();
        };
    }
    {
        let _hold_tx = ch.sender();
        wg_p.add(producers as i64);
        for _p in 0..producers {
            let tx = ch.sender();
            let wp = wg_p.clone();
            launch || {
                for k in 0..per_prod {
                    switch tx.send(k as u64 & 255) {
                        channel::SendResult::Sent => {},
                        _ => {
                            assert(false, "A5 send failed");
                        },
                    }
                }
                wp.done();
            };
        }
        wg_p.wait();
    }
    wg_c.wait();
    let dt = sc_runtime::sc_rt_now_ns() - t0;
    assert(cnt.get().load(atomics::MemoryOrder::Acquire) == total, "A5 mpmc mismatch");
    report("A5_nonio_mpmc_storm_200k", dt, "32p/32c cap64");
}

// --- Category B & C: POSIX (Linux / macOS) ---

@platform(macos | linux)
fn bench_io_and_mixed() {
    // B1: 512 pipe pairs x 40 round-trips = 20,480 rt
    {
        let pairs: usize = 512;
        let rounds: usize = 40;
        let wg = sync::WaitGroup::new();
        let t0 = sc_runtime::sc_rt_now_ns();
        wg.add((pairs * 2) as i64);
        for _i in 0..pairs {
            let (r1, w1) = make_nb_pipe();
            let (r2, w2) = make_nb_pipe();
            let wa = wg.clone();
            let wb = wg.clone();
            launch || {
                let mut buf: [u8; 32] = [0; 32];
                for _r in 0..rounds {
                    assert(read_exact_fd(r1, buf[0..32]), "B1 srv read");
                    assert(io::write(w2, buf[0..32]) == 32, "B1 srv write");
                }
                io::close(r1);
                io::close(w2);
                wa.done();
            };
            launch || {
                let mut send_b: [u8; 32] = [0x5A; 32];
                let mut recv_b: [u8; 32] = [0; 32];
                for _r in 0..rounds {
                    assert(io::write(w1, send_b[0..32]) == 32, "B1 cli write");
                    assert(read_exact_fd(r2, recv_b[0..32]), "B1 cli read");
                    send_b[0] = recv_b[0];
                }
                io::close(w1);
                io::close(r2);
                wb.done();
            };
        }
        wg.wait();
        let dt = sc_runtime::sc_rt_now_ns() - t0;
        report("B1_io_pipe_echo_512", dt, "20480 rt");
    }

    // B2: 256 unix socketpairs x 40 round-trips = 10,240 rt
    {
        let pairs: usize = 256;
        let rounds: usize = 40;
        let wg = sync::WaitGroup::new();
        let t0 = sc_runtime::sc_rt_now_ns();
        wg.add((pairs * 2) as i64);
        for _i in 0..pairs {
            let (s0, s1) = make_nb_sockpair();
            let wa = wg.clone();
            let wb = wg.clone();
            launch || {
                let mut buf: [u8; 64] = [0; 64];
                for _r in 0..rounds {
                    assert(read_exact_fd(s0, buf[0..64]), "B2 srv read");
                    assert(io::write(s0, buf[0..64]) == 64, "B2 srv write");
                }
                io::close(s0);
                wa.done();
            };
            launch || {
                let mut send_b: [u8; 64] = [0x3C; 64];
                let mut recv_b: [u8; 64] = [0; 64];
                for _r in 0..rounds {
                    assert(io::write(s1, send_b[0..64]) == 64, "B2 cli write");
                    assert(read_exact_fd(s1, recv_b[0..64]), "B2 cli read");
                    send_b[0] = recv_b[0];
                }
                io::close(s1);
                wb.done();
            };
        }
        wg.wait();
        let dt = sc_runtime::sc_rt_now_ns() - t0;
        report("B2_io_sock_echo_256", dt, "10240 rt");
    }

    // B3: C10K shape (1024 idle pipes + 64 active echo pairs x 50 rt)
    {
        let idle_n: usize = 1024;
        let active_n: usize = 64;
        let rounds: usize = 50;
        let mut w_fds = Vector::<i32>::with_capacity(idle_n);
        let wg_idle = sync::WaitGroup::new();
        let ready = sync::WaitGroup::new();
        let t0 = sc_runtime::sc_rt_now_ns();
        wg_idle.add(idle_n as i64);
        ready.add(idle_n as i64);
        for _i in 0..idle_n {
            let (r, w) = make_nb_pipe();
            w_fds.push(w);
            let wi = wg_idle.clone();
            let rd = ready.clone();
            launch || {
                rd.done();
                let mut b: [u8; 1] = [0];
                let _ = io::read(r, b[0..1]);
                io::close(r);
                wi.done();
            };
        }
        ready.wait();
        let wg_act = sync::WaitGroup::new();
        wg_act.add((active_n * 2) as i64);
        for _i in 0..active_n {
            let (s0, s1) = make_nb_sockpair();
            let wa = wg_act.clone();
            let wb = wg_act.clone();
            launch || {
                let mut buf: [u8; 64] = [0; 64];
                for _r in 0..rounds {
                    assert(read_exact_fd(s0, buf[0..64]), "B3 srv");
                    assert(io::write(s0, buf[0..64]) == 64, "B3 srv w");
                }
                io::close(s0);
                wa.done();
            };
            launch || {
                let buf: [u8; 64] = [7; 64];
                let mut rbuf: [u8; 64] = [0; 64];
                for _r in 0..rounds {
                    assert(io::write(s1, buf[0..64]) == 64, "B3 cli w");
                    assert(read_exact_fd(s1, rbuf[0..64]), "B3 cli r");
                }
                io::close(s1);
                wb.done();
            };
        }
        wg_act.wait();
        let one: [u8; 1] = [1];
        for i in 0..idle_n {
            let fd = *w_fds.at(i);
            let _ = io::write(fd, one[0..1]);
            io::close(fd);
        }
        wg_idle.wait();
        let dt = sc_runtime::sc_rt_now_ns() - t0;
        report("B3_io_c10k_1k_idle+64_act", dt, "1024 idle + 3200 rt");
    }

    // C1: Mixed 128 active echo pairs alongside 20k CPU coroutines
    {
        let io_pairs: usize = 128;
        let io_rounds: usize = 40;
        let cpu_tasks: usize = 20000;
        let wg = sync::WaitGroup::new();
        let acc = arc::Arc::<atomics::Atomic<u64>>::new(atomics::Atomic::<u64>::new(0));
        let t0 = sc_runtime::sc_rt_now_ns();
        wg.add((io_pairs * 2 + cpu_tasks) as i64);
        for _i in 0..io_pairs {
            let (s0, s1) = make_nb_sockpair();
            let wa = wg.clone();
            let wb = wg.clone();
            launch || {
                let mut buf: [u8; 32] = [0; 32];
                for _r in 0..io_rounds {
                    assert(read_exact_fd(s0, buf[0..32]), "C1 srv");
                    assert(io::write(s0, buf[0..32]) == 32, "C1 srv w");
                }
                io::close(s0);
                wa.done();
            };
            launch || {
                let buf: [u8; 32] = [9; 32];
                let mut rbuf: [u8; 32] = [0; 32];
                for _r in 0..io_rounds {
                    assert(io::write(s1, buf[0..32]) == 32, "C1 cli w");
                    assert(read_exact_fd(s1, rbuf[0..32]), "C1 cli r");
                }
                io::close(s1);
                wb.done();
            };
        }
        for k in 0..cpu_tasks {
            let w = wg.clone();
            let a = acc.clone();
            launch || {
                let mut x: u64 = k as u64 + 1;
                for _j in 0..64 {
                    x = x.wrapping_mul(6364136223846793005u64).wrapping_add(1);
                }
                let _ = a.get().fetch_add(x & 15, atomics::MemoryOrder::Relaxed);
                w.done();
            };
        }
        wg.wait();
        let dt = sc_runtime::sc_rt_now_ns() - t0;
        assert(acc.get().load(atomics::MemoryOrder::Acquire) > 0, "C1 cpu");
        report("C1_mixed_io+cpu_20k", dt, "128 io + 20k cpu");
    }

    // C2: Mixed pipe I/O -> blocking pool -> bounded MPMC channel -> sink
    {
        let pipes: usize = 64;
        let msgs: usize = 40;
        let ch = channel::Channel::<u64>::bounded(64);
        let wg_p = sync::WaitGroup::new();
        let wg_c = sync::WaitGroup::new();
        let got = arc::Arc::<atomics::Atomic<u64>>::new(atomics::Atomic::<u64>::new(0));
        let t0 = sc_runtime::sc_rt_now_ns();
        wg_c.add(8);
        for _c in 0..8usize {
            let rx = ch.receiver();
            let wc = wg_c.clone();
            let g = got.clone();
            launch || {
                let mut cnt: u64 = 0;
                while let Some(_v) = rx.recv() {
                    cnt = cnt + 1;
                }
                let _ = g.get().fetch_add(cnt, atomics::MemoryOrder::Relaxed);
                wc.done();
            };
        }
        {
            let _hold_tx = ch.sender();
            wg_p.add((pipes * 2) as i64);
            for p in 0..pipes {
                let (r, w) = make_nb_pipe();
                let tx = ch.sender();
                let wa = wg_p.clone();
                let wb = wg_p.clone();
                launch || {
                    let b: [u8; 8] = [1, 2, 3, 4, 5, 6, 7, 8];
                    for _m in 0..msgs {
                        assert(io::write(w, b[0..8]) == 8, "C2 w");
                    }
                    io::close(w);
                    wa.done();
                };
                launch || {
                    let mut b: [u8; 8] = [0; 8];
                    for m in 0..msgs {
                        assert(read_exact_fd(r, b[0..8]), "C2 r");
                        let v = p as u64 + m as u64 + b[0] as u64;
                        let res = blocking::call(
                            fn() u64 {
                                return v.wrapping_mul(31).wrapping_add(7);
                            },
                        );
                        switch tx.send(res) {
                            channel::SendResult::Sent => {},
                            _ => {
                                assert(false, "C2 send failed");
                            },
                        }
                    }
                    io::close(r);
                    wb.done();
                };
            }
            wg_p.wait();
        }
        wg_c.wait();
        let dt = sc_runtime::sc_rt_now_ns() - t0;
        let got_n = got.get().load(atomics::MemoryOrder::Acquire);
        if got_n != (pipes * msgs) as u64 {
            println("C2 MISMATCH got={} want={}", got_n, (pipes * msgs) as u64);
        }
        assert(got_n == (pipes * msgs) as u64, "C2 count");
        report("C2_mixed_io+blocking+chan", dt, "2560 ops");
    }
}

// --- Category B & C: Windows (TCP <= FD_SETSIZE + blocking/channel) ---

@platform(windows)
fn bench_io_and_mixed() {
    // B2: 16 concurrent TCP echo pairs (32 sockets < FD_SETSIZE=64) x 200 rt = 3,200 rt
    {
        let pairs: usize = 16;
        let rounds: usize = 200;
        let listener = net::TcpListener::bind("127.0.0.1", 0).unwrap();
        let port = listener.port();
        let wg = sync::WaitGroup::new();
        let t0 = sc_runtime::sc_rt_now_ns();
        wg.add((pairs * 2) as i64);
        for _i in 0..pairs {
            let cli = net::TcpStream::connect("127.0.0.1", port).unwrap();
            let srv = listener.accept().unwrap();
            let wa = wg.clone();
            let wb = wg.clone();
            launch || {
                let mut buf: [u8; 64] = [0; 64];
                for _r in 0..rounds {
                    assert(read_exact_tcp(&srv, buf[0..64]), "B2 srv r");
                    assert(write_all_tcp(&srv, buf[0..64]), "B2 srv w");
                }
                wa.done();
            };
            launch || {
                let mut send_b: [u8; 64] = [0x3C; 64];
                let mut recv_b: [u8; 64] = [0; 64];
                for _r in 0..rounds {
                    assert(write_all_tcp(&cli, send_b[0..64]), "B2 cli w");
                    assert(read_exact_tcp(&cli, recv_b[0..64]), "B2 cli r");
                    send_b[0] = recv_b[0];
                }
                wb.done();
            };
        }
        wg.wait();
        let dt = sc_runtime::sc_rt_now_ns() - t0;
        report("B2_io_tcp_echo_16", dt, "3200 rt");
    }

    // C1: Mixed 16 TCP echo pairs alongside 20k CPU coroutines
    {
        let pairs: usize = 16;
        let rounds: usize = 100;
        let cpu_tasks: usize = 20000;
        let listener = net::TcpListener::bind("127.0.0.1", 0).unwrap();
        let port = listener.port();
        let wg = sync::WaitGroup::new();
        let acc = arc::Arc::<atomics::Atomic<u64>>::new(atomics::Atomic::<u64>::new(0));
        let t0 = sc_runtime::sc_rt_now_ns();
        wg.add((pairs * 2 + cpu_tasks) as i64);
        for _i in 0..pairs {
            let cli = net::TcpStream::connect("127.0.0.1", port).unwrap();
            let srv = listener.accept().unwrap();
            let wa = wg.clone();
            let wb = wg.clone();
            launch || {
                let mut buf: [u8; 32] = [0; 32];
                for _r in 0..rounds {
                    assert(read_exact_tcp(&srv, buf[0..32]), "C1 srv r");
                    assert(write_all_tcp(&srv, buf[0..32]), "C1 srv w");
                }
                wa.done();
            };
            launch || {
                let buf: [u8; 32] = [9; 32];
                let mut rbuf: [u8; 32] = [0; 32];
                for _r in 0..rounds {
                    assert(write_all_tcp(&cli, buf[0..32]), "C1 cli w");
                    assert(read_exact_tcp(&cli, rbuf[0..32]), "C1 cli r");
                }
                wb.done();
            };
        }
        for k in 0..cpu_tasks {
            let w = wg.clone();
            let a = acc.clone();
            launch || {
                let mut x: u64 = k as u64 + 1;
                for _j in 0..64 {
                    x = x.wrapping_mul(6364136223846793005u64).wrapping_add(1);
                }
                let _ = a.get().fetch_add(x & 15, atomics::MemoryOrder::Relaxed);
                w.done();
            };
        }
        wg.wait();
        let dt = sc_runtime::sc_rt_now_ns() - t0;
        assert(acc.get().load(atomics::MemoryOrder::Acquire) > 0, "C1 cpu");
        report("C1_mixed_tcp+cpu_20k", dt, "16 tcp + 20k cpu");
    }

    // C2: Mixed blocking pool -> bounded MPMC channel -> sink
    {
        let workers: usize = 64;
        let msgs: usize = 40;
        let ch = channel::Channel::<u64>::bounded(64);
        let wg_p = sync::WaitGroup::new();
        let wg_c = sync::WaitGroup::new();
        let got = arc::Arc::<atomics::Atomic<u64>>::new(atomics::Atomic::<u64>::new(0));
        let t0 = sc_runtime::sc_rt_now_ns();
        wg_c.add(8);
        for _c in 0..8usize {
            let rx = ch.receiver();
            let wc = wg_c.clone();
            let g = got.clone();
            launch || {
                let mut cnt: u64 = 0;
                while let Some(_v) = rx.recv() {
                    cnt = cnt + 1;
                }
                let _ = g.get().fetch_add(cnt, atomics::MemoryOrder::Relaxed);
                wc.done();
            };
        }
        {
            let _hold_tx = ch.sender();
            wg_p.add(workers as i64);
            for p in 0..workers {
                let tx = ch.sender();
                let wa = wg_p.clone();
                launch || {
                    for m in 0..msgs {
                        let v = p as u64 + m as u64 + 1;
                        let res = blocking::call(
                            fn() u64 {
                                return v.wrapping_mul(31).wrapping_add(7);
                            },
                        );
                        switch tx.send(res) {
                            channel::SendResult::Sent => {},
                            _ => {
                                assert(false, "C2 send failed");
                            },
                        }
                    }
                    wa.done();
                };
            }
            wg_p.wait();
        }
        wg_c.wait();
        let dt = sc_runtime::sc_rt_now_ns() - t0;
        assert(got.get().load(atomics::MemoryOrder::Acquire) == (workers * msgs) as u64, "C2 count");
        report("C2_mixed_blocking+chan", dt, "2560 ops");
    }
}

fn main() i32 {
    bench_a1_burst_50k();
    bench_a2_skynet_100k();
    bench_a3_whispers_20k();
    bench_a4_timers_20k();
    bench_a5_mpmc_storm_200k();
    bench_io_and_mixed();
    io::shutdown();
    blocking::shutdown();
    rt::shutdown();
    return 0;
}
