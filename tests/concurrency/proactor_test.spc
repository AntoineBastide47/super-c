// Completion-based async I/O tests: per-worker `io_uring` (Linux), native IOCP (Windows),
// `kqueue` + blocking pool (macOS/iOS), `AsyncFile`, `IoBatch`, `IoRing` (fixed buffers, fixed
// files, provided buffer rings, multishot accept/recv), `send_zc`, `splice`, cancellation safety,
// and high-concurrency TCP echoing.

import std::parallel::runtime as rt;
import std::parallel::io as io;
import std::parallel::ring as ring;
import std::parallel::blocking as blocking;
import std::parallel::sync as sync;
import std::parallel::task as task;
import std::parallel::arc as arc;
import std::parallel::atomics as atomics;
import std::net as net;
import std::time as time;
import std::platform::process;
import std::platform::fs as fs;
import std::platform::batch_fs as bfs;
import tests::concurrency::parallel_harness as ph;
import tests::platform::platform_harness as plh;

@platform(!windows)
import unistd;

fn finish() {
    assert_eq(io::pending_waits(), 0usize);
    io::shutdown();
    blocking::shutdown();
    rt::shutdown();
}

@platform(macos | ios)
fn check_platform_backend(name: str, caps: io::IoCaps) {
    assert_eq(name, "kqueue");
    assert(caps.async_files, "macOS supports async files via blocking pool");
}

@platform(linux)
fn check_platform_backend(name: str, caps: io::IoCaps) {
    assert(name == "io_uring" || name == "epoll", "Linux backend is io_uring or epoll");
    if name == "io_uring" {
        assert(caps.per_worker_rings, "io_uring enables per-worker rings");
        assert(caps.async_files, "io_uring enables native async files");
        assert(caps.fixed_buffers, "io_uring enables fixed buffers");
        assert(caps.fixed_files, "io_uring enables fixed files");
    }
}

@platform(windows)
fn check_platform_backend(name: str, caps: io::IoCaps) {
    assert(name == "iocp" || name == "wsapoll", "Windows backend is iocp or wsapoll");
    if name == "iocp" {
        assert(caps.async_files, "IOCP enables overlapped async files");
    }
}

@platform(android | wasm)
fn check_platform_backend(_name: str, _caps: io::IoCaps) {}

@test
fn proactor_backend_and_caps_are_consistent() {
    let name = io::backend_name();
    let caps = io::capabilities();
    check_platform_backend(name, caps);
    finish();
}

@test
fn async_file_concurrent_positional_io_and_sync() {
    let sc = plh::scratch();
    let path = sc.at("async_pos.bin");
    rt::set_worker_count(4);
    let wg = sync::WaitGroup::new();
    wg.add(1);
    let w = wg.clone();
    let p_str = path.clone();
    launch || {
        defer w.done();
        let mut f = ring::AsyncFile::create(&p_str).unwrap();
        let block: usize = 4096;
        let blocks: usize = 16;
        let mut init_buf = Vector::<u8>::with_capacity(block);
        for b in 0..block {
            init_buf.push((b & 0xFF) as u8);
        }
        for i in 0..blocks {
            init_buf[0] = (i as u8).wrapping_mul(17);
            let _ = f.write_all_at((i * block) as u64, &init_buf).unwrap();
        }
        let _ = f.fdatasync().unwrap();
        let sz = f.size().unwrap();
        assert_eq(sz, (block * blocks) as u64);
        f.close();

        // Concurrent positional reads across 8 coroutines.
        let rwg = sync::WaitGroup::new();
        rwg.add(8);
        let ok_cnt = arc::Arc::<atomics::Atomic<i64>>::new(atomics::Atomic::<i64>::new(0));
        for tid in 0..8usize {
            let rw = rwg.clone();
            let oc = ok_cnt.clone();
            let pp = p_str.clone();
            launch || {
                defer rw.done();
                let rf = ring::AsyncFile::open_read(&pp).unwrap();
                let mut rbuf = Vector::<u8>::with_capacity(block);
                rbuf.resize_default(block);
                for step in 0..4usize {
                    let idx = (tid * 2 + step) % blocks;
                    let got = rf.read_at((idx * block) as u64, &mut rbuf).unwrap();
                    assert_eq(got, block);
                    assert_eq(rbuf[0], (idx as u8).wrapping_mul(17));
                    assert_eq(rbuf[123], 123u8);
                }
                let _ = oc.get().fetch_add(1, atomics::MemoryOrder::Release);
            };
        }
        assert(rwg.wait_timeout(time::Duration::from_secs(15)), "all async file readers complete");
        assert_eq(ok_cnt.get().load(atomics::MemoryOrder::Acquire), 8);
    };
    assert(wg.wait_timeout(time::Duration::from_secs(20)), "async file test finishes");
    finish();
}

@test
fn io_batch_pipelined_file_writes_and_reads() {
    let sc = plh::scratch();
    let path = sc.at("batch.bin");
    rt::set_worker_count(2);
    let wg = sync::WaitGroup::new();
    wg.add(1);
    let w = wg.clone();
    let p_str = path.clone();
    launch || {
        defer w.done();
        let f = ring::AsyncFile::create(&p_str).unwrap();
        let count: usize = 32;
        let stride: usize = 512;
        let mut wslab = Vector::<u8>::with_capacity(count * stride);
        wslab.resize_default(count * stride);
        for i in 0..count {
            for j in 0..stride {
                wslab[i * stride + j] = (i * 31 + j & 0xFF) as u8;
            }
        }
        let mut wb = ring::IoBatch::with_capacity(count + 1);
        for i in 0..count {
            wb.push_write_at(&f, (i * stride) as u64, wslab.index_range(i * stride..(i + 1) * stride));
        }
        wb.push_fsync(&f, true);
        let wres = wb.submit_and_wait();
        assert_eq(wres.len(), count + 1);
        for i in 0..count {
            assert_eq(*wres.at(i), stride as isize);
        }
        assert_eq(*wres.at(count), 0isize);

        let mut rslab = Vector::<u8>::with_capacity(count * stride);
        rslab.resize_default(count * stride);
        let mut rb = ring::IoBatch::with_capacity(count);
        for i in 0..count {
            // Read in reverse order to exercise non-sequential offsets.
            let rev = count - 1 - i;
            rb.push_read_at(&f, (rev * stride) as u64, rslab.index_range_mut(rev * stride..(rev + 1) * stride));
        }
        let rres = rb.submit_and_wait();
        assert_eq(rres.len(), count);
        for i in 0..count {
            assert_eq(*rres.at(i), stride as isize);
        }
        for k in 0..count * stride {
            assert_eq(rslab[k], wslab[k]);
        }
    };
    assert(wg.wait_timeout(time::Duration::from_secs(15)), "batch test finishes");
    finish();
}

// Takes a raw pointer because `ring` already holds an alias to `b1` via `register_buffers`;
// passing `[]mut u8` alongside `&mut ring` would violate `noalias` during `read_fixed_both`.
@platform(!windows)
fn test_fixed_file_read(ring: &mut ring::IoRing, f: &ring::AsyncFile, b1: *mut u8) {
    let fds: [i32; 1] = [f.raw_fd()];
    let _ = ring.register_files(fds).unwrap();
    unsafe {
        b1[0] = 0;
        b1[4095] = 0;
    }
    let got2 = ring.read_fixed_both(0, 1, 0, 4096).unwrap();
    assert_eq(got2, 4096usize);
    assert_eq(unsafe b1[0], 0xA5u8);
    assert_eq(unsafe b1[4095], 0xA5u8);
}

@platform(windows)
fn test_fixed_file_read(_ring: &mut ring::IoRing, _f: &ring::AsyncFile, _b1: *mut u8) {}

@test
fn io_ring_fixed_buffers_and_fixed_files() {
    let sc = plh::scratch();
    let path = sc.at("fixed.bin");
    rt::set_worker_count(2);
    let wg = sync::WaitGroup::new();
    wg.add(1);
    let w = wg.clone();
    let p_str = path.clone();
    launch || {
        defer w.done();
        let f = ring::AsyncFile::create(&p_str).unwrap();
        let mut ring = ring::IoRing::new(32).unwrap();
        let mut b0: [u8; 4096] = [0xA5u8; 4096];
        let mut b1: [u8; 4096] = [0u8; 4096];
        let bufs: [[]mut u8; 2] = [b0, b1];
        let _ = ring.register_buffers(bufs).unwrap();
        let wrote = ring.write_fixed(&f, 0, 0, 4096).unwrap();
        assert_eq(wrote, 4096usize);
        let got = ring.read_fixed(&f, 1, 0, 4096).unwrap();
        assert_eq(got, 4096usize);
        assert_eq(b1[0], 0xA5u8);
        assert_eq(b1[4095], 0xA5u8);
        test_fixed_file_read(&mut ring, &f, &mut b1[0]);
    };
    assert(wg.wait_timeout(time::Duration::from_secs(15)), "fixed buffer/file test finishes");
    finish();
}

@test
fn io_ring_multishot_accept_recv_and_buf_ring_recycling() {
    rt::set_worker_count(2);
    let l = net::TcpListener::bind("127.0.0.1", 0).unwrap();
    let port = l.port();
    let conns: usize = 8;
    let msgs_per_conn: usize = 12; // > ring count (8) to prove automatic RecvBuf recycling!

    let swg = sync::WaitGroup::new();
    swg.add(1);
    let sw = swg.clone();
    let lfd = l.fd;
    launch || {
        defer sw.done();
        let mut ring = ring::IoRing::new(64).unwrap();
        let mut br = ring.create_buf_ring(7, 8, 256).unwrap();
        let mut ma = ring.accept_multishot(lfd);
        for _c in 0..conns {
            let cfd = ma.next(&mut ring).unwrap();
            let mut mr = ring.recv_multishot(cfd, &br);
            let mut total: usize = 0;
            while total < msgs_per_conn * 16 {
                let rbuf = mr.next(&mut ring, &mut br).unwrap();
                if rbuf.len() == 0 {
                    break;
                }
                let data = rbuf.as_slice();
                let wrote = io::send_zc(cfd, data);
                assert_eq(wrote, data.len() as isize);
                total = total + data.len();
            }
            let _ = io::close(cfd);
        }
    };

    let cwg = sync::WaitGroup::new();
    cwg.add(conns as i64);
    for cid in 0..conns {
        let cw = cwg.clone();
        launch || {
            defer cw.done();
            let s = net::TcpStream::connect("127.0.0.1", port).unwrap();
            let mut payload: [u8; 16] = [0u8; 16];
            let mut reply: [u8; 16] = [0u8; 16];
            for m in 0..msgs_per_conn {
                for j in 0..16usize {
                    payload[j] = (cid * 13 + m * 7 + j & 0xFF) as u8;
                }
                assert_eq(s.send_zc(payload), 16isize);
                let mut got: usize = 0;
                while got < 16 {
                    let n = s.read(&mut reply[got..16]);
                    assert(n > 0, "echo reply arrived");
                    got = got + n as usize;
                }
                for j in 0..16usize {
                    assert_eq(reply[j], payload[j]);
                }
            }
        };
    }
    assert(cwg.wait_timeout(time::Duration::from_secs(20)), "all multishot clients finished");
    assert(swg.wait_timeout(time::Duration::from_secs(20)), "multishot server finished");
    finish();
}

@test
fn tcp_send_zc_and_cancellation_with_stack_buffer_is_safe() {
    rt::set_worker_count(2);
    let l = net::TcpListener::bind("127.0.0.1", 0).unwrap();
    let port = l.port();
    let a = net::TcpStream::connect("127.0.0.1", port).unwrap();
    let b = l.accept().unwrap();

    // Test zero-copy send + immediate buffer overwrite after return.
    let mut big = Vector::<u8>::with_capacity(65536);
    for i in 0..65536usize {
        big.push((i * 37 & 0xFF) as u8);
    }
    let swg = sync::WaitGroup::new();
    swg.add(1);
    let sw = swg.clone();
    let afd = a.fd;
    let bfd = b.fd;
    launch || {
        defer sw.done();
        let mut rbuf = Vector::<u8>::with_capacity(65536);
        rbuf.resize_default(65536);
        let mut got: usize = 0;
        while got < 65536 {
            let n = io::read(bfd, rbuf.index_range_mut(got..65536));
            assert(n > 0, "received send_zc chunk");
            got = got + n as usize;
        }
        for i in 0..65536usize {
            assert_eq(rbuf[i], (i * 37 & 0xFF) as u8);
        }
    };
    let wg2 = sync::WaitGroup::new();
    wg2.add(1);
    let w2 = wg2.clone();
    launch || {
        defer w2.done();
        let sent = io::send_zc(afd, &big);
        assert_eq(sent, 65536isize);
        // Immediately overwrite `big`: safe only if kernel finished referencing `big` (NOTIF CQE).
        for i in 0..65536usize {
            big[i] = 0xFFu8;
        }
    };
    assert(wg2.wait_timeout(time::Duration::from_secs(10)), "send_zc sender finishes");
    assert(swg.wait_timeout(time::Duration::from_secs(10)), "send_zc receiver verifies bytes");

    // Cancel a coroutine parked in `io::read` on a stack-allocated buffer: must park until kernel ack.
    let (src, tok) = task::CancelSource::new();
    let cwg = sync::WaitGroup::new();
    cwg.add(1);
    let cw = cwg.clone();
    launch || {
        defer cw.done();
        tok.bind_current();
        let mut stack_buf: [u8; 256] = [0xCCu8; 256];
        let _ = io::read(bfd, stack_buf);
    };
    assert(ph::wait_waiting(rt::WK_IO, 1), "reader parked in io::read");
    src.cancel(rt::CR_USER);
    assert(cwg.wait_timeout(time::Duration::from_secs(10)), "cancelled reader unwound safely");
    finish();
}

@test
fn high_concurrency_tcp_echo_above_fd_setsize() {
    let _ = process::raise_open_file_limit(2048);
    rt::set_worker_count(4);
    let l = net::TcpListener::bind("127.0.0.1", 0).unwrap();
    let port = l.port();
    let n: usize = 96; // > 64 (default Win32 FD_SETSIZE)
    let swg = sync::WaitGroup::new();
    swg.add(n as i64);
    let lfd = l.fd;
    let awg = sync::WaitGroup::new();
    awg.add(1);
    let aw = awg.clone();
    let sw_root = swg.clone();
    launch || {
        defer aw.done();
        for _i in 0..n {
            let cfd = io::accept(lfd, 0);
            assert(cfd >= 0, "accepted connection");
            let sw = sw_root.clone();
            launch || {
                defer sw.done();
                let mut buf: [u8; 64] = [0u8; 64];
                for _r in 0..4 {
                    let k = io::read(cfd, buf);
                    assert_eq(k, 8isize);
                    assert_eq(io::write(cfd, &buf[0..8]), 8isize);
                }
                let _ = io::close(cfd);
            };
        }
    };

    let cwg = sync::WaitGroup::new();
    cwg.add(n as i64);
    for id in 0..n {
        let cw = cwg.clone();
        launch || {
            defer cw.done();
            let s = net::TcpStream::connect("127.0.0.1", port).unwrap();
            let mut msg: [u8; 8] = [(id & 0xFF) as u8; 8];
            let mut back: [u8; 8] = [0u8; 8];
            for r in 0usize..4usize {
                msg[0] = (id + r & 0xFF) as u8;
                assert_eq(s.write(msg), 8isize);
                assert_eq(s.read(back), 8isize);
                assert_eq(back[0], msg[0]);
            }
        };
    }
    assert(cwg.wait_timeout(time::Duration::from_secs(20)), "all 96 clients finished");
    assert(awg.wait_timeout(time::Duration::from_secs(20)), "acceptor finished");
    assert(swg.wait_timeout(time::Duration::from_secs(20)), "all 96 servers finished");
    finish();
}

@platform(!windows)
@test
fn io_splice_transfers_pipe_bytes() {
    rt::set_worker_count(2);
    let mut p1: [i32; 2] = [-1, -1];
    let mut p2: [i32; 2] = [-1, -1];
    assert_eq(unsafe unistd::pipe(&mut p1[0]), 0);
    assert_eq(unsafe unistd::pipe(&mut p2[0]), 0);
    let wg = sync::WaitGroup::new();
    wg.add(1);
    let w = wg.clone();
    let r1 = p1[0];
    let w1 = p1[1];
    let r2 = p2[0];
    let w2 = p2[1];
    launch || {
        defer w.done();
        let src: [u8; 16] = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16];
        assert_eq(unsafe unistd::write(w1, (&src[0]) as *const u8, 16), 16isize);
        let moved = io::splice(r1, -1, w2, -1, 16);
        assert_eq(moved, 16isize);
        let mut dst: [u8; 16] = [0u8; 16];
        assert_eq(unsafe unistd::read(r2, (&mut dst[0]) as *mut u8, 16), 16isize);
        for i in 0..16usize {
            assert_eq(dst[i], src[i]);
        }
    };
    assert(wg.wait_timeout(time::Duration::from_secs(10)), "splice finished");
    let _ = unsafe unistd::close(r1);
    let _ = unsafe unistd::close(w1);
    let _ = unsafe unistd::close(r2);
    let _ = unsafe unistd::close(w2);
    finish();
}

@test
fn batch_fs_stat_read_publish_and_atomic_write() {
    let sc = plh::scratch();
    let n: usize = 40; // > BATCH_CHUNK (32) to exercise multi-chunk batching.
    let mut paths = Vector::<String>::new();
    let mut payloads = Vector::<Vector<u8>>::new();
    let mut ptrs = Vector::<usize>::new();
    let mut lens = Vector::<usize>::new();
    for i in 0..n {
        let mut p = sc.at(format("bfs_{}.bin", i).as_str());
        if i == 0 {
            p = sc.at("nested/deep/bfs_0.bin");
        }
        paths.push(p);
        let mut data = Vector::<u8>::new();
        if i != 1 {
            let sz = 16usize + i % 7 * 512usize;
            data.reserve(sz);
            for b in 0..sz {
                data.push((i * 31 + b * 7 & 0xFF) as u8);
            }
        }
        ptrs.push(data.as_ptr() as usize);
        lens.push(data.len());
        payloads.push(data);
    }

    let mut rc = Vector::<i32>::new();
    if !bfs::active() {
        assert(!bfs::publish_files(&paths, &ptrs, &lens, &mut rc), "inactive batch_fs returns false");
        let mut ex = Vector::<bool>::new();
        assert(!bfs::stat_exists(&paths, &mut ex), "inactive stat_exists returns false");
        let mut rok = Vector::<bool>::new();
        let mut rdata = Vector::<Vector<u8>>::new();
        assert(!bfs::read_files(&paths, &mut rok, &mut rdata), "inactive read_files returns false");
        return;
    }

    // 1. Initial publish creates files and missing parent directories.
    assert(bfs::publish_files(&paths, &ptrs, &lens, &mut rc), "initial publish_files");
    assert_eq(rc.len(), n);
    for i in 0..n {
        assert_eq(rc[i], 1);
    }

    // 2. Identical publish reports unchanged (0) for every file (including 0-byte file 1).
    assert(bfs::publish_files(&paths, &ptrs, &lens, &mut rc), "unchanged publish_files");
    for i in 0..n {
        assert_eq(rc[i], 0);
    }

    // 3. Mutate same-size (index 2) and different-size (index 35) payloads; rest stay unchanged.
    payloads.index_mut(2)[0] = payloads.at(2)[0] ^ 0xFFu8;
    payloads.index_mut(35).push(0x42u8);
    ptrs.set(2, payloads.at(2).as_ptr() as usize);
    ptrs.set(35, payloads.at(35).as_ptr() as usize);
    lens.set(35, payloads.at(35).len());
    assert(bfs::publish_files(&paths, &ptrs, &lens, &mut rc), "partial publish_files");
    for i in 0..n {
        let want = if i == 2 || i == 35 {
            1
        } else {
            0
        };
        assert_eq(rc[i], want);
    }

    // 4. stat_exists across existing and missing paths.
    let mut stat_paths = Vector::<String>::new();
    for i in 0..n {
        stat_paths.push(paths.at(i).clone());
    }
    stat_paths.push(sc.at("missing_a.bin"));
    stat_paths.push(sc.at("missing_b.bin"));
    let mut ex = Vector::<bool>::new();
    assert(bfs::stat_exists(&stat_paths, &mut ex), "stat_exists");
    assert_eq(ex.len(), n + 2);
    for i in 0..n {
        assert(ex[i], "existing file reported present");
    }
    assert(!ex[n], "missing_a absent");
    assert(!ex[n + 1], "missing_b absent");

    // 5. read_files reads all payloads byte-for-byte and reports missing paths false.
    let mut rok = Vector::<bool>::new();
    let mut rdata = Vector::<Vector<u8>>::new();
    assert(bfs::read_files(&stat_paths, &mut rok, &mut rdata), "read_files");
    assert_eq(rok.len(), n + 2);
    for i in 0..n {
        assert(rok[i], "existing file read ok");
        assert_eq(rdata.at(i).len(), payloads.at(i).len());
        for b in 0..payloads.at(i).len() {
            assert_eq(rdata.at(i)[b], payloads.at(i)[b]);
        }
    }
    assert(!rok[n], "missing_a read false");
    assert(!rok[n + 1], "missing_b read false");

    // 6. write_files_atomic writes tmp files and renames atomically into place.
    let mut tmps = Vector::<String>::new();
    let mut dsts = Vector::<String>::new();
    let mut a_data = Vector::<Vector<u8>>::new();
    let mut a_ptrs = Vector::<usize>::new();
    let mut a_lens = Vector::<usize>::new();
    for i in 0..36usize {
        tmps.push(sc.at(format("atomic_{}.tmp", i).as_str()));
        dsts.push(sc.at(format("atomic_{}.dat", i).as_str()));
        let mut v = Vector::<u8>::new();
        for b in 0..32usize + i * 3 {
            v.push((i + b * 13 & 0xFF) as u8);
        }
        a_ptrs.push(v.as_ptr() as usize);
        a_lens.push(v.len());
        a_data.push(v);
    }
    let mut aok = Vector::<bool>::new();
    assert(bfs::write_files_atomic(&tmps, &dsts, &a_ptrs, &a_lens, &mut aok), "write_files_atomic");
    for i in 0..36usize {
        assert(aok[i], "atomic write succeeded");
        assert(fs::stat(tmps.at(i).as_str()).is_err(), "tmp file renamed away");
    }
    assert(bfs::read_files(&dsts, &mut rok, &mut rdata), "read back atomic files");
    for i in 0..36usize {
        assert(rok[i], "atomic dst readable");
        assert_eq(rdata.at(i).len(), a_data.at(i).len());
        for b in 0..a_data.at(i).len() {
            assert_eq(rdata.at(i)[b], a_data.at(i)[b]);
        }
    }
}
