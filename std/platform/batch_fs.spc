// Synchronous batched filesystem I/O backed by a reusable Linux `io_uring` ring (with automatic
// fallback on non-Linux targets or when `io_uring` is unavailable / disabled). Intended for bulk
// multi-file operations (compiler loaders, linkers, cache checks, and batch emitters) without
// requiring coroutines. Import with `import std::platform::batch_fs;`.

@platform(linux)
import sc_uring;
@platform(linux)
import sc_runtime;
@platform(linux)
import atomic;
@platform(linux)
import fcntl;
@platform(linux)
import stdlib;
@platform(linux)
import string;
@platform(linux)
import std::platform::fs as fs;
@platform(linux)
import std::mem::ptr;

@platform(linux)
const BATCH_CHUNK: usize = 32;
@platform(linux)
const ENOENT_NEG: i32 = -2;
@platform(linux)
const S_IFMT: u16 = 0xF000u16;
@platform(linux)
const S_IFREG: u16 = 0x8000u16;

@platform(linux)
@no_const
struct BatchRing {
    pub ring: sc_uring::Uring,
    pub spin: i32,
    pub ready: i32, // 0 = uninit, 1 = active, -1 = unavailable
}

@platform(linux)
static mut G_BATCH: BatchRing = BatchRing {
    ring: sc_uring::Uring {
        ring_fd: -1,
        wake_efd: -1,
        features: 0,
        setup_flags: 0,
        caps: 0,
        single_mmap: 0,
        wake_armed: 0,
        pad0: 0,
        wake_pending: 0,
        sq_ring_ptr: null,
        sq_ring_sz: 0,
        cq_ring_ptr: null,
        cq_ring_sz: 0,
        sqes: null,
        sqes_sz: 0,
        sq_head: null,
        sq_tail: null,
        sq_mask: 0,
        sq_entries: 0,
        sq_flags: null,
        sq_array: null,
        cq_head: null,
        cq_tail: null,
        cq_mask: 0,
        cq_entries: 0,
        cqes: null,
        sq_local_tail: 0,
        pending_sqes: 0,
    },
    spin: 0,
    ready: 0,
};

// Pack `paths[base..base+k]` as NUL-terminated C strings inside `arena`, recording each byte offset in `poffs`.
@platform(linux)
fn pack_cpaths(paths: &Vector<String>, base: usize, k: usize, arena: &mut Vector<u8>, poffs: *mut usize) {
    arena.clear();
    let mut tot: usize = 0;
    for i in 0..k {
        tot = tot + paths.at(base + i).len() + 1;
    }
    arena.reserve(tot);
    for i in 0..k {
        unsafe poffs[i] = arena.len();
        let s = paths.at(base + i).as_str();
        for j in 0..s.len() {
            arena.push(s.byte_at(j));
        }
        arena.push(0u8);
    }
}

@platform(linux)
fn ensure_ring() *mut BatchRing {
    let b = &mut unsafe G_BATCH;
    let st = unsafe atomic::load_i32(&mut b.ready, 1);
    if st != 0 {
        return if st == 1 {
            b
        } else {
            null
        };
    }
    unsafe sc_runtime::sc_rt_spin_lock(&mut b.spin);
    let st2 = unsafe atomic::load_i32(&mut b.ready, 1);
    if st2 != 0 {
        unsafe sc_runtime::sc_rt_spin_unlock(&mut b.spin);
        return if st2 == 1 {
            b
        } else {
            null
        };
    }
    let e_batch = stdlib::get_env("SC_BATCH_IO");
    let e_back = stdlib::get_env("SC_IO_BACKEND");
    let disabled = stdlib::getenv("SC_IO_NO_URING") != null || e_batch.is_some() && e_batch.unwrap().as_str() == "0" || e_back.is_some() && e_back.unwrap().as_str() == "epoll";
    let mut ok = false;
    if !disabled {
        let caps = unsafe sc_uring::sc_uring_probe_caps();
        if (caps & sc_uring::CAP_OPENAT) != 0 && (caps & sc_uring::CAP_STATX) != 0 {
            // Pass caps=0 (no SINGLE_ISSUER) so any thread holding `b.spin` can submit safely.
            if unsafe sc_uring::sc_uring_init(&mut b.ring, 128, 256, 0) == 0 {
                ok = true;
            }
        }
    }
    unsafe atomic::store_i32(
        &mut b.ready,
        if ok {
            1
        } else {
            -1
        },
        2,
    );
    unsafe sc_runtime::sc_rt_spin_unlock(&mut b.spin);
    return if ok {
        b
    } else {
        null
    };
}

/// Whether batched `io_uring` filesystem operations are active on this host.
@platform(linux)
pub fn active() bool {
    return ensure_ring() != null;
}

@platform(!linux)
pub fn active() bool {
    return false;
}

// Submit all queued SQEs on `r` and reap exactly `expected` CQEs, storing `cqe.res` into `res[user_data]`.
@platform(linux)
unsafe fn flush_and_reap(r: *mut sc_uring::Uring, expected: usize, res: *mut i32, max_idx: usize) {
    let mut got: usize = 0;
    let mut cqe = unsafe Reflect::zeroed::<sc_uring::IoUringCqe>();
    let mut first = true;
    while got < expected {
        let need: u32 = (expected - got) as u32;
        if first {
            let _ = unsafe sc_uring::sc_uring_submit_and_wait(r, need, false, 0);
            first = false;
        }
        while unsafe sc_uring::sc_uring_peek_cqe(r, &mut cqe) {
            let idx = cqe.user_data as usize;
            if idx < max_idx {
                unsafe res[idx] = cqe.res;
            }
            got = got + 1;
        }
        if got < expected {
            let _ = unsafe sc_uring::sc_uring_submit_and_wait(r, (expected - got) as u32, false, 0);
        }
    }
}

@platform(linux)
unsafe fn close_batch(r: *mut sc_uring::Uring, fds: *const i32, count: usize) {
    let mut submitted: usize = 0;
    for i in 0..count {
        let fd = unsafe fds[i];
        if fd < 0 {
            continue;
        }
        let sqe = unsafe sc_uring::sc_uring_get_sqe(r);
        if sqe == null {
            break;
        }
        unsafe {
            *sqe = Reflect::zeroed::<sc_uring::IoUringSqe>();
            (*sqe).opcode = sc_uring::IORING_OP_CLOSE;
            (*sqe).fd = fd;
            (*sqe).user_data = i as u64;
        }
        submitted = submitted + 1;
    }
    if submitted > 0 {
        let mut dummy: [i32; BATCH_CHUNK] = [0; BATCH_CHUNK];
        unsafe flush_and_reap(r, submitted, &mut dummy[0], BATCH_CHUNK);
    }
}

/// Check existence of every path in `paths` via batched `IORING_OP_STATX`.
/// Returns `true` if handled via `io_uring` (filling `out_ok[0..paths.len()]`), or `false` if unavailable.
@platform(linux)
pub fn stat_exists(paths: &Vector<String>, out_ok: &mut Vector<bool>) bool {
    let n = paths.len();
    out_ok.clear();
    out_ok.resize_default(n);
    if n == 0 {
        return true;
    }
    let b = ensure_ring();
    if b == null {
        return false;
    }
    unsafe sc_runtime::sc_rt_spin_lock(&mut (*b).spin);
    let r = &mut unsafe (*b).ring;
    let mut stxs = unsafe Reflect::zeroed::<[sc_uring::StatxBuf; BATCH_CHUNK]>();
    let mut res: [i32; BATCH_CHUNK] = [-1; BATCH_CHUNK];
    let mut poffs: [usize; BATCH_CHUNK] = [0; BATCH_CHUNK];
    let mut arena = Vector::<u8>::with_capacity(BATCH_CHUNK * 64);
    let mut base: usize = 0;
    while base < n {
        let k = if n - base < BATCH_CHUNK {
            n - base
        } else {
            BATCH_CHUNK
        };
        pack_cpaths(paths, base, k, &mut arena, &mut poffs[0]);
        let abase = arena.as_ptr() as usize;
        for i in 0..k {
            res[i] = -1;
            let sqe = unsafe sc_uring::sc_uring_get_sqe(r);
            if sqe == null {
                unsafe sc_runtime::sc_rt_spin_unlock(&mut (*b).spin);
                return false;
            }
            unsafe {
                *sqe = Reflect::zeroed::<sc_uring::IoUringSqe>();
                (*sqe).opcode = sc_uring::IORING_OP_STATX;
                (*sqe).fd = sc_uring::AT_FDCWD;
                (*sqe).addr = (abase + poffs[i]) as u64;
                (*sqe).off = (((&mut stxs[i]) as *mut sc_uring::StatxBuf) as usize) as u64;
                (*sqe).len = sc_uring::STATX_BASIC_STATS;
                (*sqe).op_flags = 0;
                (*sqe).user_data = i as u64;
            }
        }
        unsafe flush_and_reap(r, k, &mut res[0], BATCH_CHUNK);
        for i in 0..k {
            out_ok.set(base + i, res[i] == 0);
        }
        base = base + k;
    }
    unsafe sc_runtime::sc_rt_spin_unlock(&mut (*b).spin);
    return true;
}

@platform(!linux)
pub fn stat_exists(_paths: &Vector<String>, _out_ok: &mut Vector<bool>) bool {
    return false;
}

/// Read every regular file in `paths` in batched `io_uring` waves (`OPENAT` -> `STATX` -> `READ` -> `CLOSE`).
/// Returns `true` if handled via `io_uring`, setting `out_ok[i]` and `out_data[i]` for each path.
@platform(linux)
pub fn read_files(paths: &Vector<String>, out_ok: &mut Vector<bool>, out_data: &mut Vector<Vector<u8>>) bool {
    let n = paths.len();
    out_ok.clear();
    out_ok.resize_default(n);
    out_data.clear();
    out_data.resize_default(n);
    if n == 0 {
        return true;
    }
    let b = ensure_ring();
    if b == null {
        return false;
    }
    unsafe sc_runtime::sc_rt_spin_lock(&mut (*b).spin);
    let r = &mut unsafe (*b).ring;
    let empty: [u8; 1] = [0u8];
    let mut fds: [i32; BATCH_CHUNK] = [-1; BATCH_CHUNK];
    let mut stxs = unsafe Reflect::zeroed::<[sc_uring::StatxBuf; BATCH_CHUNK]>();
    let mut res: [i32; BATCH_CHUNK] = [-1; BATCH_CHUNK];
    let mut offs: [usize; BATCH_CHUNK] = [0; BATCH_CHUNK];
    let mut sizes: [usize; BATCH_CHUNK] = [0; BATCH_CHUNK];
    let mut poffs: [usize; BATCH_CHUNK] = [0; BATCH_CHUNK];
    let mut arena = Vector::<u8>::with_capacity(BATCH_CHUNK * 64);
    let mut base: usize = 0;
    while base < n {
        let k = if n - base < BATCH_CHUNK {
            n - base
        } else {
            BATCH_CHUNK
        };
        pack_cpaths(paths, base, k, &mut arena, &mut poffs[0]);
        let abase = arena.as_ptr() as usize;
        // Phase 1: OPENAT
        for i in 0..k {
            fds[i] = -1;
            let sqe = unsafe sc_uring::sc_uring_get_sqe(r);
            unsafe {
                *sqe = Reflect::zeroed::<sc_uring::IoUringSqe>();
                (*sqe).opcode = sc_uring::IORING_OP_OPENAT;
                (*sqe).fd = sc_uring::AT_FDCWD;
                (*sqe).addr = (abase + poffs[i]) as u64;
                (*sqe).len = 0;
                (*sqe).op_flags = (fcntl::O_RDONLY | fcntl::O_CLOEXEC) as u32;
                (*sqe).user_data = i as u64;
            }
        }
        unsafe flush_and_reap(r, k, &mut fds[0], BATCH_CHUNK);

        // Phase 2: STATX on opened fds
        let mut n_stat: usize = 0;
        for i in 0..k {
            res[i] = -1;
            offs[i] = 0;
            sizes[i] = 0;
            if fds[i] < 0 {
                continue;
            }
            let sqe = unsafe sc_uring::sc_uring_get_sqe(r);
            unsafe {
                *sqe = Reflect::zeroed::<sc_uring::IoUringSqe>();
                (*sqe).opcode = sc_uring::IORING_OP_STATX;
                (*sqe).fd = fds[i];
                (*sqe).addr = (((&empty[0]) as *const u8) as usize) as u64;
                (*sqe).off = (((&mut stxs[i]) as *mut sc_uring::StatxBuf) as usize) as u64;
                (*sqe).len = sc_uring::STATX_BASIC_STATS;
                (*sqe).op_flags = sc_uring::AT_EMPTY_PATH;
                (*sqe).user_data = i as u64;
            }
            n_stat = n_stat + 1;
        }
        if n_stat > 0 {
            unsafe flush_and_reap(r, n_stat, &mut res[0], BATCH_CHUNK);
        }

        // Allocate buffers and mark empty regular files done immediately.
        let mut active_reads: usize = 0;
        for i in 0..k {
            if fds[i] < 0 || res[i] != 0 {
                continue;
            }
            if (stxs[i].stx_mode & S_IFMT) != S_IFREG {
                continue;
            }
            let sz = stxs[i].stx_size as usize;
            sizes[i] = sz;
            if sz == 0 {
                out_ok.set(base + i, true);
                continue;
            }
            let mut v = Vector::<u8>::new();
            v.resize_default(sz);
            out_data.set(base + i, v);
            active_reads = active_reads + 1;
        }

        // Phase 3: READ (loops only on rare short reads)
        let mut rounds: usize = 0;
        while active_reads > 0 && rounds < 64 {
            let mut submitted: usize = 0;
            for i in 0..k {
                if fds[i] < 0 || sizes[i] == 0 || offs[i] >= sizes[i] {
                    continue;
                }
                let rem = sizes[i] - offs[i];
                let want: u32 = if rem > 0x7FFFFFFFusize {
                    0x7FFFFFFFu32
                } else {
                    rem as u32
                };
                res[i] = -1;
                let dst = unsafe (out_data.index_mut(base + i).as_mut_ptr() + offs[i]);
                let sqe = unsafe sc_uring::sc_uring_get_sqe(r);
                unsafe {
                    *sqe = Reflect::zeroed::<sc_uring::IoUringSqe>();
                    (*sqe).opcode = sc_uring::IORING_OP_READ;
                    (*sqe).fd = fds[i];
                    (*sqe).addr = (dst as usize) as u64;
                    (*sqe).len = want;
                    (*sqe).off = offs[i] as u64;
                    (*sqe).user_data = i as u64;
                }
                submitted = submitted + 1;
            }
            if submitted == 0 {
                break;
            }
            unsafe flush_and_reap(r, submitted, &mut res[0], BATCH_CHUNK);
            active_reads = 0;
            for i in 0..k {
                if fds[i] < 0 || sizes[i] == 0 || offs[i] >= sizes[i] {
                    continue;
                }
                if res[i] > 0 {
                    offs[i] = offs[i] + res[i] as usize;
                    if offs[i] >= sizes[i] {
                        out_ok.set(base + i, true);
                    } else {
                        active_reads = active_reads + 1;
                    }
                } else if res[i] == 0 {
                    // Truncated concurrently: accept exact bytes read.
                    out_data.index_mut(base + i).truncate(offs[i]);
                    sizes[i] = offs[i];
                    out_ok.set(base + i, true);
                } else {
                    out_data.index_mut(base + i).clear();
                    sizes[i] = 0;
                }
            }
            rounds = rounds + 1;
        }

        // Phase 4: CLOSE all opened fds in one enter
        unsafe close_batch(r, &fds[0], k);
        base = base + k;
    }
    unsafe sc_runtime::sc_rt_spin_unlock(&mut (*b).spin);
    return true;
}

@platform(!linux)
pub fn read_files(_paths: &Vector<String>, _out_ok: &mut Vector<bool>, _out_data: &mut Vector<Vector<u8>>) bool {
    return false;
}

@platform(linux)
fn parent_slice_len(path: str) usize {
    let mut i = path.len();
    while i > 0 {
        i = i - 1;
        if path.byte_at(i) == b'/' {
            return i;
        }
    }
    return 0;
}

// Batch-write `lens[i]` bytes from `ptrs[i]` into `open_paths[i]` (creating parent dirs on ENOENT).
// Only indices with `mask[i] != 0` are written; sets `ok[i] = 1` on success, `-1` on error.
@platform(linux)
unsafe fn write_chunk(
    r: *mut sc_uring::Uring,
    open_paths: &Vector<String>,
    base: usize,
    k: usize,
    ptrs: &Vector<usize>,
    lens: &Vector<usize>,
    mask: *const i32,
    ok: *mut i32,
) {
    let mut fds: [i32; BATCH_CHUNK] = [-1; BATCH_CHUNK];
    let mut offs: [usize; BATCH_CHUNK] = [0; BATCH_CHUNK];
    let mut res: [i32; BATCH_CHUNK] = [-1; BATCH_CHUNK];
    let mut poffs: [usize; BATCH_CHUNK] = [0; BATCH_CHUNK];
    let mut arena = Vector::<u8>::with_capacity(k * 64);
    pack_cpaths(open_paths, base, k, &mut arena, &mut poffs[0]);
    let abase = arena.as_ptr() as usize;
    let mut n_open: usize = 0;
    for i in 0..k {
        fds[i] = -1;
        offs[i] = 0;
        if unsafe mask[i] == 0 {
            continue;
        }
        let sqe = unsafe sc_uring::sc_uring_get_sqe(r);
        unsafe {
            *sqe = Reflect::zeroed::<sc_uring::IoUringSqe>();
            (*sqe).opcode = sc_uring::IORING_OP_OPENAT;
            (*sqe).fd = sc_uring::AT_FDCWD;
            (*sqe).addr = (abase + poffs[i]) as u64;
            (*sqe).len = 0o666u32;
            (*sqe).op_flags = (fcntl::O_WRONLY | fcntl::O_CREAT | fcntl::O_TRUNC | fcntl::O_CLOEXEC) as u32;
            (*sqe).user_data = i as u64;
        }
        n_open = n_open + 1;
    }
    if n_open == 0 {
        return;
    }
    unsafe flush_and_reap(r, n_open, &mut fds[0], BATCH_CHUNK);

    // Retry any ENOENT after creating missing parent directories.
    let mut n_retry: usize = 0;
    for i in 0..k {
        if unsafe mask[i] == 0 || fds[i] != ENOENT_NEG {
            continue;
        }
        let p = open_paths.at(base + i).as_str();
        let cut = parent_slice_len(p);
        if cut > 0 && fs::mkdir_all(p.slice(0, cut)).is_ok() {
            fds[i] = -1;
            let sqe = unsafe sc_uring::sc_uring_get_sqe(r);
            unsafe {
                *sqe = Reflect::zeroed::<sc_uring::IoUringSqe>();
                (*sqe).opcode = sc_uring::IORING_OP_OPENAT;
                (*sqe).fd = sc_uring::AT_FDCWD;
                (*sqe).addr = (abase + poffs[i]) as u64;
                (*sqe).len = 0o666u32;
                (*sqe).op_flags = (fcntl::O_WRONLY | fcntl::O_CREAT | fcntl::O_TRUNC | fcntl::O_CLOEXEC) as u32;
                (*sqe).user_data = i as u64;
            }
            n_retry = n_retry + 1;
        }
    }
    if n_retry > 0 {
        unsafe flush_and_reap(r, n_retry, &mut fds[0], BATCH_CHUNK);
    }

    let mut active_writes: usize = 0;
    for i in 0..k {
        if unsafe mask[i] == 0 {
            continue;
        }
        if fds[i] < 0 {
            unsafe ok[i] = -1;
            continue;
        }
        if lens[base + i] == 0 {
            unsafe ok[i] = 1;
        } else {
            active_writes = active_writes + 1;
        }
    }

    let mut rounds: usize = 0;
    while active_writes > 0 && rounds < 64 {
        let mut submitted: usize = 0;
        for i in 0..k {
            if unsafe mask[i] == 0 || fds[i] < 0 || offs[i] >= lens[base + i] {
                continue;
            }
            let rem = lens[base + i] - offs[i];
            let want: u32 = if rem > 0x7FFFFFFFusize {
                0x7FFFFFFFu32
            } else {
                rem as u32
            };
            res[i] = -1;
            let sqe = unsafe sc_uring::sc_uring_get_sqe(r);
            unsafe {
                *sqe = Reflect::zeroed::<sc_uring::IoUringSqe>();
                (*sqe).opcode = sc_uring::IORING_OP_WRITE;
                (*sqe).fd = fds[i];
                (*sqe).addr = (ptrs[base + i] + offs[i]) as u64;
                (*sqe).len = want;
                (*sqe).off = offs[i] as u64;
                (*sqe).user_data = i as u64;
            }
            submitted = submitted + 1;
        }
        if submitted == 0 {
            break;
        }
        unsafe flush_and_reap(r, submitted, &mut res[0], BATCH_CHUNK);
        active_writes = 0;
        for i in 0..k {
            if unsafe mask[i] == 0 || fds[i] < 0 || offs[i] >= lens[base + i] {
                continue;
            }
            if res[i] > 0 {
                offs[i] = offs[i] + res[i] as usize;
                if offs[i] >= lens[base + i] {
                    unsafe ok[i] = 1;
                } else {
                    active_writes = active_writes + 1;
                }
            } else {
                unsafe ok[i] = -1;
                offs[i] = lens[base + i];
            }
        }
        rounds = rounds + 1;
    }

    unsafe close_batch(r, &fds[0], k);
}

/// Publish `paths[i]` with `lens[i]` bytes at `ptrs[i]` via batched `io_uring`, preserving the
/// exact semantics of `fs::publish`: `out_rc[i] == 0` when the existing file already holds identical
/// bytes (mtime untouched), `1` when written, `-1` on error. Returns `false` if `io_uring` is inactive.
@platform(linux)
pub fn publish_files(paths: &Vector<String>, ptrs: &Vector<usize>, lens: &Vector<usize>, out_rc: &mut Vector<i32>) bool {
    let n = paths.len();
    out_rc.clear();
    out_rc.resize_default(n);
    if n == 0 {
        return true;
    }
    let b = ensure_ring();
    if b == null {
        return false;
    }
    unsafe sc_runtime::sc_rt_spin_lock(&mut (*b).spin);
    let r = &mut unsafe (*b).ring;
    let mut stxs = unsafe Reflect::zeroed::<[sc_uring::StatxBuf; BATCH_CHUNK]>();
    let mut res: [i32; BATCH_CHUNK] = [-1; BATCH_CHUNK];
    let mut rfds: [i32; BATCH_CHUNK] = [-1; BATCH_CHUNK];
    let mut need_write: [i32; BATCH_CHUNK] = [0; BATCH_CHUNK];
    let mut w_ok: [i32; BATCH_CHUNK] = [0; BATCH_CHUNK];
    let mut bufs = Vector::<Vector<u8>>::new();
    bufs.resize_default(BATCH_CHUNK);
    let mut poffs: [usize; BATCH_CHUNK] = [0; BATCH_CHUNK];
    let mut arena = Vector::<u8>::with_capacity(BATCH_CHUNK * 64);
    let mut base: usize = 0;
    while base < n {
        let k = if n - base < BATCH_CHUNK {
            n - base
        } else {
            BATCH_CHUNK
        };
        pack_cpaths(paths, base, k, &mut arena, &mut poffs[0]);
        let abase = arena.as_ptr() as usize;
        // Phase 1: STATX existing targets to skip opening/reading missing or different-sized files.
        for i in 0..k {
            res[i] = -1;
            need_write[i] = 1;
            w_ok[i] = -1;
            let sqe = unsafe sc_uring::sc_uring_get_sqe(r);
            unsafe {
                *sqe = Reflect::zeroed::<sc_uring::IoUringSqe>();
                (*sqe).opcode = sc_uring::IORING_OP_STATX;
                (*sqe).fd = sc_uring::AT_FDCWD;
                (*sqe).addr = (abase + poffs[i]) as u64;
                (*sqe).off = (((&mut stxs[i]) as *mut sc_uring::StatxBuf) as usize) as u64;
                (*sqe).len = sc_uring::STATX_BASIC_STATS;
                (*sqe).op_flags = 0;
                (*sqe).user_data = i as u64;
            }
        }
        unsafe flush_and_reap(r, k, &mut res[0], BATCH_CHUNK);

        // Phase 2: for same-size regular files, batch OPENAT + READ + CLOSE and compare bytes.
        let mut n_cmp: usize = 0;
        for i in 0..k {
            rfds[i] = -1;
            if res[i] == 0 && (stxs[i].stx_mode & S_IFMT) == S_IFREG && stxs[i].stx_size as usize == lens[base + i] {
                if lens[base + i] == 0 {
                    need_write[i] = 0;
                    out_rc.set(base + i, 0);
                    continue;
                }
                let sqe = unsafe sc_uring::sc_uring_get_sqe(r);
                unsafe {
                    *sqe = Reflect::zeroed::<sc_uring::IoUringSqe>();
                    (*sqe).opcode = sc_uring::IORING_OP_OPENAT;
                    (*sqe).fd = sc_uring::AT_FDCWD;
                    (*sqe).addr = (abase + poffs[i]) as u64;
                    (*sqe).len = 0;
                    (*sqe).op_flags = (fcntl::O_RDONLY | fcntl::O_CLOEXEC) as u32;
                    (*sqe).user_data = i as u64;
                }
                n_cmp = n_cmp + 1;
            }
        }
        if n_cmp > 0 {
            unsafe flush_and_reap(r, n_cmp, &mut rfds[0], BATCH_CHUNK);
            let mut offs: [usize; BATCH_CHUNK] = [0; BATCH_CHUNK];
            let mut active_r: usize = 0;
            for i in 0..k {
                if rfds[i] >= 0 {
                    let want = lens[base + i];
                    bufs.index_mut(i).clear();
                    bufs.index_mut(i).resize_default(want);
                    active_r = active_r + 1;
                }
            }
            let mut rounds: usize = 0;
            while active_r > 0 && rounds < 64 {
                let mut sub: usize = 0;
                for i in 0..k {
                    if rfds[i] < 0 || offs[i] >= lens[base + i] {
                        continue;
                    }
                    let rem = lens[base + i] - offs[i];
                    let want: u32 = if rem > 0x7FFFFFFFusize {
                        0x7FFFFFFFu32
                    } else {
                        rem as u32
                    };
                    res[i] = -1;
                    let dst = unsafe (bufs.index_mut(i).as_mut_ptr() + offs[i]);
                    let sqe = unsafe sc_uring::sc_uring_get_sqe(r);
                    unsafe {
                        *sqe = Reflect::zeroed::<sc_uring::IoUringSqe>();
                        (*sqe).opcode = sc_uring::IORING_OP_READ;
                        (*sqe).fd = rfds[i];
                        (*sqe).addr = (dst as usize) as u64;
                        (*sqe).len = want;
                        (*sqe).off = offs[i] as u64;
                        (*sqe).user_data = i as u64;
                    }
                    sub = sub + 1;
                }
                if sub == 0 {
                    break;
                }
                unsafe flush_and_reap(r, sub, &mut res[0], BATCH_CHUNK);
                active_r = 0;
                for i in 0..k {
                    if rfds[i] < 0 || offs[i] >= lens[base + i] {
                        continue;
                    }
                    if res[i] > 0 {
                        offs[i] = offs[i] + res[i] as usize;
                        if offs[i] < lens[base + i] {
                            active_r = active_r + 1;
                        }
                    } else {
                        offs[i] = lens[base + i] + 1; // mark mismatch
                    }
                }
                rounds = rounds + 1;
            }
            unsafe close_batch(r, &rfds[0], k);
            for i in 0..k {
                if rfds[i] >= 0 && offs[i] == lens[base + i] {
                    let src = ptr::from_addr_mut::<void>(ptrs[base + i]) as *const void;
                    let eq = unsafe string::memcmp(bufs.at(i).as_ptr(), src, lens[base + i]) == 0;
                    if eq {
                        need_write[i] = 0;
                        out_rc.set(base + i, 0);
                    }
                }
            }
        }

        // Phase 3: write all changed/new files in one batch.
        unsafe write_chunk(r, paths, base, k, ptrs, lens, &need_write[0], &mut w_ok[0]);
        for i in 0..k {
            if need_write[i] != 0 {
                out_rc.set(base + i, w_ok[i]);
            }
        }
        base = base + k;
    }
    unsafe sc_runtime::sc_rt_spin_unlock(&mut (*b).spin);
    return true;
}

@platform(!linux)
pub fn publish_files(_paths: &Vector<String>, _ptrs: &Vector<usize>, _lens: &Vector<usize>, _out_rc: &mut Vector<i32>) bool {
    return false;
}

/// Atomically write `lens[i]` bytes from `ptrs[i]` into `tmp_paths[i]` via batched `io_uring`,
/// then atomically rename each `tmp_paths[i]` to `dst_paths[i]` (removing `tmp_paths[i]` on error).
@platform(linux)
pub fn write_files_atomic(
    tmp_paths: &Vector<String>,
    dst_paths: &Vector<String>,
    ptrs: &Vector<usize>,
    lens: &Vector<usize>,
    out_ok: &mut Vector<bool>,
) bool {
    let n = dst_paths.len();
    out_ok.clear();
    out_ok.resize_default(n);
    if n == 0 {
        return true;
    }
    let b = ensure_ring();
    if b == null {
        return false;
    }
    unsafe sc_runtime::sc_rt_spin_lock(&mut (*b).spin);
    let r = &mut unsafe (*b).ring;
    let mut mask: [i32; BATCH_CHUNK] = [1; BATCH_CHUNK];
    let mut w_ok: [i32; BATCH_CHUNK] = [-1; BATCH_CHUNK];
    let mut base: usize = 0;
    while base < n {
        let k = if n - base < BATCH_CHUNK {
            n - base
        } else {
            BATCH_CHUNK
        };
        for i in 0..k {
            mask[i] = 1;
            w_ok[i] = -1;
        }
        unsafe write_chunk(r, tmp_paths, base, k, ptrs, lens, &mask[0], &mut w_ok[0]);
        for i in 0..k {
            if w_ok[i] == 1 {
                if fs::rename(tmp_paths.at(base + i).as_str(), dst_paths.at(base + i).as_str()).is_ok() {
                    out_ok.set(base + i, true);
                } else {
                    let _ = fs::unlink(tmp_paths.at(base + i).as_str());
                }
            } else {
                let _ = fs::unlink(tmp_paths.at(base + i).as_str());
            }
        }
        base = base + k;
    }
    unsafe sc_runtime::sc_rt_spin_unlock(&mut (*b).spin);
    return true;
}

@platform(!linux)
pub fn write_files_atomic(
    _tmp_paths: &Vector<String>,
    _dst_paths: &Vector<String>,
    _ptrs: &Vector<usize>,
    _lens: &Vector<usize>,
    _out_ok: &mut Vector<bool>,
) bool {
    return false;
}
