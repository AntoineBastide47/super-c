// NUMA topology discovery, page placement policies, current CPU/node queries, and thread affinity.
// Linux uses direct syscalls (`mbind`, `get_mempolicy`, `getcpu`, `sched_setaffinity`) and sysfs
// with zero `libnuma` dependency; macOS, Windows, Android, and WASI report single-node UMA.

@platform(linux)
import atomic;
import sc_runtime;
import stdlib;
import std::platform::env as penv;
import std::platform::fs as pfs;

/// NUMA virtual-memory page placement policy (`MPOL_*` on Linux).
@derive(Copy, Eq)
pub enum MemPolicy {
    /// OS default local-node first-touch allocation (`MPOL_DEFAULT`).
    Default,
    /// Prefer allocating pages on `node`, falling back under pressure (`MPOL_PREFERRED`).
    Preferred(usize),
    /// Strictly bind pages to `node` (`MPOL_BIND`).
    Bind(usize),
    /// Round-robin interleave across the node bitmask (`0` = all online nodes, `MPOL_INTERLEAVE`).
    Interleave(u64),
}

@platform(!windows)
extern "C" "stdlib.h" {
    fn posix_memalign(memptr: *mut *mut void, alignment: usize, size: usize) i32;
}

@platform(windows)
extern "C" "malloc.h" {
    fn _aligned_malloc(size: usize, alignment: usize) *mut void;
    fn _aligned_free(memblock: *mut void) void;
}

@platform(windows)
extern "C" "windows.h" {
    fn GetCurrentProcessorNumber() u32;
    fn GetCurrentThread() *mut void;
    fn SetThreadAffinityMask(thread: *mut void, mask: usize) usize;
}

@platform(macos | ios)
extern "C" {
    fn pthread_cpu_number_np(cpu_out: *mut usize) i32;
}

@platform(!windows)
unsafe fn host_alloc_aligned(bytes: usize, align: usize) *mut u8 {
    let a = if align < sizeof(*mut void) {
        sizeof(*mut void)
    } else {
        align
    };
    if (a & a - 1) != 0 {
        return null;
    }
    let mut out: *mut void = null;
    let rc = posix_memalign(&mut out, a, bytes);
    if rc != 0 {
        return null;
    }
    return out as *mut u8;
}

@platform(!windows)
unsafe fn host_free_aligned(ptr: *mut u8) {
    stdlib::free(ptr);
}

@platform(windows)
unsafe fn host_alloc_aligned(bytes: usize, align: usize) *mut u8 {
    let a = if align == 0 {
        1usize
    } else {
        align
    };
    if (a & a - 1) != 0 {
        return null;
    }
    return _aligned_malloc(bytes, a) as *mut u8;
}

@platform(windows)
unsafe fn host_free_aligned(ptr: *mut u8) {
    _aligned_free(ptr);
}

@platform(linux)
extern "C" "unistd.h" {
    fn syscall(number: stdlib::c_long, ...) stdlib::c_long;
}

@platform(linux)
extern "C" "sys/mman.h" {
    fn mmap(addr: *mut void, len: usize, prot: i32, flags: i32, fd: i32, off: i64) *mut void;
    fn munmap(addr: *mut void, len: usize) i32;
    const PROT_READ: i32 = 1;
    const PROT_WRITE: i32 = 2;
    const MAP_PRIVATE: i32 = 2;
    @import("MAP_ANONYMOUS")
    const MAP_ANON: i32 = 0x20;
}

@platform(linux)
@arch(x86_64)
const SYS_MBIND: stdlib::c_long = 237;
@platform(linux)
@arch(x86_64)
const SYS_GET_MEMPOLICY: stdlib::c_long = 239;
@platform(linux)
@arch(x86_64)
const SYS_SCHED_SETAFFINITY: stdlib::c_long = 203;
@platform(linux)
@arch(x86_64)
const SYS_GETCPU: stdlib::c_long = 309;

@platform(linux)
@arch(aarch64)
const SYS_MBIND: stdlib::c_long = 235;
@platform(linux)
@arch(aarch64)
const SYS_GET_MEMPOLICY: stdlib::c_long = 236;
@platform(linux)
@arch(aarch64)
const SYS_SCHED_SETAFFINITY: stdlib::c_long = 122;
@platform(linux)
@arch(aarch64)
const SYS_GETCPU: stdlib::c_long = 168;

@platform(linux)
const MPOL_DEFAULT: usize = 0;
@platform(linux)
const MPOL_PREFERRED: usize = 1;
@platform(linux)
const MPOL_BIND: usize = 2;
@platform(linux)
const MPOL_INTERLEAVE: usize = 3;
@platform(linux)
const MPOL_MF_MOVE: usize = 2;
@platform(linux)
const MPOL_F_NODE: usize = 1;
@platform(linux)
const MPOL_F_ADDR: usize = 2;

/// Parses a Linux sysfs integer range list (e.g., `"0,2-3,8-11"`) into bitmask `bits`,
/// returning `max_id + 1` or `0` if empty or invalid.
pub const fn parse_sysfs_list(text: str, bits: []mut u64) usize {
    let mut max_plus_one: usize = 0;
    let mut i: usize = 0;
    let n = text.len();
    while i < n {
        while i < n && (text.byte_at(i) == ' ' as u8 || text.byte_at(i) == '\n' as u8 || text.byte_at(i) == '\r' as u8 || text.byte_at(
            i,
        ) == ',' as u8) {
            i = i + 1;
        }
        if i >= n {
            break;
        }
        let mut a: usize = 0;
        let mut saw_a = false;
        while i < n && text.byte_at(i) >= '0' as u8 && text.byte_at(i) <= '9' as u8 {
            a = a * 10 + (text.byte_at(i) - '0' as u8) as usize;
            saw_a = true;
            i = i + 1;
        }
        if !saw_a {
            break;
        }
        let mut b = a;
        if i < n && text.byte_at(i) == '-' as u8 {
            i = i + 1;
            b = 0;
            let mut saw_b = false;
            while i < n && text.byte_at(i) >= '0' as u8 && text.byte_at(i) <= '9' as u8 {
                b = b * 10 + (text.byte_at(i) - '0' as u8) as usize;
                saw_b = true;
                i = i + 1;
            }
            if !saw_b || b < a {
                break;
            }
        }
        let mut cur = a;
        while cur <= b {
            let word = cur / 64;
            if word < bits.len() {
                bits[word] |= 1u64 << (cur % 64) as u64;
            }
            if cur + 1 > max_plus_one {
                max_plus_one = cur + 1;
            }
            if cur == b {
                break;
            }
            cur = cur + 1;
        }
    }
    return max_plus_one;
}

fn affinity_disabled() bool {
    switch penv::get("SC_NUMA_NO_AFFINITY") {
        Ok(Some(v)) => {
            return v.as_str() == "1";
        },
        _ => {
            return false;
        },
    }
}

@platform(linux)
fn read_sysfs_text(path: str) Option<String> {
    let opts = pfs::OpenOptions {
        read: true,
        write: false,
        append: false,
        create: false,
        create_new: false,
        truncate: false,
        mode: 0,
    };
    let mut f = switch pfs::open(path, opts) {
        Ok(file) => file,
        Err(_) => {
            return None;
        },
    };
    let mut buf: [u8; 512] = [0; 512];
    let n = switch f.read(&mut buf[0..512]) {
        Ok(k) => k,
        Err(_) => {
            return None;
        },
    };
    let mut s = String::new();
    s.reserve(n);
    for i in 0..n {
        s.push_byte(buf[i]);
    }
    return Some(s);
}

@platform(linux)
const MAX_CACHED_NODES: usize = 16;
@platform(linux)
static mut G_NODE_COUNT: usize = 0;
@platform(linux)
static mut G_NODE_MASK_STATE: [i32; 16] = [0; 16];
@platform(linux)
static mut G_NODE_MASKS: [u64; 256] = [0; 256];

/// Returns the number of online NUMA nodes (at least `1`).
@platform(linux)
pub fn node_count() usize {
    let cached = unsafe atomic::load_usize(&mut G_NODE_COUNT, 1);
    if cached != 0 {
        return cached;
    }
    let n = switch read_sysfs_text("/sys/devices/system/node/online") {
        Some(txt) => {
            let mut empty: [u64; 4] = [0; 4];
            let k = parse_sysfs_list(&txt, &mut empty[0..4]);
            if k > 0 {
                k
            } else {
                1
            }
        },
        None => 1,
    };
    unsafe atomic::store_usize(&mut G_NODE_COUNT, n, 2);
    return n;
}

/// Returns `1` on single-node (UMA) platforms.
@platform(!linux)
pub fn node_count() usize {
    return 1;
}

@platform(linux)
fn node_cpumask(node: usize, out: &mut [u64; 16]) bool {
    if node < MAX_CACHED_NODES {
        let sp = (unsafe &mut G_NODE_MASK_STATE[node]) as *mut i32;
        loop {
            let st = unsafe atomic::load_i32(sp, 1);
            if st == 2 {
                let base = node * 16;
                for i in 0..16usize {
                    out[i] = unsafe G_NODE_MASKS[base + i];
                }
                return true;
            }
            if st == 3 {
                return false;
            }
            if st == 0 && unsafe atomic::cas_i32(sp, 0, 1, false, 4, 0) {
                let path = format("/sys/devices/system/node/node{}/cpulist", node);
                let ok = switch read_sysfs_text(&path) {
                    Some(txt) => {
                        let mut mask: [u64; 16] = [0; 16];
                        if parse_sysfs_list(&txt, &mut mask[0..16]) > 0 {
                            let base = node * 16;
                            for i in 0..16usize {
                                unsafe G_NODE_MASKS[base + i] = mask[i];
                                out[i] = mask[i];
                            }
                            true
                        } else {
                            false
                        }
                    },
                    None => false,
                };
                unsafe atomic::store_i32(
                    sp,
                    if ok {
                        2
                    } else {
                        3
                    },
                    2,
                );
                return ok;
            }
            sc_runtime::sc_rt_thread_yield();
        }
    }
    let path = format("/sys/devices/system/node/node{}/cpulist", node);
    let txt = switch read_sysfs_text(&path) {
        Some(s) => s,
        None => {
            return false;
        },
    };
    return parse_sysfs_list(&txt, &mut out[0..16]) > 0;
}

/// Preloads cached NUMA topology and per-node CPU masks synchronously before workers start.
@platform(linux)
pub fn warm_topology() {
    let n = node_count();
    if n <= 1 {
        return;
    }
    let lim = if n < MAX_CACHED_NODES {
        n
    } else {
        MAX_CACHED_NODES
    };
    let mut tmp: [u64; 16] = [0; 16];
    for node in 0..lim {
        let _ = node_cpumask(node, &mut tmp);
    }
}

/// No-op on single-node (UMA) platforms.
@platform(!linux)
pub fn warm_topology() {}

/// Returns the NUMA node backing virtual address `ptr`, or `-1` on query failure.
@platform(linux)
pub fn node_of(ptr: *const void) i32 {
    if ptr == null {
        return -1;
    }
    let mut node: i32 = -1;
    let rc = unsafe syscall(
        SYS_GET_MEMPOLICY,
        (&mut node) as *mut i32,
        null as *mut u64,
        0usize,
        ptr,
        MPOL_F_NODE | MPOL_F_ADDR,
    );
    if rc == 0 && node >= 0 {
        return node;
    }
    if node_count() == 1 {
        return 0;
    }
    return -1;
}

/// Returns `0` for any non-null `ptr` (or `-1` for `null`) on UMA platforms.
@platform(!linux)
pub fn node_of(ptr: *const void) i32 {
    if ptr == null {
        return -1;
    }
    return 0;
}

/// Returns the advisory logical CPU index currently running this thread via `getcpu`.
@platform(linux)
pub fn current_cpu() i32 {
    let mut cpu: u32 = 0;
    let mut node: u32 = 0;
    let rc = unsafe syscall(SYS_GETCPU, &mut cpu, &mut node, null as *mut void);
    if rc == 0 {
        return cpu as i32;
    }
    return 0;
}

/// Returns the advisory logical CPU index currently running this thread via `pthread_cpu_number_np`.
@platform(macos | ios)
pub fn current_cpu() i32 {
    let mut cpu: usize = 0;
    if unsafe pthread_cpu_number_np(&mut cpu) == 0 {
        return cpu as i32;
    }
    return 0;
}

/// Returns the advisory logical CPU index currently running this thread via `GetCurrentProcessorNumber`.
@platform(windows)
pub fn current_cpu() i32 {
    return (unsafe GetCurrentProcessorNumber()) as i32;
}

/// Returns `0` on targets without a current-CPU query.
@platform(android | wasm)
pub fn current_cpu() i32 {
    return 0;
}

/// Returns the NUMA node currently running this thread.
@platform(linux)
pub fn current_node() usize {
    let mut cpu: u32 = 0;
    let mut node: u32 = 0;
    let rc = unsafe syscall(SYS_GETCPU, &mut cpu, &mut node, null as *mut void);
    if rc == 0 {
        let nc = node_count();
        let n = node as usize;
        return if n < nc {
            n
        } else {
            0
        };
    }
    return 0;
}

/// Returns `0` on UMA platforms.
@platform(!linux)
pub fn current_node() usize {
    return 0;
}

/// Pins the calling OS thread to all CPUs belonging to NUMA `node`, returning `true` on success.
@platform(linux)
pub fn pin_thread_to_node(node: usize) bool {
    if affinity_disabled() {
        return false;
    }
    if node >= node_count() {
        return false;
    }
    let mut mask: [u64; 16] = [0; 16];
    if !node_cpumask(node, &mut mask) {
        return false;
    }
    let rc = unsafe syscall(SYS_SCHED_SETAFFINITY, 0i32, 128usize, (&mask[0]) as *const u64);
    return rc == 0;
}

/// Returns `true` for node `0` (no-op) and `false` otherwise on UMA platforms.
@platform(!linux)
pub fn pin_thread_to_node(node: usize) bool {
    if affinity_disabled() {
        return false;
    }
    return node == 0;
}

/// Pins the calling OS thread to logical CPU `cpu` (disabled when `SC_NUMA_NO_AFFINITY=1`).
@platform(linux)
pub fn pin_thread_to_cpu(cpu: usize) bool {
    if affinity_disabled() || cpu >= 1024 || cpu >= sc_runtime::sc_rt_ncpu() {
        return false;
    }
    let mut mask: [u64; 16] = [0; 16];
    mask[cpu / 64] = 1u64 << (cpu % 64) as u64;
    return unsafe syscall(SYS_SCHED_SETAFFINITY, 0i32, 128usize, (&mask[0]) as *const u64) == 0;
}

/// Pins the calling OS thread to logical CPU `cpu` via `SetThreadAffinityMask`.
@platform(windows)
pub fn pin_thread_to_cpu(cpu: usize) bool {
    if affinity_disabled() || cpu >= 64 || cpu >= sc_runtime::sc_rt_ncpu() {
        return false;
    }
    return unsafe SetThreadAffinityMask(GetCurrentThread(), 1usize << cpu) != 0;
}

/// Returns `false` because hard CPU pinning is unsupported on this target.
@platform(macos | ios | android | wasm)
pub fn pin_thread_to_cpu(_cpu: usize) bool {
    return false;
}

/// Pins the calling OS thread to the CPU set in bitmask `mask` (`mask[c / 64] & (1 << (c % 64))`).
@platform(linux)
pub fn pin_thread_to_cpus(mask: []u64) bool {
    if affinity_disabled() || mask.len() == 0 {
        return false;
    }
    let mut buf: [u64; 16] = [0; 16];
    let n = if mask.len() > 16 {
        16usize
    } else {
        mask.len()
    };
    let mut any = false;
    for i in 0..n {
        buf[i] = mask[i];
        if buf[i] != 0 {
            any = true;
        }
    }
    if !any {
        return false;
    }
    return unsafe syscall(SYS_SCHED_SETAFFINITY, 0i32, 128usize, (&buf[0]) as *const u64) == 0;
}

/// Pins the calling OS thread to the CPU set in bitmask `mask` via `SetThreadAffinityMask`.
@platform(windows)
pub fn pin_thread_to_cpus(mask: []u64) bool {
    if affinity_disabled() || mask.len() == 0 || mask[0] == 0 {
        return false;
    }
    return unsafe SetThreadAffinityMask(GetCurrentThread(), mask[0] as usize) != 0;
}

/// Returns `false` because CPU affinity masks are unsupported on this target.
@platform(macos | ios | android | wasm)
pub fn pin_thread_to_cpus(_mask: []u64) bool {
    return false;
}

/// Applies NUMA placement `policy` to mapped pages `[ptr, ptr + len)` via Linux `mbind`.
///
/// Safety: `[ptr, ptr + len)` must be a valid mapped address range.
@platform(linux)
pub unsafe fn set_memory_policy(ptr: *mut void, len: usize, policy: MemPolicy) bool {
    if ptr == null || len == 0 {
        return false;
    }
    switch policy {
        Default => {
            return syscall(SYS_MBIND, ptr, len, MPOL_DEFAULT, null as *const u64, 0usize, 0usize) == 0;
        },
        Preferred(node) => {
            if node >= 256 {
                return false;
            }
            let mut nmask: [u64; 4] = [0; 4];
            nmask[node / 64] = 1u64 << (node % 64) as u64;
            return syscall(SYS_MBIND, ptr, len, MPOL_PREFERRED, (&nmask[0]) as *const u64, 257usize, MPOL_MF_MOVE) == 0;
        },
        Bind(node) => {
            if node >= 256 {
                return false;
            }
            let mut nmask: [u64; 4] = [0; 4];
            nmask[node / 64] = 1u64 << (node % 64) as u64;
            return syscall(SYS_MBIND, ptr, len, MPOL_BIND, (&nmask[0]) as *const u64, 257usize, MPOL_MF_MOVE) == 0;
        },
        Interleave(mask_in) => {
            let mut m = mask_in;
            if m == 0 {
                let nc = node_count();
                m = if nc >= 64 {
                    u64::MAX
                } else {
                    (1u64 << nc as u64) - 1
                };
            }
            let nmask: [u64; 4] = [m, 0, 0, 0];
            return syscall(SYS_MBIND, ptr, len, MPOL_INTERLEAVE, (&nmask[0]) as *const u64, 257usize, MPOL_MF_MOVE) == 0;
        },
    }
}

/// Validates `ptr`/`len` and returns `true` for node 0 / `Default` on UMA platforms.
///
/// Safety: Matches the cross-platform `set_memory_policy` contract.
@platform(!linux)
pub unsafe fn set_memory_policy(ptr: *mut void, len: usize, policy: MemPolicy) bool {
    if ptr == null || len == 0 {
        return false;
    }
    return switch policy {
        Default => true,
        Preferred(node) => node == 0,
        Bind(node) => node == 0,
        Interleave(mask) => mask == 0 || (mask & 1) != 0,
    };
}

@platform(linux)
fn round_up_page(bytes: usize) usize {
    let ps = sc_runtime::sc_rt_page_size();
    let p = if ps == 0 {
        4096usize
    } else {
        ps
    };
    return bytes + p - 1 & ~(p - 1);
}

/// Allocates `bytes` aligned to `align` under NUMA `policy`; release with [`free_with_policy`].
///
/// Safety: `align` must be a power of two; returned pointer must be freed with identical arguments.
@platform(linux)
pub unsafe fn alloc_with_policy(policy: MemPolicy, bytes: usize, align: usize) *mut u8 {
    if bytes == 0 {
        return null;
    }
    let eff_align = if align == 0 {
        1usize
    } else {
        align
    };
    let ps = sc_runtime::sc_rt_page_size();
    let p = if ps == 0 {
        4096usize
    } else {
        ps
    };
    if bytes >= p && eff_align <= p {
        let map_len = round_up_page(bytes);
        let ptr = mmap(null, map_len, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
        if ptr == null || ptr as isize == -1 {
            return null;
        }
        let _ = set_memory_policy(ptr, map_len, policy);
        return ptr as *mut u8;
    }
    return host_alloc_aligned(bytes, eff_align);
}

/// Releases memory allocated by [`alloc_with_policy`].
///
/// Safety: `ptr`, `bytes`, and `align` must match a live [`alloc_with_policy`] allocation.
@platform(linux)
pub unsafe fn free_with_policy(ptr: *mut u8, bytes: usize, align: usize) {
    if ptr == null || bytes == 0 {
        return;
    }
    let eff_align = if align == 0 {
        1usize
    } else {
        align
    };
    let ps = sc_runtime::sc_rt_page_size();
    let p = if ps == 0 {
        4096usize
    } else {
        ps
    };
    if bytes >= p && eff_align <= p {
        let map_len = round_up_page(bytes);
        {
            let _ = munmap(ptr, map_len);
        }
        return;
    }
    host_free_aligned(ptr);
}

/// Allocates `bytes` aligned to `align` on UMA platforms; release with [`free_with_policy`].
///
/// Safety: `align` must be a power of two; returned pointer must be freed with identical arguments.
@platform(!linux)
pub unsafe fn alloc_with_policy(_policy: MemPolicy, bytes: usize, align: usize) *mut u8 {
    if bytes == 0 {
        return null;
    }
    let eff_align = if align == 0 {
        1usize
    } else {
        align
    };
    return host_alloc_aligned(bytes, eff_align);
}

/// Releases memory allocated by [`alloc_with_policy`].
///
/// Safety: `ptr` and `bytes` must match a live [`alloc_with_policy`] allocation.
@platform(!linux)
pub unsafe fn free_with_policy(ptr: *mut u8, bytes: usize, _align: usize) {
    if ptr == null || bytes == 0 {
        return;
    }
    host_free_aligned(ptr);
}

/// Allocates `bytes` aligned to `align` preferring NUMA `node`; release with [`free_on_node`].
///
/// Safety: `align` must be a power of two; returned pointer must be freed with identical arguments.
pub unsafe fn alloc_on_node(node: usize, bytes: usize, align: usize) *mut u8 {
    return alloc_with_policy(MemPolicy::Bind(node), bytes, align);
}

/// Releases memory allocated by [`alloc_on_node`].
///
/// Safety: `ptr`, `bytes`, and `align` must match a live [`alloc_on_node`] allocation.
pub unsafe fn free_on_node(ptr: *mut u8, bytes: usize, align: usize) {
    free_with_policy(ptr, bytes, align);
}
