// NUMA topology discovery, page placement, and thread affinity substrate.
//
// Linux: direct syscalls (`mbind`, `get_mempolicy`, `sched_setaffinity`) and `/sys/devices/system/node`
// sysfs files — zero dependency on `libnuma`.
// Other targets (macOS, iOS, Android, Windows, WASI): honest single-node (UMA) implementation.

import sc_runtime;
import stdlib;
import string as cstring;
import std::platform::env as penv;
import std::platform::fs as pfs;

@platform(!windows)
extern "C" "stdlib.h" {
    fn posix_memalign(memptr: *mut *mut void, alignment: usize, size: usize) i32;
}

@platform(windows)
extern "C" "malloc.h" {
    fn _aligned_malloc(size: usize, alignment: usize) *mut void;
    fn _aligned_free(memblock: *mut void) void;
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
    let rc = unsafe posix_memalign(&mut out, a, bytes);
    if rc != 0 {
        return null;
    }
    return out as *mut u8;
}

@platform(!windows)
unsafe fn host_free_aligned(ptr: *mut u8) {
    unsafe stdlib::free(ptr);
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
    return (unsafe _aligned_malloc(bytes, a)) as *mut u8;
}

@platform(windows)
unsafe fn host_free_aligned(ptr: *mut u8) {
    unsafe _aligned_free(ptr);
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
@arch(aarch64)
const SYS_MBIND: stdlib::c_long = 235;
@platform(linux)
@arch(aarch64)
const SYS_GET_MEMPOLICY: stdlib::c_long = 236;
@platform(linux)
@arch(aarch64)
const SYS_SCHED_SETAFFINITY: stdlib::c_long = 122;

@platform(linux)
const MPOL_BIND: usize = 2;
@platform(linux)
const MPOL_MF_MOVE: usize = 2;
@platform(linux)
const MPOL_F_NODE: usize = 1;
@platform(linux)
const MPOL_F_ADDR: usize = 2;

/// Parse a Linux sysfs integer range list (e.g. `"0"`, `"0-1"`, `"0,2-3,8-11"`), calling `on_id` for each ID
/// and returning `max_id + 1` (or 0 if empty/unparseable).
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
pub fn node_count() usize {
    switch read_sysfs_text("/sys/devices/system/node/online") {
        Some(txt) => {
            let mut empty: [u64; 4] = [0; 4];
            let n = parse_sysfs_list(&txt, &mut empty[0..4]);
            return if n > 0 {
                n
            } else {
                1
            };
        },
        None => {
            return 1;
        },
    }
}

@platform(!linux)
pub fn node_count() usize {
    return 1;
}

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

@platform(!linux)
pub fn node_of(ptr: *const void) i32 {
    if ptr == null {
        return -1;
    }
    return 0;
}

@platform(linux)
pub fn pin_thread_to_node(node: usize) bool {
    if affinity_disabled() {
        return false;
    }
    if node >= node_count() {
        return false;
    }
    let path = format("/sys/devices/system/node/node{}/cpulist", node);
    let txt = switch read_sysfs_text(&path) {
        Some(s) => s,
        None => {
            return false;
        },
    };
    let mut mask: [u64; 16] = [0; 16];
    let ncpus = parse_sysfs_list(&txt, &mut mask[0..16]);
    if ncpus == 0 {
        return false;
    }
    let rc = unsafe syscall(SYS_SCHED_SETAFFINITY, 0i32, 128usize, (&mask[0]) as *const u64);
    return rc == 0;
}

@platform(!linux)
pub fn pin_thread_to_node(node: usize) bool {
    if affinity_disabled() {
        return false;
    }
    return node == 0;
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

@platform(linux)
pub unsafe fn alloc_on_node(node: usize, bytes: usize, align: usize) *mut u8 {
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
        let ptr = unsafe mmap(null, map_len, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
        if ptr == null || ptr as isize == -1 {
            return null;
        }
        if node < 256 {
            let mut nmask: [u64; 4] = [0; 4];
            nmask[node / 64] = 1u64 << (node % 64) as u64;
            let _ = unsafe syscall(
                SYS_MBIND,
                ptr,
                map_len,
                MPOL_BIND,
                (&nmask[0]) as *const u64,
                257usize,
                MPOL_MF_MOVE,
            );
        }
        return ptr as *mut u8;
    }
    return unsafe host_alloc_aligned(bytes, eff_align);
}

@platform(linux)
pub unsafe fn free_on_node(ptr: *mut u8, bytes: usize, align: usize) {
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
        unsafe {
            let _ = munmap(ptr, map_len);
        }
        return;
    }
    unsafe host_free_aligned(ptr);
}

@platform(!linux)
pub unsafe fn alloc_on_node(_node: usize, bytes: usize, align: usize) *mut u8 {
    if bytes == 0 {
        return null;
    }
    let eff_align = if align == 0 {
        1usize
    } else {
        align
    };
    return unsafe host_alloc_aligned(bytes, eff_align);
}

@platform(!linux)
pub unsafe fn free_on_node(ptr: *mut u8, bytes: usize, _align: usize) {
    if ptr == null || bytes == 0 {
        return;
    }
    unsafe host_free_aligned(ptr);
}
