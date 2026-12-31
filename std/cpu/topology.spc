// Allocation-free CPU cache hierarchy and core topology queries (`CpuTopology`, `CacheLevel`).
// Reports L1i/L1d/L2/L3 cache capacities, cache-line size, physical/performance/logical (SMT) core
// counts, and shared last-level-cache sibling groups via sysctlbyname (macOS/iOS), sysfs
// (Linux/Android), GetLogicalProcessorInformationEx (Windows), or single-core fallback (WASI).
import sc_runtime;

/// Maximum shared-cache sibling groups stored inline in [`CpuTopology`].
pub const MAX_SIBLING_GROUPS: usize = 32;

/// Capacity, line size, and sharing degree of one CPU cache level.
@derive(Copy, Eq)
pub struct CacheLevel {
    pub size_bytes: usize, /// capacity of one cache instance in bytes (`0` if absent or unknown)
    pub line_size: usize, /// cache line size in bytes (`0` if unknown)
    pub shared_by: usize, /// logical CPUs sharing one cache instance (`0` if absent or unknown)
}

/// Bitmask of up to 256 logical CPUs sharing one last-level cache instance.
@derive(Copy)
pub struct SiblingGroup {
    pub mask: [u64; 4], /// bit `cpu % 64` of `mask[cpu / 64]` marks membership of logical CPU `cpu`
    pub cpu_count: usize, /// number of logical CPUs in this group
}

extend SiblingGroup {
    /// Return an empty sibling group with zero CPUs.
    pub const fn empty() SiblingGroup {
        return SiblingGroup { mask: [0, 0, 0, 0], cpu_count: 0 };
    }

    /// Return `true` if logical CPU index `cpu` is a member of this group (`false` for `cpu >= 256`).
    pub const fn contains(self: &Self, cpu: usize) bool {
        if cpu >= 256 {
            return false;
        }
        return (self.mask[cpu / 64] >> (cpu % 64) as u64 & 1) != 0;
    }

    /// Return the lowest logical CPU index in this group, or `-1` when empty.
    pub const fn first_cpu(self: &Self) i32 {
        for w in 0..4usize {
            let bits = self.mask[w];
            if bits != 0 {
                for b in 0..64usize {
                    if (bits >> b as u64 & 1) != 0 {
                        return (w * 64 + b) as i32;
                    }
                }
            }
        }
        return -1;
    }
}

extend SiblingGroup as Eq {
    spec fn equiv(self: &SiblingGroup, other: &SiblingGroup) bool {
        return self.cpu_count == other.cpu_count && self.mask[0] == other.mask[0] && self.mask[1] == other.mask[1] && self.mask[2] == other.mask[2] && self.mask[3] == other.mask[3];
    }

    pub fn eq(self: &SiblingGroup, other: &SiblingGroup) bool {
        return self.cpu_count == other.cpu_count && self.mask[0] == other.mask[0] && self.mask[1] == other.mask[1] && self.mask[2] == other.mask[2] && self.mask[3] == other.mask[3];
    }

    lemma equiv_refl(a: &SiblingGroup) {}

    lemma equiv_sym(a: &SiblingGroup, b: &SiblingGroup) {}

    lemma equiv_trans(a: &SiblingGroup, b: &SiblingGroup, c: &SiblingGroup) {}
}

/// Snapshot of host CPU core counts, cache hierarchy, and shared-LLC sibling groups.
@derive(Copy)
pub struct CpuTopology {
    pub logical_cores: usize, /// online logical CPUs (SMT threads), always `>= 1`
    pub physical_cores: usize, /// physical CPU cores, always in `1..=logical_cores`
    pub performance_cores: usize, /// performance CPU cores (P-cores on hybrid CPUs, else `physical_cores`), always in `1..=logical_cores`
    pub cache_line_size: usize, /// L1 data cache line size in bytes (128 on Apple Silicon, 64 on x86-64/Linux arm64)
    pub l1i: CacheLevel, /// L1 instruction cache (performance cluster on asymmetric CPUs)
    pub l1d: CacheLevel, /// L1 data cache (performance cluster on asymmetric CPUs)
    pub l2: CacheLevel, /// L2 unified cache (performance cluster on asymmetric CPUs)
    pub l3: CacheLevel, /// L3 unified cache (`size_bytes == 0` when absent)
    pub llc_groups: [SiblingGroup; MAX_SIBLING_GROUPS], /// distinct last-level-cache sibling groups
    pub llc_group_count: usize, /// number of populated entries in `llc_groups`
}

extend CpuTopology {
    /// Return hardware threads per physical core (`1` when SMT is absent or disabled).
    pub const fn smt_threads_per_core(self: &Self) usize {
        if self.physical_cores == 0 {
            return 1;
        }
        let r = self.logical_cores / self.physical_cores;
        return if r == 0 {
            1
        } else {
            r
        };
    }

    /// Return `true` when simultaneous multithreading (SMT) is active (`logical_cores > physical_cores`).
    pub const fn has_smt(self: &Self) bool {
        return self.logical_cores > self.physical_cores;
    }

    /// Return the last-level cache descriptor (`l3` if present, else `l2`, else `l1d`).
    pub const fn llc(self: &Self) CacheLevel {
        if self.l3.size_bytes > 0 {
            return self.l3;
        }
        if self.l2.size_bytes > 0 {
            return self.l2;
        }
        return self.l1d;
    }

    /// Return the total capacity of one last-level cache instance in bytes (`0` if unknown).
    pub const fn llc_bytes(self: &Self) usize {
        return self.llc().size_bytes;
    }

    /// Return the per-sharing-core last-level cache budget in bytes (`0` if unknown).
    pub const fn llc_bytes_per_core(self: &Self) usize {
        let c = self.llc();
        if c.size_bytes == 0 {
            return 0;
        }
        let div = if c.shared_by == 0 {
            1usize
        } else {
            c.shared_by
        };
        return c.size_bytes / div;
    }

    /// Return a slice over the populated shared-cache [`SiblingGroup`] entries.
    pub const fn groups(self: &Self) []SiblingGroup {
        return &self.llc_groups[0..self.llc_group_count];
    }
}

/// Parse a Linux sysfs size string with optional `K`/`M`/`G` binary suffix into bytes (`0` on invalid input).
pub const fn parse_size_text(text: str) usize {
    let n = text.len();
    let mut val: usize = 0;
    let mut i: usize = 0;
    while i < n && (text.byte_at(i) == b' ' || text.byte_at(i) == b'\t' || text.byte_at(i) == b'\n' || text.byte_at(i) == b'\r') {
        i += 1;
    }
    let mut any = false;
    while i < n && text.byte_at(i) >= b'0' && text.byte_at(i) <= b'9' {
        val = val * 10 + (text.byte_at(i) - b'0') as usize;
        any = true;
        i += 1;
    }
    if !any {
        return 0;
    }
    if i < n {
        let s = text.byte_at(i);
        if s == b'K' || s == b'k' {
            return val * 1024;
        }
        if s == b'M' || s == b'm' {
            return val * 1024 * 1024;
        }
        if s == b'G' || s == b'g' {
            return val * 1024 * 1024 * 1024;
        }
    }
    return val;
}

/// Parse a Linux sysfs CPU range list (such as `"0-3,8-11\n"`) into a [`SiblingGroup`] bitmask.
///
/// Note: CPU indices `>= 256` are ignored.
pub const fn parse_cpu_list(text: str) SiblingGroup {
    let mut g = SiblingGroup::empty();
    let n = text.len();
    let mut i: usize = 0;
    while i < n {
        while i < n && (text.byte_at(i) == b',' || text.byte_at(i) == b' ' || text.byte_at(i) == b'\n' || text.byte_at(
            i,
        ) == b'\r' || text.byte_at(i) == b'\t') {
            i += 1;
        }
        if i >= n {
            break;
        }
        let mut lo: usize = 0;
        let mut have_lo = false;
        while i < n && text.byte_at(i) >= b'0' && text.byte_at(i) <= b'9' {
            lo = lo * 10 + (text.byte_at(i) - b'0') as usize;
            have_lo = true;
            i += 1;
        }
        if !have_lo {
            while i < n && text.byte_at(i) != b',' {
                i += 1;
            }
            continue;
        }
        let mut hi = lo;
        if i < n && text.byte_at(i) == b'-' {
            i += 1;
            hi = 0;
            let mut have_hi = false;
            while i < n && text.byte_at(i) >= b'0' && text.byte_at(i) <= b'9' {
                hi = hi * 10 + (text.byte_at(i) - b'0') as usize;
                have_hi = true;
                i += 1;
            }
            if !have_hi {
                hi = lo;
            }
        }
        if hi < lo {
            continue;
        }
        let mut c = lo;
        while c <= hi && c < 256 {
            let w = c / 64;
            let bit = 1u64 << (c % 64) as u64;
            if (g.mask[w] & bit) == 0 {
                g.mask[w] |= bit;
                g.cpu_count += 1;
            }
            c += 1;
        }
    }
    return g;
}

@platform(macos | ios)
@arch(aarch64)
const fn default_line_size() usize {
    return 128;
}

@platform(macos | ios)
@arch(!aarch64)
const fn default_line_size() usize {
    return 64;
}

@platform(linux | android | windows | wasm)
const fn default_line_size() usize {
    return 64;
}

const fn make_range_group(start: usize, count: usize) SiblingGroup {
    let mut g = SiblingGroup::empty();
    let end = if start + count > 256 {
        256usize
    } else {
        start + count
    };
    let mut c = start;
    while c < end {
        g.mask[c / 64] |= 1u64 << (c % 64) as u64;
        g.cpu_count += 1;
        c += 1;
    }
    return g;
}

const fn empty_topology() CpuTopology {
    let z = CacheLevel { size_bytes: 0, line_size: 0, shared_by: 0 };
    return CpuTopology {
        logical_cores: 1,
        physical_cores: 1,
        performance_cores: 1,
        cache_line_size: default_line_size(),
        l1i: z,
        l1d: z,
        l2: z,
        l3: z,
        llc_groups: [SiblingGroup::empty(); MAX_SIBLING_GROUPS],
        llc_group_count: 0,
    };
}

@platform(macos | ios)
extern "C" "sys/sysctl.h" {
    fn sysctlbyname(name: *const char, oldp: *mut void, oldlenp: *mut usize, newp: *const void, newlen: usize) i32;
}

@platform(macos | ios)
fn sysctl_u64(name: *const char) usize {
    let mut val: u64 = 0;
    let mut sz: usize = sizeof(u64);
    if unsafe sysctlbyname(name, &mut val, &mut sz, null, 0) == 0 {
        if sz == 4 {
            let mut v32: u32 = 0;
            let mut sz32: usize = 4;
            if unsafe sysctlbyname(name, &mut v32, &mut sz32, null, 0) == 0 {
                return v32 as usize;
            }
        }
        return val as usize;
    }
    return 0;
}

// Query Apple Darwin CPU/cache topology via `sysctlbyname`.
// Uses `hw.perflevel0.*` (P-core cluster) cache sizes when present on Apple Silicon and
// synthesizes per-L2 LLC sibling groups when no shared L3 cache exists.
@platform(macos | ios)
fn query_topology() CpuTopology {
    // 1. Read core counts and cache line size, falling back to runtime CPU count and arch default.
    let mut t = empty_topology();
    let logical = sysctl_u64("hw.logicalcpu");
    let physical = sysctl_u64("hw.physicalcpu");
    let line = sysctl_u64("hw.cachelinesize");
    t.logical_cores = if logical > 0 {
        logical
    } else {
        sc_runtime::sc_rt_ncpu()
    };
    t.physical_cores = if physical > 0 && physical <= t.logical_cores {
        physical
    } else {
        t.logical_cores
    };
    t.cache_line_size = if line > 0 {
        line
    } else {
        default_line_size()
    };

    // 2. Populate L1/L2/L3 cache descriptors and partition CPUs into LLC sibling groups.
    let smt = t.smt_threads_per_core();
    let p0_l1i = sysctl_u64("hw.perflevel0.l1icachesize");
    let p0_l1d = sysctl_u64("hw.perflevel0.l1dcachesize");
    let p0_l2 = sysctl_u64("hw.perflevel0.l2cachesize");
    let l1i = if p0_l1i > 0 {
        p0_l1i
    } else {
        sysctl_u64("hw.l1icachesize")
    };
    let l1d = if p0_l1d > 0 {
        p0_l1d
    } else {
        sysctl_u64("hw.l1dcachesize")
    };
    let l2 = if p0_l2 > 0 {
        p0_l2
    } else {
        sysctl_u64("hw.l2cachesize")
    };
    let l3 = sysctl_u64("hw.l3cachesize");

    let p0_phys = sysctl_u64("hw.perflevel0.physicalcpu");
    let p0_cpus = sysctl_u64("hw.perflevel0.logicalcpu");
    t.performance_cores = if p0_phys > 0 && p0_phys <= t.logical_cores {
        p0_phys
    } else if p0_cpus > 0 && p0_cpus <= t.logical_cores {
        p0_cpus
    } else {
        t.physical_cores
    };
    let p0_per_l2 = sysctl_u64("hw.perflevel0.cpusperl2");
    let p1_cpus = sysctl_u64("hw.perflevel1.logicalcpu");
    let p1_per_l2 = sysctl_u64("hw.perflevel1.cpusperl2");

    if l1i > 0 {
        t.l1i = CacheLevel { size_bytes: l1i, line_size: t.cache_line_size, shared_by: smt };
    }
    if l1d > 0 {
        t.l1d = CacheLevel { size_bytes: l1d, line_size: t.cache_line_size, shared_by: smt };
    }
    if l2 > 0 {
        let l2_sh = if p0_per_l2 > 0 {
            p0_per_l2
        } else {
            smt
        };
        t.l2 = CacheLevel { size_bytes: l2, line_size: t.cache_line_size, shared_by: l2_sh };
    }
    if l3 > 0 {
        t.l3 = CacheLevel { size_bytes: l3, line_size: t.cache_line_size, shared_by: t.logical_cores };
        t.llc_groups[0] = make_range_group(0, t.logical_cores);
        t.llc_group_count = 1;
    } else if p0_cpus > 0 && p0_per_l2 > 0 {
        let mut cur: usize = 0;
        let mut rem = p0_cpus;
        while rem > 0 && t.llc_group_count < MAX_SIBLING_GROUPS {
            let chunk = if rem < p0_per_l2 {
                rem
            } else {
                p0_per_l2
            };
            t.llc_groups[t.llc_group_count] = make_range_group(cur, chunk);
            t.llc_group_count += 1;
            cur += chunk;
            rem -= chunk;
        }
        if p1_cpus > 0 {
            let per1 = if p1_per_l2 > 0 {
                p1_per_l2
            } else {
                p1_cpus
            };
            let mut rem1 = p1_cpus;
            while rem1 > 0 && t.llc_group_count < MAX_SIBLING_GROUPS {
                let chunk = if rem1 < per1 {
                    rem1
                } else {
                    per1
                };
                t.llc_groups[t.llc_group_count] = make_range_group(cur, chunk);
                t.llc_group_count += 1;
                cur += chunk;
                rem1 -= chunk;
            }
        }
    } else {
        t.llc_groups[0] = make_range_group(0, t.logical_cores);
        t.llc_group_count = 1;
    }
    return t;
}

@platform(linux | android)
extern "C" "fcntl.h" {
    fn open(path: *const char, flags: i32, ...) i32;
}

@platform(linux | android)
extern "C" "unistd.h" {
    fn read(fd: i32, buf: *mut void, count: usize) isize;
    fn close(fd: i32) i32;
}

@platform(linux | android)
fn sysfs_read(path: *const char, buf: []mut u8) usize {
    let fd = unsafe open(path, 0);
    if fd < 0 {
        return 0;
    }
    let n = unsafe read(fd, buf.ptr, buf.len());
    unsafe {
        let _ = close(fd);
    }
    if n <= 0 {
        return 0;
    }
    return n as usize;
}

@platform(linux | android)
fn write_bytes(dst: []mut u8, pos: usize, s: str) usize {
    let n = s.len();
    let mut p = pos;
    for i in 0..n {
        if p + 1 >= dst.len() {
            break;
        }
        dst[p] = s.byte_at(i);
        p += 1;
    }
    dst[p] = 0;
    return p;
}

@platform(linux | android)
fn write_uint(dst: []mut u8, pos: usize, v: usize) usize {
    let mut tmp: [u8; 24] = [0; 24];
    let mut n: usize = 0;
    let mut x = v;
    if x == 0 {
        tmp[0] = b'0';
        n = 1;
    } else {
        while x > 0 && n < 24 {
            tmp[n] = (b'0' as usize + x % 10) as u8;
            x /= 10;
            n += 1;
        }
    }
    let mut p = pos;
    let mut k = n;
    while k > 0 && p + 1 < dst.len() {
        k -= 1;
        dst[p] = tmp[k];
        p += 1;
    }
    dst[p] = 0;
    return p;
}

@platform(linux | android)
fn build_cache_path(dst: []mut u8, cpu: usize, idx: usize, leaf: str) *const char {
    let mut p = write_bytes(dst, 0, "/sys/devices/system/cpu/cpu");
    p = write_uint(dst, p, cpu);
    p = write_bytes(dst, p, "/cache/index");
    p = write_uint(dst, p, idx);
    p = write_bytes(dst, p, "/");
    let _ = write_bytes(dst, p, leaf);
    return dst.ptr as *const char;
}

@platform(linux | android)
fn build_topo_path(dst: []mut u8, cpu: usize, leaf: str) *const char {
    let mut p = write_bytes(dst, 0, "/sys/devices/system/cpu/cpu");
    p = write_uint(dst, p, cpu);
    p = write_bytes(dst, p, "/topology/");
    let _ = write_bytes(dst, p, leaf);
    return dst.ptr as *const char;
}

// Query Linux/Android CPU/cache topology from `/sys/devices/system/cpu/cpu*/{cache,topology}`.
// Scans up to 8 cache indices on CPU 0 to classify L1/L2/L3 and identify the LLC index, then
// deduplicates physical cores and LLC sibling groups by counting only each group's lowest CPU ID.
@platform(linux | android)
fn query_topology() CpuTopology {
    let mut t = empty_topology();
    let ncpu = sc_runtime::sc_rt_ncpu();
    t.logical_cores = if ncpu > 0 {
        ncpu
    } else {
        1
    };

    // 1. Inspect CPU 0's sysfs cache hierarchy to fill L1/L2/L3 metadata and locate the LLC index.
    let mut path: [u8; 128] = [0; 128];
    let mut buf: [u8; 256] = [0; 256];
    let mut llc_idx: usize = 99;
    let mut max_level: usize = 0;

    for idx in 0..8usize {
        let pn = build_cache_path(&mut path[0..128], 0, idx, "level");
        let ln = sysfs_read(pn, &mut buf[0..256]);
        if ln == 0 {
            continue;
        }
        let level = parse_size_text(unsafe str::from_raw(&buf[0], ln));
        let ps = build_cache_path(&mut path[0..128], 0, idx, "size");
        let sn = sysfs_read(ps, &mut buf[0..256]);
        let size_bytes = if sn > 0 {
            parse_size_text(unsafe str::from_raw(&buf[0], sn))
        } else {
            0
        };
        let pl = build_cache_path(&mut path[0..128], 0, idx, "coherency_line_size");
        let cln = sysfs_read(pl, &mut buf[0..256]);
        let line_size = if cln > 0 {
            parse_size_text(unsafe str::from_raw(&buf[0], cln))
        } else {
            t.cache_line_size
        };
        let psh = build_cache_path(&mut path[0..128], 0, idx, "shared_cpu_list");
        let shn = sysfs_read(psh, &mut buf[0..256]);
        let shared = if shn > 0 {
            parse_cpu_list(unsafe str::from_raw(&buf[0], shn)).cpu_count
        } else {
            1
        };
        let pt = build_cache_path(&mut path[0..128], 0, idx, "type");
        let tn = sysfs_read(pt, &mut buf[0..256]);
        let is_inst = tn > 0 && (buf[0] == b'I' || buf[0] == b'i');
        let cl = CacheLevel { size_bytes: size_bytes, line_size: line_size, shared_by: shared };
        if level == 1 {
            if is_inst {
                t.l1i = cl;
            } else {
                t.l1d = cl;
                if line_size > 0 {
                    t.cache_line_size = line_size;
                }
            }
        } else if level == 2 {
            t.l2 = cl;
        } else if level == 3 {
            t.l3 = cl;
        }
        if !is_inst && level >= max_level && size_bytes > 0 {
            max_level = level;
            llc_idx = idx;
        }
    }

    // 2. Walk per-CPU thread/LLC sibling lists (capped at 256 CPUs) and keep canonical group leaders.
    let scan = if t.logical_cores > 256 {
        256usize
    } else {
        t.logical_cores
    };
    let mut phys: usize = 0;
    for cpu in 0..scan {
        let pth = build_topo_path(&mut path[0..128], cpu, "thread_siblings_list");
        let n = sysfs_read(pth, &mut buf[0..256]);
        if n > 0 {
            let g = parse_cpu_list(unsafe str::from_raw(&buf[0], n));
            if g.first_cpu() == cpu as i32 {
                phys += 1;
            }
        }
        if llc_idx < 8 && t.llc_group_count < MAX_SIBLING_GROUPS {
            let psh = build_cache_path(&mut path[0..128], cpu, llc_idx, "shared_cpu_list");
            let gn = sysfs_read(psh, &mut buf[0..256]);
            if gn > 0 {
                let g = parse_cpu_list(unsafe str::from_raw(&buf[0], gn));
                if g.first_cpu() == cpu as i32 {
                    t.llc_groups[t.llc_group_count] = g;
                    t.llc_group_count += 1;
                }
            }
        }
    }
    t.physical_cores = if phys > 0 && phys <= t.logical_cores {
        phys
    } else {
        t.logical_cores
    };
    t.performance_cores = t.physical_cores;
    if t.llc_group_count == 0 {
        t.llc_groups[0] = make_range_group(0, t.logical_cores);
        t.llc_group_count = 1;
    }
    return t;
}

@platform(windows)
extern "C" "windows.h" {
    fn GetLogicalProcessorInformationEx(rel: u32, buf: *mut void, len: *mut u32) i32;
}

@platform(windows)
const fn read_u16_le(b: []u8, off: usize) u16 {
    return b[off] as u16 | b[off + 1] as u16 << 8;
}

@platform(windows)
const fn read_u32_le(b: []u8, off: usize) u32 {
    return b[off] as u32 | b[off + 1] as u32 << 8 | b[off + 2] as u32 << 16 | b[off + 3] as u32 << 24;
}

@platform(windows)
const fn read_u64_le(b: []u8, off: usize) u64 {
    return read_u32_le(b, off) as u64 | read_u32_le(b, off + 4) as u64 << 32;
}

@platform(windows)
const fn popcount64(x: u64) usize {
    let mut v = x;
    let mut c: usize = 0;
    while v != 0 {
        v &= v - 1;
        c += 1;
    }
    return c;
}

// Query Windows CPU/cache topology via `GetLogicalProcessorInformationEx` (relations Core=0, Cache=2).
// Parses variable-length `SYSTEM_LOGICAL_PROCESSOR_INFORMATION_EX` records into L1/L2/L3 descriptors
// and deduplicated highest-level cache sibling groups.
@platform(windows)
fn query_topology() CpuTopology {
    let mut t = empty_topology();
    let ncpu = sc_runtime::sc_rt_ncpu();
    t.logical_cores = if ncpu > 0 {
        ncpu
    } else {
        1
    };

    // 1. Count physical cores from `RelationProcessorCore` (0) records.
    let mut buf: [u8; 16384] = [0; 16384];

    let mut len: u32 = 16384;
    if unsafe GetLogicalProcessorInformationEx(0, &mut buf[0], &mut len) != 0 {
        let mut off: usize = 0;
        let mut phys: usize = 0;
        while off + 8 <= len as usize {
            let sz = read_u32_le(buf[0..16384], off + 4) as usize;
            if sz < 8 || off + sz > len as usize {
                break;
            }
            phys += 1;
            off += sz;
        }
        if phys > 0 && phys <= t.logical_cores {
            t.physical_cores = phys;
        } else {
            t.physical_cores = t.logical_cores;
        }
    } else {
        t.physical_cores = t.logical_cores;
    }
    t.performance_cores = t.physical_cores;

    // 2. Parse `RelationCache` (2) records for L1/L2/L3 metadata, then collect deduplicated LLC groups.
    let mut clen: u32 = 16384;
    let mut llc_level: u8 = 0;
    if unsafe GetLogicalProcessorInformationEx(2, &mut buf[0], &mut clen) != 0 {
        let mut off: usize = 0;
        while off + 56 <= clen as usize {
            let sz = read_u32_le(buf[0..16384], off + 4) as usize;
            if sz < 56 || off + sz > clen as usize {
                break;
            }
            let level = buf[off + 8];
            let line = read_u16_le(buf[0..16384], off + 10) as usize;
            let csz = read_u32_le(buf[0..16384], off + 12) as usize;
            let ctype = read_u32_le(buf[0..16384], off + 16);
            let mask = read_u64_le(buf[0..16384], off + 40);
            let shared = popcount64(mask);
            let cl = CacheLevel {
                size_bytes: csz,
                line_size: line,
                shared_by: if shared > 0 {
                    shared
                } else {
                    1
                },
            };
            if level == 1 {
                if ctype == 1 {
                    if t.l1i.size_bytes == 0 {
                        t.l1i = cl;
                    }
                } else if t.l1d.size_bytes == 0 {
                    t.l1d = cl;
                    if line > 0 {
                        t.cache_line_size = line;
                    }
                }
            } else if level == 2 {
                if t.l2.size_bytes == 0 {
                    t.l2 = cl;
                }
            } else if level == 3 && t.l3.size_bytes == 0 {
                t.l3 = cl;
            }
            if ctype != 1 && level > llc_level && csz > 0 {
                llc_level = level;
            }
            off += sz;
        }

        if llc_level > 0 {
            off = 0;
            while off + 56 <= clen as usize && t.llc_group_count < MAX_SIBLING_GROUPS {
                let sz = read_u32_le(buf[0..16384], off + 4) as usize;
                if sz < 56 || off + sz > clen as usize {
                    break;
                }
                let level = buf[off + 8];
                let ctype = read_u32_le(buf[0..16384], off + 16);
                if level == llc_level && ctype != 1 {
                    let mask = read_u64_le(buf[0..16384], off + 40);
                    let grp = read_u16_le(buf[0..16384], off + 48) as usize;
                    let mut sg = SiblingGroup::empty();
                    if grp < 4 {
                        sg.mask[grp] = mask;
                        sg.cpu_count = popcount64(mask);
                    }
                    if sg.cpu_count > 0 {
                        let mut dup = false;
                        for k in 0..t.llc_group_count {
                            if t.llc_groups[k] == sg {
                                dup = true;
                                break;
                            }
                        }
                        if !dup {
                            t.llc_groups[t.llc_group_count] = sg;
                            t.llc_group_count += 1;
                        }
                    }
                }
                off += sz;
            }
        }
    }
    if t.llc_group_count == 0 {
        t.llc_groups[0] = make_range_group(0, t.logical_cores);
        t.llc_group_count = 1;
    }
    return t;
}

@platform(wasm)
fn query_topology() CpuTopology {
    let mut t = empty_topology();
    let n = sc_runtime::sc_rt_ncpu();
    t.logical_cores = n;
    t.physical_cores = n;
    t.performance_cores = n;
    t.llc_groups[0] = make_range_group(0, n);
    t.llc_group_count = 1;
    return t;
}

/// Query the host CPU core counts, cache hierarchy, and shared-LLC sibling groups.
pub fn topology() CpuTopology {
    return query_topology();
}

/// Return the number of online logical CPUs (SMT hardware threads), always `>= 1`.
pub fn logical_cores() usize {
    return query_topology().logical_cores;
}

/// Return the number of physical CPU cores (excluding SMT siblings), always `>= 1`.
pub fn physical_cores() usize {
    return query_topology().physical_cores;
}

/// Return the number of performance CPU cores (P-cores on hybrid CPUs, else `physical_cores`), always `>= 1`.
pub fn performance_cores() usize {
    return query_topology().performance_cores;
}

/// Return the host L1 data cache line size in bytes.
pub fn cache_line_size() usize {
    return query_topology().cache_line_size;
}

/// Return the total capacity of one last-level cache instance in bytes (`0` if unknown).
pub fn llc_bytes() usize {
    return query_topology().llc_bytes();
}

/// Return the per-sharing-core last-level cache share in bytes (`0` if unknown).
pub fn llc_bytes_per_core() usize {
    return query_topology().llc_bytes_per_core();
}
