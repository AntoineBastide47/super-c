// Online core count and CPU cache/core topology queries (run-time ISA features are `std::cpu::detect`).
// Unstable, internal to std and the compiler.
import sc_runtime;
import std::cpu::topology as topo;

/// The number of online logical CPUs, at least 1: one on WASI, whose module runs on one thread.
pub fn count() Result<usize, IoError> {
    return Ok(sc_runtime::sc_rt_ncpu());
}

/// Host CPU core counts, L1i/L1d/L2/L3 cache hierarchy, cache-line size, and shared-cache sibling groups.
pub fn topology() topo::CpuTopology {
    return topo::topology();
}

/// Number of physical CPU cores (excluding SMT siblings), at least 1.
pub fn physical_count() usize {
    return topo::physical_cores();
}

/// Host L1 data cache line size in bytes.
pub fn cache_line_size() usize {
    return topo::cache_line_size();
}
