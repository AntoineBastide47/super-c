// Online CPU count and host cache/core topology queries for the platform layer.
// Runtime ISA feature detection lives in `std::cpu::detect`.

import sc_runtime;
import std::cpu::topology as topo;

/// Returns the number of online logical CPUs (at least `1`; always `1` on WASI).
pub fn count() Result<usize, IoError> {
    return Ok(sc_runtime::sc_rt_ncpu());
}

/// Returns the host CPU core counts, cache hierarchy, cache-line size, and sibling topology.
pub fn topology() topo::CpuTopology {
    return topo::topology();
}

/// Returns the number of physical CPU cores excluding SMT siblings (at least `1`).
pub fn physical_count() usize {
    return topo::physical_cores();
}

/// Returns the host L1 data cache line size in bytes.
pub fn cache_line_size() usize {
    return topo::cache_line_size();
}
