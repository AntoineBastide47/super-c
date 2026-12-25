// Runtime CPU feature detection and cached one-time function dispatch.
// Queries CPUID/XGETBV (x86_64), sysctlbyname (macOS/iOS), getauxval (Linux/Android),
// IsProcessorFeaturePresent (Windows aarch64), or build flags (wasm32). Compile-time enabled
// features are present by definition; detection selects code paths only.
import atomic;
import std::cpu;
import sc_cpu;
import string;

/// Return the union of runtime-detected and compile-time enabled CPU features.
///
/// Note: caches the first OS query in a process-wide atomic word.
@always_inline
pub fn features() cpu::CpuFeatures {
    return cpu::CpuFeatures {
        bits: [sc_cpu::sc_cpu_word() & ~sc_cpu::READY_BIT | TARGET_FEATURES[0], TARGET_FEATURES[1]],
    };
}

/// Query the operating system for currently available CPU features without build flags.
///
/// Note: executes a fresh OS query on every call; use [`features`] for the cached union.
pub fn detected() cpu::CpuFeatures {
    let mut w: [u64; 2] = [0, 0];
    unsafe sc_cpu::sc_cpu_detected_words(&mut w[0]);
    return cpu::CpuFeatures { bits: w };
}

/// Return the CPU features enabled at compile time via target baseline and flags.
pub const fn static_features() cpu::CpuFeatures {
    let mut w: [u64; 2] = [0, 0];
    unsafe sc_cpu::sc_cpu_static_words(&mut w[0]);
    return cpu::CpuFeatures { bits: w };
}

/// Return `true` if the host supports CPU feature `f`.
///
/// Complexity: O(1); compile-time enabled features fold to `true`, others issue one acquire load.
@always_inline
pub fn has(f: cpu::Feature) bool {
    let i = f as u64;
    if i >= 63 {
        return false;
    }
    if (TARGET_FEATURES[0] >> i & 1) != 0 {
        return true;
    }
    return (sc_cpu::sc_cpu_word() >> i & 1) != 0;
}

/// Return `true` if the host supports `f` and the OS permits this process to use it.
///
/// Note: requests extended register state where required (such as Linux AMX tile permission via
/// `arch_prctl`, which enlarges signal frames once granted); falls back to [`has`] otherwise.
pub fn request(f: cpu::Feature) bool {
    return sc_cpu::sc_cpu_request(f as i32) != 0;
}

/// Return `true` if the host supports every feature in x86-64 microarchitecture level `l`.
@always_inline
pub fn has_level(l: cpu::Level) bool {
    let fs = l.features();
    let mut mask: u64 = 0;
    for i in 0..fs.len() {
        mask |= 1u64 << fs[i] as u64;
    }
    if (TARGET_FEATURES[0] & mask) == mask {
        return true;
    }
    return (sc_cpu::sc_cpu_word() & mask) == mask;
}

/// Cached function-pointer slot for one [`dispatch`] entry point.
///
/// Note: dedicate one `Dispatch` instance per dispatch table; reusing it across distinct tables
/// returns the first table's cached pointer.
pub struct Dispatch {
    slot: usize,
}

extend Dispatch {
    /// Return an uninitialized dispatch slot (`0` until first resolution).
    pub const fn new() Dispatch {
        return Dispatch { slot: 0 };
    }
}

/// Select and cache the first function in `table` whose feature is present, or `fallback`.
///
/// Safety: `d` must be a valid pointer dedicated exclusively to this `table`, and every entry's
/// `cpu::Feature` must imply all `@target_feature` requirements of its paired function.
/// Complexity: O(1) acquire load after the first call; first call scans `table` and publishes
/// with a release store.
pub unsafe fn dispatch<F: FnPtr, const K: usize>(d: *mut Dispatch, table: [(cpu::Feature, F); K], fallback: F) F {
    let s = atomic::load_usize(d as *mut usize, 1);
    if s != 0 {
        return s as F;
    }
    // Local copy prevents the argument address from escaping on the fast path.
    let rows = table;
    return dispatch_first(
        d,
        ((&rows) as *const [(cpu::Feature, F); K]) as *const (cpu::Feature, usize),
        K,
        fallback as usize,
    ) as F;
}

/// Slow-path resolver for [`dispatch`]: scan `k` `(feature, fn_ptr)` rows and publish to `d`.
///
/// Safety: `d` must point to a valid [`Dispatch`], `rows` must point to `k` initialized
/// `(cpu::Feature, usize)` entries whose function addresses match each feature's requirements,
/// and `fallback` must be a valid function pointer address. Call [`dispatch`] instead.
@noinline
pub unsafe fn dispatch_first(d: *mut Dispatch, rows: *const (cpu::Feature, usize), k: usize, fallback: usize) usize {
    let fs = features();
    let mut f = fallback;
    for i in 0..k {
        let r = rows + i;
        if fs.has((*r).0) {
            // Byte copy avoids treating a function pointer slot as a plain usize object.
            string::memcpy(&mut f, &(*r).1, sizeof(usize));
            break;
        }
    }
    atomic::store_usize(d as *mut usize, f, 2);
    return f;
}
