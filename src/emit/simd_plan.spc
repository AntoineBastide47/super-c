// Vector lowering planner: maps a vector operation, lane type, and lane count to a backend table
// entry (`Package::simd_table`), a split-chunk entry, or a scalar lane loop. Pure over its
// arguments and the sorted table (no global state or worker-order dependence); CPU features select
// instructions without changing language-level results.
import ast::ast as *;
import ir::core as ir;
import ir::cpu_features as cf;

pub(package) const PF_SCALAR: u8 = 0;
pub(package) const PF_NATIVE: u8 = 1;
pub(package) const PF_SPLIT: u8 = 2;

/// Lowering plan for one vector operation.
/// For `PF_SPLIT`, `entry` runs `chunks` times over `chunk_lanes` in lane order; `combine` is the
/// lane-wise reduction entry that folds the upper half onto the lower half (`IR_NONE` otherwise).
pub(package) struct Plan {
    pub(package) form: u8,
    pub(package) entry: u32,
    pub(package) combine: u32,
    pub(package) chunk_lanes: u64,
    pub(package) chunks: u64,
}

/// Total sort order for `Package::simd_table`: key ascending, feature count descending (feature
/// sets are closed under `implies`, so narrower extensions outrank base sets), bitmask, then decl.
pub(package) const fn entry_cmp(x: &cf::SimdEntry, y: &cf::SimdEntry) i32 {
    if x.key != y.key {
        return pick(x.key < y.key, -1, 1);
    }
    let cx = cf::count(x.fs);
    let cy = cf::count(y.fs);
    if cx != cy {
        return pick(cx > cy, -1, 1);
    }
    if x.fs.w[0] != y.fs.w[0] || x.fs.w[1] != y.fs.w[1] {
        return pick(x.fs.w[1] < y.fs.w[1] || x.fs.w[1] == y.fs.w[1] && x.fs.w[0] < y.fs.w[0], -1, 1);
    }
    return pick((x.module as u64 << 32 | x.node as u64) < (y.module as u64 << 32 | y.node as u64), -1, 1);
}

/// Effective vector width cap in bits under `fs` and preferred `width` (`--simd-width`).
/// Caps AVX-512 at 256 bits unless `width >= 512` to avoid 512-bit clock throttling.
pub(package) const fn max_bits(fs: cf::CpuFeatureSet, width: u32) u32 {
    return pick(width >= 512 || !cf::has(fs, cf::F_AVX512F), 512u32, 256u32);
}

/// Return the index of the highest-feature `tab` entry matching `(op, t, r, n)` within `bits`
/// (AVX-512 entries only), or `-1` on miss. Gather and scatter widen indices to 64 bits.
pub(package) const fn find(
    tab: &Vector<cf::SimdEntry>,
    fs: cf::CpuFeatureSet,
    op: u32,
    t: BuiltinType,
    r: BuiltinType,
    n: u64,
    bits: u32,
) i64 {
    let rb = pick(lane_wise(op) && bt_lane_bits(r) > bt_lane_bits(t), bt_lane_bits(r), bt_lane_bits(t));
    let gs = op == ir::OP_SIMD + ir::SIMD_GATHER as u32 || op == ir::OP_SIMD + ir::SIMD_SCATTER as u32;
    let w = pick(gs, (n * 64).min(512), n * rb as u64);
    let key = op as u64 | t as u64 << 16 | r as u64 << 24 | n << 32;
    let mut lo: usize = 0;
    let mut hi = tab.len();
    while lo < hi {
        let mid = (lo + hi) / 2;
        if tab.at(mid).key < key {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    while lo < tab.len() && tab.at(lo).key == key {
        let e = tab.at(lo);
        if cf::contains(fs, e.fs) && (w <= bits as u64 || !cf::has(e.fs, cf::F_AVX512F)) {
            return lo as i64;
        }
        lo += 1;
    }
    return -1;
}

/// Select the lowering plan for `op` over `lanes` of `t` producing `r` under `fs` and `width`.
/// Precedence: native entry within preferred width, widest valid split chunk, native entry wider
/// than preferred width, then scalar lane loop.
pub(package) const fn plan(
    tab: &Vector<cf::SimdEntry>,
    fs: cf::CpuFeatureSet,
    op: u32,
    t: BuiltinType,
    r: BuiltinType,
    lanes: u64,
    width: u32,
) Plan {
    let mut p = Plan { form: PF_SCALAR, entry: 0, combine: ir::IR_NONE, chunk_lanes: lanes, chunks: 1 };
    let bits = max_bits(fs, width);
    let e = find(tab, fs, op, t, r, lanes, bits);
    if e >= 0 {
        p.form = PF_NATIVE;
        p.entry = e as u32;
        return p;
    }
    let cop = combine_op(op);
    let mut c = pick(lane_wise(op) || cop != ir::OP_COUNT, lanes / 2, 0);
    while c >= 1 {
        let ce = find(tab, fs, op, t, r, c, bits);
        let ke = if cop == ir::OP_COUNT {
            0i64
        } else {
            find(tab, fs, cop, t, t, c, bits)
        };
        if ce >= 0 && ke >= 0 {
            p.form = PF_SPLIT;
            p.entry = ce as u32;
            p.combine = pick(cop == ir::OP_COUNT, ir::IR_NONE, ke as u32);
            p.chunk_lanes = c;
            p.chunks = lanes / c;
            return p;
        }
        c /= 2;
    }
    // No split applies: a native entry wider than `bits` (such as 512-bit compress) still beats a scalar loop.
    let w = if bits < 512 {
        find(tab, fs, op, t, r, lanes, 512)
    } else {
        -1
    };
    if w >= 0 {
        p.form = PF_NATIVE;
        p.entry = w as u32;
    }
    return p;
}

const fn lane_wise(op: u32) bool {
    let sc = ir::op_simd_code(op);
    if sc < 0 {
        return op != ir::OP_ANY_LANES && op != ir::OP_ALL_LANES;
    }
    let c = sc as u8;
    let r = ir::simd_op(c).rule;
    return r == ir::SR_VEC || r == ir::SR_MASK || r == ir::SR_CHOOSE || r == ir::SR_LANES || r == ir::SR_CHANGED || r == ir::SR_LOAD || r == ir::SR_STORE || c == ir::SIMD_LOAD_MASKED || c == ir::SIMD_STORE_MASKED || c == ir::SIMD_PAIRWISE_ADD_WIDEN || c == ir::SIMD_PAIRWISE_DOT || c == ir::SIMD_DOT4_ADD;
}

const fn combine_op(op: u32) u32 {
    let sc = ir::op_simd_code(op);
    if sc < 0 {
        return ir::OP_COUNT;
    }
    let c = sc as u8;
    let k = if c == ir::SIMD_REDUCE_ADD_TREE {
        ir::OP_ADD
    } else if c == ir::SIMD_REDUCE_MUL_TREE {
        ir::OP_MUL
    } else if c == ir::SIMD_REDUCE_ADD {
        ir::OP_SIMD + ir::SIMD_WRAP_ADD as u32
    } else if c == ir::SIMD_REDUCE_MUL {
        ir::OP_SIMD + ir::SIMD_WRAP_MUL as u32
    } else if c == ir::SIMD_REDUCE_MIN {
        ir::OP_SIMD + ir::SIMD_MIN as u32
    } else if c == ir::SIMD_REDUCE_MAX {
        ir::OP_SIMD + ir::SIMD_MAX as u32
    } else if c == ir::SIMD_REDUCE_AND {
        ir::OP_AND
    } else if c == ir::SIMD_REDUCE_OR {
        ir::OP_OR
    } else if c == ir::SIMD_REDUCE_XOR {
        ir::OP_XOR
    } else {
        ir::OP_COUNT
    };
    return k;
}
