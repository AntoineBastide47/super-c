// Data-parallel chunk runner for compiler passes over `std::parallel::data`.
// Invokes `f(ctx, c)` for `c in 0..n` on worker threads (or serially when `jobs == 1` or `n < 2`)
// and blocks until all chunks complete.
import std::parallel::data as dpar;

// Trampoline closure capturing a parallel-for callback `f` and opaque `ctx` across chunk dispatches.
struct ChunkCtx {
    f: fn(*mut void, usize) void,
    ctx: *mut void,
}

// Safety: caller's `ctx` outlives `chunks` and each chunk writes disjoint output slots.
unsafe extend ChunkCtx as Send {}
unsafe extend ChunkCtx as Sync {}

pub(package) fn chunks(n: usize, jobs: u32, f: fn(*mut void, usize) void, ctx: *mut void) {
    if jobs == 1 || n < 2 {
        for c in 0..n {
            f(ctx, c);
        }
        return;
    }
    let cc = ChunkCtx { f: f, ctx: ctx };
    dpar::range_with(
        0..n,
        dpar::Options { schedule: dpar::Schedule::Dynamic, grain_size: 1 },
        |c: usize| {
            let g = cc.f;
            g(cc.ctx, c);
        },
    );
}
