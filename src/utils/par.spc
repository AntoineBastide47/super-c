// Fixed chunks of a pass on worker threads: `chunks` runs stackless data-parallel jobs and waits for them.
import std::parallel::data as dpar;

// Shared context for a `chunks` call.
struct ChunkCtx {
    f: fn(*mut void, usize) void,
    ctx: *mut void,
}

// The context is the caller's, which outlives the call; each chunk writes its own outputs alone.
unsafe extend ChunkCtx as Send {}
unsafe extend ChunkCtx as Sync {}

/// `f(ctx, c)` for each chunk `c` in `0..n`: on worker threads, or in order on this thread when `jobs` is 1.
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
