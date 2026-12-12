// GenMC litmus test: Arc reference counting protocol (Relaxed clone, Release drop + Acquire fence on last drop).
import std::mem::ptr as mptr;
import std::parallel::atomics as atomics;
import std::parallel::thread as thread;

struct ArcBlock {
    refs: atomics::Atomic<usize>,
    payload: i32,
    destroyed: atomics::Atomic<i32>,
}

unsafe extend ArcBlock as Send {}
unsafe extend ArcBlock as Sync {}

fn arc_clone(b: &ArcBlock) {
    let prev = b.refs.fetch_add(1, atomics::MemoryOrder::Relaxed);
    assert(prev >= 1, "cloned dead Arc");
}

fn arc_drop(b: &mut ArcBlock) {
    if b.refs.fetch_sub(1, atomics::MemoryOrder::Release) == 1 {
        atomics::fence(atomics::MemoryOrder::Acquire);
        // Non-atomic read/write of payload is race-free after the Release/Acquire synchronization.
        assert(b.payload == 42, "payload corrupted before destroy");
        b.payload = 0;
        let prev = b.destroyed.fetch_add(1, atomics::MemoryOrder::Relaxed);
        assert(prev == 0, "Arc destroyed more than once");
    }
}

fn main() i32 {
    let mut blk = ArcBlock {
        refs: atomics::Atomic::<usize>::new(1),
        payload: 42,
        destroyed: atomics::Atomic::<i32>::new(0),
    };
    arc_clone(&blk);
    let p = ((&mut blk) as *mut ArcBlock) as usize;

    let t = thread::spawn(
        move (|| {
            let b = unsafe &mut *mptr::from_addr_mut::<ArcBlock>(p);
            assert(b.payload == 42, "holder 2 read valid payload");
            arc_drop(b);
        }),
    );

    assert(blk.payload == 42, "holder 1 read valid payload");
    arc_drop(&mut blk);
    t.join();

    assert(blk.destroyed.load(atomics::MemoryOrder::Acquire) == 1, "Arc destroyed exactly once");
    assert(blk.payload == 0, "payload cleared on destroy");
    return 0;
}
