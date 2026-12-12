// GenMC litmus test: bounded 2-slot SPSC ring channel using Acquire/Release head and tail indices.
import std::mem::ptr as mptr;
import std::parallel::atomics as atomics;
import std::parallel::thread as thread;

struct Ring {
    buf: [i32; 2],
    head: atomics::Atomic<usize>, // consumer read index
    tail: atomics::Atomic<usize>, // producer write index
}

unsafe extend Ring as Send {}
unsafe extend Ring as Sync {}

fn ring_send(r: &mut Ring, v: i32) {
    let t = r.tail.load(atomics::MemoryOrder::Relaxed);
    while t - r.head.load(atomics::MemoryOrder::Acquire) == 2 {}
    r.buf[t & 1] = v;
    r.tail.store(t + 1, atomics::MemoryOrder::Release);
}

fn ring_recv(r: &Ring) i32 {
    let h = r.head.load(atomics::MemoryOrder::Relaxed);
    while r.tail.load(atomics::MemoryOrder::Acquire) == h {}
    let v = r.buf[h & 1];
    r.head.store(h + 1, atomics::MemoryOrder::Release);
    return v;
}

fn main() i32 {
    let mut ring = Ring { buf: [0; 2], head: atomics::Atomic::<usize>::new(0), tail: atomics::Atomic::<usize>::new(0) };
    let p = ((&mut ring) as *mut Ring) as usize;

    let prod = thread::spawn(
        move (|| {
            let r = unsafe &mut *mptr::from_addr_mut::<Ring>(p);
            ring_send(r, 11);
            ring_send(r, 22);
            ring_send(r, 33);
        }),
    );

    let a = ring_recv(&ring);
    let b = ring_recv(&ring);
    let c = ring_recv(&ring);
    prod.join();

    assert(a == 11 && b == 22 && c == 33, "FIFO order violated");
    return 0;
}
