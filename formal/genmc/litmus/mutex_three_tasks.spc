// GenMC litmus test: 3 threads contend on an Acquire/Release atomic mutex protecting a non-atomic counter.
import std::mem::ptr as mptr;
import std::parallel::atomics as atomics;
import std::parallel::thread as thread;

struct Shared {
    lock: atomics::Atomic<i32>,
    counter: i32,
}

unsafe extend Shared as Send {}
unsafe extend Shared as Sync {}

fn lock_acquire(l: &atomics::Atomic<i32>) {
    while l.swap(1, atomics::MemoryOrder::Acquire) != 0 {}
}

fn lock_release(l: &atomics::Atomic<i32>) {
    l.store(0, atomics::MemoryOrder::Release);
}

fn main() i32 {
    let mut sh = Shared { lock: atomics::Atomic::<i32>::new(0), counter: 0 };
    let p = ((&mut sh) as *mut Shared) as usize;

    let t1 = thread::spawn(
        move (|| {
            let s = unsafe &mut *mptr::from_addr_mut::<Shared>(p);
            lock_acquire(&s.lock);
            s.counter = s.counter + 1;
            lock_release(&s.lock);
        }),
    );
    let t2 = thread::spawn(
        move (|| {
            let s = unsafe &mut *mptr::from_addr_mut::<Shared>(p);
            lock_acquire(&s.lock);
            s.counter = s.counter + 1;
            lock_release(&s.lock);
        }),
    );
    lock_acquire(&sh.lock);
    sh.counter = sh.counter + 1;
    lock_release(&sh.lock);

    t1.join();
    t2.join();
    assert(sh.counter == 3, "mutex lost an update");
    return 0;
}
