// GenMC litmus test: 3 threads share a 2-permit Acquire/Release CAS semaphore; active count must never exceed 2.
import std::parallel::atomics as atomics;
import std::parallel::thread as thread;

struct SemShared {
    permits: atomics::Atomic<i32>,
    active: atomics::Atomic<i32>,
    done: atomics::Atomic<i32>,
}

unsafe extend SemShared as Send {}
unsafe extend SemShared as Sync {}

fn sem_acquire(sem: &atomics::Atomic<i32>) {
    loop {
        let cur = sem.load(atomics::MemoryOrder::Relaxed);
        if cur > 0 {
            if sem.compare_exchange(cur, cur - 1, atomics::MemoryOrder::Acquire, atomics::MemoryOrder::Relaxed) {
                return;
            }
        }
    }
}

fn sem_release(sem: &atomics::Atomic<i32>) {
    let _ = sem.fetch_add(1, atomics::MemoryOrder::Release);
}

fn worker_step(s: &SemShared) {
    sem_acquire(&s.permits);
    let now = s.active.fetch_add(1, atomics::MemoryOrder::AcqRel) + 1;
    assert(now <= 2, "semaphore exceeded 2 concurrent holders");
    let _ = s.active.fetch_sub(1, atomics::MemoryOrder::AcqRel);
    let _ = s.done.fetch_add(1, atomics::MemoryOrder::Relaxed);
    sem_release(&s.permits);
}

fn main() i32 {
    let sh = SemShared {
        permits: atomics::Atomic::<i32>::new(2),
        active: atomics::Atomic::<i32>::new(0),
        done: atomics::Atomic::<i32>::new(0),
    };
    let p = ((&sh) as *const SemShared) as usize;

    let t1 = thread::spawn(
        move (|| {
            worker_step(unsafe &*(p as *const SemShared));
        }),
    );
    let t2 = thread::spawn(
        move (|| {
            worker_step(unsafe &*(p as *const SemShared));
        }),
    );
    worker_step(&sh);

    t1.join();
    t2.join();
    assert(sh.done.load(atomics::MemoryOrder::Acquire) == 3, "all 3 tasks completed");
    assert(sh.permits.load(atomics::MemoryOrder::Acquire) == 2, "all permits returned");
    return 0;
}
