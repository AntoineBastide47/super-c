// Weighted in-flight memory gate for parallel compiler tasks, configured by
// `SC_BUILD_MEM_BUDGET`. Parks submitters when live estimated bytes would exceed the budget,
// while always admitting a single oversized task when no other task is live. Budget 0
// disables gating.
import stdlib;
import std::parallel::atomics as atm;
import std::parallel::sync as psy;

/// Weighted memory gate bounding live estimated task bytes; `budget == 0` disables gating.
/// A task larger than `budget` is admitted alone whenever `live == 0`.
pub(package) struct Ctl {
    live: atm::Atomic<u64>,
    waiters: atm::Atomic<u32>,
    mu: psy::Mutex<u32>,
    cv: psy::Condvar,
    budget: u64,
}

extend Ctl {
    pub(package) fn new(budget: u64) Ctl {
        return Ctl {
            live: atm::Atomic::<u64>::new(0u64),
            waiters: atm::Atomic::<u32>::new(0u32),
            mu: psy::Mutex::<u32>::new(0),
            cv: psy::Condvar::new(),
            budget: budget,
        };
    }

    pub(package) fn acquire(self: &Self, bytes: u64) {
        if self.budget == 0 || bytes == 0 {
            return;
        }
        let mut cur = self.live.load(atm::MemoryOrder::Relaxed);
        while cur == 0 || bytes <= self.budget && cur <= self.budget - bytes {
            if self.live.compare_exchange_weak(cur, cur + bytes, atm::MemoryOrder::AcqRel, atm::MemoryOrder::Relaxed) {
                return;
            }
            cur = self.live.load(atm::MemoryOrder::Relaxed);
        }
        let _ = self.waiters.fetch_add(1, atm::MemoryOrder::SeqCst);
        let g = self.mu.lock();
        loop {
            let c = self.live.load(atm::MemoryOrder::SeqCst);
            if c == 0 || bytes <= self.budget && c <= self.budget - bytes {
                if self.live.compare_exchange(c, c + bytes, atm::MemoryOrder::SeqCst, atm::MemoryOrder::Relaxed) {
                    break;
                }
                continue;
            }
            self.cv.wait_masked(&g);
        }
        let _ = self.waiters.fetch_sub(1, atm::MemoryOrder::SeqCst);
    }

    pub(package) fn release(self: &Self, bytes: u64) {
        if self.budget == 0 || bytes == 0 {
            return;
        }
        let _ = self.live.fetch_sub(bytes, atm::MemoryOrder::SeqCst);
        if self.waiters.load(atm::MemoryOrder::SeqCst) != 0 {
            let _g = self.mu.lock();
            self.cv.notify_all();
        }
    }
}

/// Parse a non-negative byte count with optional `K`/`M`/`G` suffix (powers of 1024).
/// Returns `None` on invalid syntax or `u64` overflow.
pub(package) const fn parse_size(s: str) Option<u64> {
    let mut v: u64 = 0;
    let mut i: usize = 0;
    while i < s.len() && s.byte_at(i) >= b'0' && s.byte_at(i) <= b'9' {
        let d = (s.byte_at(i) - b'0') as u64;
        if v > (0xFFFFFFFFFFFFFFFFu64 - d) / 10 {
            return None;
        }
        v = v * 10 + d;
        i += 1;
    }
    let mut scale: u64 = 1;
    if i == 0 {
        return None;
    }
    if i + 1 == s.len() {
        let c = s.byte_at(i) | 0x20u8;
        if c == b'k' {
            scale = 1024;
        } else if c == b'm' {
            scale = 1024u64 * 1024;
        } else if c == b'g' {
            scale = 1024u64 * 1024 * 1024;
        } else {
            return None;
        }
    } else if i != s.len() {
        return None;
    }
    if v > 0xFFFFFFFFFFFFFFFFu64 / scale {
        return None;
    }
    return Some(v * scale);
}

/// Read `SC_BUILD_MEM_BUDGET` as bytes (0 when unset or empty); exits with status 1 if malformed.
pub(package) fn budget_from_env() u64 {
    let e = stdlib::get_env("SC_BUILD_MEM_BUDGET").unwrap_or(String::new());
    if e.len() == 0 {
        return 0;
    }
    let v = parse_size(&e);
    if v.is_none() {
        eprintln("error: SC_BUILD_MEM_BUDGET must be a whole byte count with an optional K, M or G suffix");
        unsafe stdlib::exit(1);
    }
    return v.unwrap();
}
