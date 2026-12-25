// Shared test helpers for stdlib tests: byte-recording Hasher, counting Allocator, and Secret<u8> hex formatting.
import std::spec::seq as *;
import std::crypto::secret as *;

/// A hasher that records the stream into the vector `out` points to, so a test compares the bytes a value
/// feeds. A write changes that vector, not the tape: the tape's state is the handle.
@derive(Copy)
pub struct Tape {
    out: *mut Vector<u8>,
}

extend Tape {
    pub const fn of(out: &mut Vector<u8>) Tape {
        return Tape { out: out };
    }
}

extend Tape as Hasher {
    spec fn after(self: &Tape, bytes: Seq<u8>) Tape {
        return *self;
    }

    pub fn write(self: &mut Tape, bytes: []u8) {
        for b in bytes {
            let v = unsafe &mut *self.out;
            if v.len() < isize::MAX as usize {
                v.push(b);
            }
        }
    }

    pub fn finish(self: &Tape) u64 {
        return (unsafe (*self.out).len()) as u64;
    }
}

/// The exact byte stream `v.hash_into` writes to a `Hasher`.
pub fn tape_of<T: Hash>(v: &T) Vector<u8> {
    let mut out = Vector::<u8>::new();
    let mut t = Tape::of(&mut out);
    v.hash_into(&mut t);
    return out;
}

/// Counts of calls and live bytes seen by a `Counting` upstream allocator forwarding to `Global`.
pub struct Counts {
    pub allocs: usize,
    pub deallocs: usize,
    pub reallocs: usize,
    pub live_bytes: usize,
}

/// Stateful upstream allocator wrapping `Global` and updating a `Counts` record.
@derive(Copy)
pub struct Counting {
    pub c: *mut Counts,
}

extend Counting as Allocator {
    spec fn owns(ptr: *mut void, size: usize, align: usize) bool {
        return Global::owns(ptr, size, align);
    }

    pub unsafe fn alloc(self: &mut Counting, size: usize, align: usize) *mut void {
        (*self.c).allocs += 1;
        (*self.c).live_bytes += size;
        let mut g = Global {};
        return g.alloc(size, align);
    }

    pub unsafe fn realloc(self: &mut Counting, ptr: *mut void, old_size: usize, new_size: usize, align: usize) *mut void {
        if ptr == null {
            (*self.c).allocs += 1;
        } else {
            (*self.c).reallocs += 1;
        }
        (*self.c).live_bytes = (*self.c).live_bytes - old_size + new_size;
        let mut g = Global {};
        return g.realloc(ptr, old_size, new_size, align);
    }

    pub unsafe fn dealloc(self: &mut Counting, ptr: *mut void, size: usize, align: usize) {
        (*self.c).deallocs += 1;
        (*self.c).live_bytes -= size;
        let mut g = Global {};
        g.dealloc(ptr, size, align);
    }
}

pub const fn counting(c: &mut Counts) Counting {
    return Counting { c: c };
}

/// Lowercase hex encoding of secret bytes `b` (test-only declassification).
pub fn secret_hex(b: []Secret<u8>) String {
    let digits = "0123456789abcdef";
    let mut s = String::new();
    for x in b {
        let v = x.declassify();
        s.push_byte(digits.byte_at((v >> 4) as usize));
        s.push_byte(digits.byte_at((v & 15) as usize));
    }
    return s;
}
