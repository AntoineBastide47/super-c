// Shared byte-recording Hasher for stdlib hashing tests.
import std::spec::seq as *;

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
