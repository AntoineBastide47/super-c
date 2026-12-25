// Binary serialization for checked compiler state (prelude image in `driver::prelude_image`).
// `extend T as Persist {}` serializes fields in declaration order; `PlainPersist` types copy raw
// bytes (including bulk copies for `Vector<T>`). Raw pointers require manual `Persist` impls.
// Images are valid only for the exact compiler binary that wrote them.
import stdio;
import string as cstring;
import std::mem::cell;

const WRITE_CHUNK: usize = 1 << 16;

/// Binary output stream operating in memory, sizing-only (`sizing`), or buffered file (`to_file`) mode.
pub(package) struct Writer {
    pub(package) buf: String,
    sizing: bool,
    size: usize,
    file: *mut stdio::FILE, // null unless streaming to a file
    sent: usize,
    failed: bool,
}

extend Writer {
    pub(package) fn new() Writer {
        return Writer { buf: String::new(), sizing: false, size: 0, file: null, sent: 0, failed: false };
    }

    pub(package) fn sizing() Writer {
        return Writer { buf: String::new(), sizing: true, size: 0, file: null, sent: 0, failed: false };
    }

    /// Construct a file-streaming writer that takes ownership of `f` and closes it in `finish`.
    pub(package) fn to_file(f: *mut stdio::FILE) Writer {
        return Writer {
            // Reserve 16 extra bytes past `WRITE_CHUNK` for a trailing `u64` or alignment pad.
            buf: String::with_capacity(WRITE_CHUNK + 16),
            sizing: false,
            size: 0,
            file: f,
            sent: 0,
            failed: false,
        };
    }

    pub(package) const fn as_bytes(self: &Writer) []u8 {
        // Safety: returned slice borrows `self.buf` for the lifetime of `&self`.
        return unsafe Slice::<u8> { ptr: self.buf.as_str().ptr(), len: self.buf.len() };
    }

    pub(package) const fn len(self: &Writer) usize {
        if self.sizing {
            return self.size;
        }
        return self.sent + self.buf.len();
    }

    pub(package) fn bytes(self: &mut Writer, p: *const u8, n: usize) {
        if self.sizing {
            self.size += n;
            return;
        }
        if self.file != null && self.buf.len() + n > WRITE_CHUNK {
            self.send();
            if n >= WRITE_CHUNK {
                // Safety: `self.file` is open until `finish`, and `p` is valid for `n` bytes.
                self.failed = self.failed || unsafe stdio::fwrite(p, 1, n, self.file) != n;
                self.sent += n;
                return;
            }
        }
        // Safety: caller guarantees `p` is valid for `n` readable bytes.
        self.buf.push_str(unsafe str::from_raw(p, n));
    }

    pub(package) fn u64(self: &mut Writer, v: u64) {
        if self.sizing {
            self.size += 8;
            return;
        }
        for i in 0..8 {
            self.buf.push_byte((v >> (i * 8) as u64) as u8);
        }
        self.spill();
    }

    pub(package) fn align(self: &mut Writer) {
        if self.sizing {
            self.size = (self.size + 15) / 16 * 16;
            return;
        }
        while self.len() % 16 != 0 {
            self.buf.push_byte(0);
        }
        self.spill();
    }

    /// Flush buffered bytes, close `self.file`, and return whether all writes and close succeeded.
    pub(package) fn finish(self: &mut Writer) bool {
        self.send();
        let closed = unsafe stdio::fclose(self.file) == 0;
        self.file = null;
        return closed && !self.failed;
    }

    fn spill(self: &mut Writer) {
        if self.file != null && self.buf.len() >= WRITE_CHUNK {
            self.send();
        }
    }

    fn send(self: &mut Writer) {
        let n = self.buf.len();
        self.failed = self.failed || unsafe stdio::fwrite(self.buf.as_str().ptr(), 1, n, self.file) != n;
        self.sent += n;
        self.buf.truncate(0);
    }
}

/// Binary input cursor over a 16-byte-aligned buffer.
/// `ok` latches false on the first read past `len`; subsequent reads yield zeros or null.
pub(package) struct Reader {
    buf: *const u8,
    len: usize,
    at: usize,
    pub(package) ok: bool,
}

extend Reader {
    pub(package) const fn new(buf: *const u8, len: usize) Reader {
        return Reader { buf: buf, len: len, at: 0, ok: true };
    }

    pub(package) const fn left(self: &Reader) usize {
        return self.len - self.at;
    }

    /// Return a pointer to the next `n` bytes and advance, or null and latch `ok = false` past end.
    pub(package) const fn view(self: &mut Reader, n: usize) *const u8 {
        if !self.ok || n > self.len - self.at {
            self.ok = false;
            return null;
        }
        // Safety: bounds check above ensures `self.at + n <= self.len`.
        let p = unsafe (self.buf + self.at);
        self.at += n;
        return p;
    }

    pub(package) const fn bytes(self: &mut Reader, p: *mut u8, n: usize) {
        let src = self.view(n);
        if src == null {
            unsafe cstring::memset(p, 0, n);
            return;
        }
        unsafe cstring::memcpy(p, src, n);
    }

    pub(package) const fn u64(self: &mut Reader) u64 {
        let p = self.view(8);
        let mut v: u64 = 0;
        if p != null {
            for i in 0..8 {
                v = v | (unsafe *(p + i)) as u64 << (i * 8) as u64;
            }
        }
        return v;
    }

    pub(package) const fn align(self: &mut Reader) {
        let pad = (16 - self.at % 16) % 16;
        let _ = self.view(pad);
    }
}

/// Binary serialization interface.
/// `load` fills a value initialized via `zeroed` (whose drop is a no-op for owning `std` types).
/// Default methods serialize fields in declaration order; `PlainPersist` overrides with raw copies.
pub(package) interface Persist {
    fn plain() bool {
        return false;
    }

    fn save(self: &Self, w: &mut Writer) {
        save_fields(self, w);
    }

    fn load(self: &mut Self, r: &mut Reader) {
        load_fields(self, r);
    }
}

pub(package) fn save_bytes<T>(v: &T, w: &mut Writer) {
    w.bytes((v as *const T) as *const u8, sizeof(T));
}

pub(package) const fn load_bytes<T>(v: &mut T, r: &mut Reader) {
    r.bytes((v as *mut T) as *mut u8, sizeof(T));
}

pub(package) fn save_fields<T>(v: &T, w: &mut Writer) {
    inline for f in fields(v) {
        save_one(&f.value, w);
    }
}

pub(package) fn load_fields<T>(v: &mut T, r: &mut Reader) {
    inline for f in fields(v) {
        load_one(&mut f.value, r);
    }
}

pub(package) fn save_one<V: Persist>(v: &V, w: &mut Writer) {
    v.save(w);
}

pub(package) fn load_one<V: Persist>(v: &mut V, r: &mut Reader) {
    v.load(r);
}

pub(package) fn load_new<V: Persist>(r: &mut Reader) V {
    // Safety: `Persist::load` overwrites every field before `v` is observed or dropped.
    let mut v = unsafe zeroed::<V>();
    v.load(r);
    return v;
}

/// Marker for POD types (no pointers or owning fields) whose raw bytes are their wire encoding.
pub(package) interface PlainPersist {}

extend<T: PlainPersist> T as Persist {
    fn plain() bool {
        return true;
    }

    fn save(self: &T, w: &mut Writer) {
        save_bytes(self, w);
    }

    fn load(self: &mut T, r: &mut Reader) {
        load_bytes(self, r);
    }
}

extend u8 as PlainPersist {}
extend u16 as PlainPersist {}
extend u32 as PlainPersist {}
extend u64 as PlainPersist {}
extend usize as PlainPersist {}
extend i8 as PlainPersist {}
extend i16 as PlainPersist {}
extend i32 as PlainPersist {}
extend i64 as PlainPersist {}
extend isize as PlainPersist {}
extend bool as PlainPersist {}
extend f32 as PlainPersist {}
extend f64 as PlainPersist {}
extend char as PlainPersist {}

extend<T: Persist> Vector<T> as Persist {
    fn save(self: &Vector<T>, w: &mut Writer) {
        w.u64(self.len() as u64);
        if self.len() == 0 {
            return;
        }
        if T::plain() {
            w.align();
            w.bytes(self.as_ptr() as *const u8, self.len() * sizeof(T));
            return;
        }
        for i in 0..self.len() {
            self.at(i).save(w);
        }
    }

    fn load(self: &mut Vector<T>, r: &mut Reader) {
        let n = r.u64() as usize;
        if n == 0 {
            *self = Vector::<T>::new();
            return;
        }
        if T::plain() {
            r.align();
            // Reject counts exceeding remaining image bytes before allocating.
            if sizeof(T) != 0 && n > r.left() / sizeof(T) {
                r.ok = false;
                return;
            }
            let p = r.view(n * sizeof(T)) as *const T;
            if p == null {
                return;
            }
            *self = Vector::<T>::with_capacity(n);
            for i in 0..n {
                // Safety: `r.align()` and the 16-byte-aligned reader base align `p`; `view` checked bounds.
                self.push(unsafe *(p + i));
            }
            return;
        }
        if n > r.left() {
            r.ok = false;
            return;
        }
        *self = Vector::<T>::with_capacity(n);
        for _ in 0..n {
            let e = load_new::<T>(r);
            self.push(e);
        }
    }
}

extend String as Persist {
    fn save(self: &String, w: &mut Writer) {
        w.u64(self.len() as u64);
        w.bytes(self.as_str().ptr(), self.len());
    }

    fn load(self: &mut String, r: &mut Reader) {
        let n = r.u64() as usize;
        let p = r.view(n);
        if p == null {
            return;
        }
        *self = String::from_str(unsafe str::from_raw(p, n));
    }
}

extend<K: Persist + Hash + Eq, V: Persist> Map<K, V> as Persist {
    fn save(self: &Map<K, V>, w: &mut Writer) {
        w.u64(self.len() as u64);
        let mut it = self.keys();
        loop {
            switch it.next() {
                Some(k) => {
                    k.save(w);
                    self.get(k).unwrap().save(w);
                },
                None => {
                    break;
                },
            }
        }
    }

    fn load(self: &mut Map<K, V>, r: &mut Reader) {
        let n = r.u64() as usize;
        if n > r.left() {
            r.ok = false;
            return;
        }
        *self = Map::<K, V>::new();
        for _ in 0..n {
            let k = load_new::<K>(r);
            let v = load_new::<V>(r);
            self.insert(k, v);
        }
    }
}

extend<T: Persist + Hash + Eq> Set<T> as Persist {
    fn save(self: &Set<T>, w: &mut Writer) {
        w.u64(self.len() as u64);
        let mut it = self.iter();
        loop {
            switch it.next() {
                Some(k) => {
                    k.save(w);
                },
                None => {
                    break;
                },
            }
        }
    }

    fn load(self: &mut Set<T>, r: &mut Reader) {
        let n = r.u64() as usize;
        if n > r.left() {
            r.ok = false;
            return;
        }
        *self = Set::<T>::new();
        for _ in 0..n {
            self.insert(load_new::<T>(r));
        }
    }
}

extend<T: Persist> UnsafeCell<T> as Persist {
    fn save(self: &UnsafeCell<T>, w: &mut Writer) {
        self.get_ref().save(w);
    }

    fn load(self: &mut UnsafeCell<T>, r: &mut Reader) {
        unsafe (*self.get()).load(r);
    }
}

extend<T: Copy + Persist> cell::Cell<T> as Persist {
    fn save(self: &cell::Cell<T>, w: &mut Writer) {
        let v = self.get();
        v.save(w);
    }

    fn load(self: &mut cell::Cell<T>, r: &mut Reader) {
        self.get_mut().load(r);
    }
}
