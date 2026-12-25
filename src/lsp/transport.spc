// LSP base-protocol framing (`Content-Length: N\r\n\r\n` + N body bytes) over C stdio streams.
// `Reader` buffers directly from the underlying OS handle so `pending` can poll for queued input
// without blocking. Writes flush after each message because clients wait synchronously on responses.
import stdio;
import std::platform::fs;
import lsp::text as text;
import std::mem::ptr;

@platform(!windows)
extern "C" "stdio.h" {
    fn fileno(f: *mut stdio::FILE) i32;
}
@platform(windows)
extern "C" "stdio.h" {
    fn _fileno(f: *mut stdio::FILE) i32;
}
@platform(windows)
extern "C" "io.h" {
    fn _get_osfhandle(fd: i32) isize;
}

const FILL: usize = 65536;
const HDR_MAX: usize = 511;

/// Buffered `Content-Length` framing reader over stdio `f` supporting non-blocking peek for cancellation.
pub(package) struct Reader {
    pub(package) f: *mut stdio::FILE,
    buf: Vector<u8>,
    pos: usize,
    eof: bool,
}

extend Reader {
    pub(package) fn new(f: *mut stdio::FILE) Reader {
        return Reader { f: f, buf: Vector::<u8>::new(), pos: 0, eof: false };
    }

    /// Return true when unread bytes are buffered or the underlying descriptor is ready to read.
    pub(package) fn pending(self: &Self) bool {
        if self.pos < self.buf.len() {
            return true;
        }
        if self.eof {
            return false;
        }
        // Safety: borrow the underlying OS handle without taking ownership (`into_raw` skips close).
        let f = unsafe fs::File::from_raw(handle_of(self.f));
        let r = f.pending();
        let _ = f.into_raw();
        return r.unwrap_or(false);
    }

    fn fill(self: &mut Self) bool {
        if self.eof {
            return false;
        }
        if self.pos > 0 {
            let rest = self.buf.len() - self.pos;
            for k in 0..rest {
                self.buf.set(k, self.buf[self.pos + k]);
            }
            self.buf.truncate(rest);
            self.pos = 0;
        }
        let old = self.buf.len();
        self.buf.resize_default(old + FILL);
        let r = read_raw(self.f, unsafe (self.buf.as_mut_ptr() + old), FILL);
        if r <= 0 {
            self.buf.truncate(old);
            self.eof = true;
            return false;
        }
        self.buf.truncate(old + r as usize);
        return true;
    }

    fn line(self: &mut Self) Option<str> {
        let mut e = self.pos;
        loop {
            while e < self.buf.len() && e - self.pos <= HDR_MAX && self.buf[e] != b'\n' {
                e += 1;
            }
            if e - self.pos > HDR_MAX {
                return None;
            }
            if e < self.buf.len() {
                break;
            }
            let d = e - self.pos;
            if !self.fill() {
                return None;
            }
            e = self.pos + d;
        }
        let l = unsafe str::from_raw(self.buf.as_ptr() + self.pos, e - self.pos);
        self.pos = e + 1;
        return Some(l);
    }

    fn body(self: &mut Self, n: usize) Option<String> {
        let mut body = String::with_capacity(n);
        let mut have = self.buf.len() - self.pos;
        if have > n {
            have = n;
        }
        body.push_bytes(self.buf[self.pos..self.pos + have]);
        self.pos += have;
        let rest = n - have;
        if rest == 0 {
            return Some(body);
        }
        if self.eof {
            return None;
        }
        if !read_exact(self.f, body.spare_mut(rest), rest) {
            self.eof = true;
            return None;
        }
        body.advance_len(rest);
        return Some(body);
    }
}

fn read_exact(f: *mut stdio::FILE, dst: *mut u8, n: usize) bool {
    let mut got: usize = 0;
    while got < n {
        let r = read_raw(f, unsafe (dst + got), n - got);
        if r <= 0 {
            return false;
        }
        got += r as usize;
    }
    return true;
}

fn read_raw(f: *mut stdio::FILE, dst: *mut u8, n: usize) i64 {
    // Safety: borrow `f`'s handle without closing (`into_raw`); `dst` is valid for `n` writes.
    let mut file = unsafe fs::File::from_raw(handle_of(f));
    let r = file.read(unsafe SliceMut::<u8> { ptr: dst, len: n });
    let _ = file.into_raw();
    return r.map(|k: usize| k as i64).unwrap_or(-1);
}

@platform(!windows)
fn handle_of(f: *mut stdio::FILE) fs::RawHandle {
    return unsafe fileno(f);
}
@platform(windows)
fn handle_of(f: *mut stdio::FILE) fs::RawHandle {
    return ptr::from_addr_mut::<void>((unsafe _get_osfhandle(_fileno(f))) as usize);
}

const fn header_is(line: str, name: str) bool {
    return line.len() >= name.len() && text::ci_at(line, 0, name);
}

fn charset_ok(v: str) bool {
    let key = "charset=";
    let mut i: usize = 0;
    while i + key.len() <= v.len() {
        if text::ci_at(v, i, key) {
            let mut e = i + key.len();
            while e < v.len() && v[e] != b';' && v[e] != b' ' {
                e += 1;
            }
            let cs = v.slice(i + key.len(), e);
            let mut low = String::with_capacity(cs.len());
            for k in 0..cs.len() {
                if cs[k] != b'"' {
                    low.push_byte(text::ascii_lower(cs[k]));
                }
            }
            return low.as_str() == "utf-8" || low.as_str() == "utf8";
        }
        i += 1;
    }
    return true;
}

/// Read one framed LSP message body (capped at 128 MiB).
/// Returns `None` on EOF, missing/duplicate/invalid `Content-Length`, header limit overflow, or non-UTF-8 charset.
pub(package) fn read_message(rd: &mut Reader) Option<String> {
    return read_message_max(rd, 128 * 1024 * 1024);
}

pub(package) fn read_message_max(rd: &mut Reader, max: usize) Option<String> {
    let mut clen: i64 = -1;
    let mut headers: u32 = 0;
    loop {
        let lo = rd.line();
        if lo.is_none() {
            return None;
        }
        let l = lo.unwrap().trim();
        if l.len() == 0 {
            break;
        }
        headers += 1;
        if headers > 32 {
            return None;
        }
        if header_is(l, "content-length:") {
            if clen >= 0 {
                return None;
            }
            clen = (switch l.slice(15, l.len()).trim().parse_i64() {
                Some(n) => n,
                None => -1,
            });
            if clen < 0 {
                return None;
            }
        } else if header_is(l, "content-type:") {
            if !charset_ok(l.slice(13, l.len())) {
                return None;
            }
        }
    }
    if clen < 0 || clen as u64 > max as u64 {
        return None;
    }
    return rd.body(clen as usize);
}

pub(package) fn write_message(f: *mut stdio::FILE, body: str) {
    let mut hdr = String::with_capacity(40);
    hdr.format_into("Content-Length: {}\r\n\r\n", body.len());
    unsafe stdio::fwrite(hdr.as_ptr(), 1, hdr.len(), f);
    unsafe stdio::fwrite(body.ptr(), 1, body.len(), f);
    unsafe stdio::fflush(f);
}
