// Non-blocking TCP/UDP sockets, Unix-domain stream sockets, descriptor I/O, and OS readiness
// polling (`kqueue`, `epoll`, or `select`) over the `sc_io` substrate.
// Sockets return `WouldBlock` when not ready; WASI supports `wait_fd`/`read`/`write`/`close` only.

import sc_io;
import std::platform::error;

/// Readiness and interest bitmask flag for readability.
pub const READABLE: i32 = sc_io::RD;
/// Readiness and interest bitmask flag for writability.
pub const WRITABLE: i32 = sc_io::WR;
/// Maximum number of events returned by a single [`Poller::wait`] call.
pub const EVENTS_MAX: i32 = sc_io::EV_MAX;

/// OS readiness poller (`kqueue`, `epoll`, or `select`) supporting one waiter thread and
/// cross-thread `set`/`wake`.
///
/// Ownership: Closes the underlying poller handle when dropped.
///
/// Examples:
/// ```superc,no_run
/// # import std::platform::socket;
/// # fn main() i32 {
/// let mut p = socket::Poller::new().unwrap();
/// p.wake();
/// let mut events: [i32; 12] = [0; 12];
/// let _ = p.wait(&mut events[0..12], 0);
/// # return 0;
/// # }
/// ```
@no_const
pub struct Poller {
    p: *mut void,
}

/// Binds a non-blocking TCP listening socket on `host:port` (`port == 0` picks an ephemeral port).
///
/// Errors: Returns [`IoError`] on name resolution, bind, or listen failure.
pub fn tcp_listen(host: str, port: i32, backlog: i32) Result<i32, IoError> {
    let mut h = c_host(host, IoOp::Bind)?;
    return fd_result(unsafe sc_io::sc_tcp_listen(h.cstr(), port, backlog), IoOp::Bind);
}

/// Returns the local TCP/UDP port number bound to socket `fd`.
///
/// Errors: Returns [`IoError`] if `getsockname` fails.
pub fn local_port(fd: i32) Result<i32, IoError> {
    let p = unsafe sc_io::sc_tcp_port(fd);
    if p < 0 {
        return Err(last(IoOp::Bind));
    }
    return Ok(p);
}

/// Accepts one non-blocking connection on listening socket `fd`, returning `WouldBlock` if none.
///
/// Errors: Returns [`IoError`] on accept failure.
pub fn tcp_accept(fd: i32) Result<i32, IoError> {
    loop {
        let c = unsafe sc_io::sc_tcp_accept(fd);
        if c >= 0 {
            return Ok(c);
        }
        let e = last(IoOp::Accept);
        if e.kind != IoErrorKind::Interrupted {
            return Err(e);
        }
    }
}

/// Starts a non-blocking TCP connection to `host:port`; poll writability then call [`connect_result`].
///
/// Errors: Returns [`IoError`] on resolution or immediate connection failure.
pub fn tcp_connect(host: str, port: i32) Result<i32, IoError> {
    let mut h = c_host(host, IoOp::Connect)?;
    return fd_result(unsafe sc_io::sc_tcp_connect(h.cstr(), port), IoOp::Connect);
}

/// Binds a blocking Unix-domain stream socket listening at `path` with `backlog`.
///
/// Errors: Returns [`IoError`] on bind or listen failure.
@platform(macos | ios | linux | android)
pub fn unix_listen(path: str, backlog: i32) Result<i32, IoError> {
    return fd_result(unsafe sc_io::sc_unix_listen(path.ptr(), path.len(), backlog), IoOp::Bind);
}

/// Accepts one blocking connection from Unix-domain listening socket `fd`.
///
/// Errors: Returns [`IoError`] on accept failure.
@platform(macos | ios | linux | android)
pub fn unix_accept(fd: i32) Result<i32, IoError> {
    loop {
        let c = unsafe sc_io::sc_unix_accept(fd);
        if c >= 0 {
            return Ok(c);
        }
        let e = last(IoOp::Accept);
        if e.kind != IoErrorKind::Interrupted {
            return Err(e);
        }
    }
}

/// Connects a blocking Unix-domain stream socket to `path`.
///
/// Errors: Returns [`IoError`] on connect failure.
@platform(macos | ios | linux | android)
pub fn unix_connect(path: str) Result<i32, IoError> {
    return fd_result(unsafe sc_io::sc_unix_connect(path.ptr(), path.len()), IoOp::Connect);
}

/// Returns the peer process user ID for connected Unix-domain socket `fd`.
///
/// Errors: Returns [`IoError`] if credential retrieval fails.
@platform(macos | ios | linux | android)
pub fn peer_uid(fd: i32) Result<u32, IoError> {
    let mut u: u32 = 0;
    if unsafe sc_io::sc_peer_uid(fd, &mut u) != 0 {
        return Err(last(IoOp::Other));
    }
    return Ok(u);
}

/// Returns the real user ID of the calling process.
@platform(macos | ios | linux | android)
pub fn uid() u32 {
    return sc_io::sc_uid();
}

/// Queries `SO_ERROR` after a non-blocking [`tcp_connect`] socket becomes writable.
///
/// Errors: Returns [`IoError`] if the asynchronous connect failed.
pub fn connect_result(fd: i32) Result<Unit, IoError> {
    let r = unsafe sc_io::sc_tcp_connect_result(fd);
    if r == 0 {
        return Ok(Unit {});
    }
    if r < 0 {
        return Err(last(IoOp::Connect));
    }
    return Err(error::code_error(r, IoOp::Connect));
}

/// Binds a non-blocking UDP socket on `host:port` (`port == 0` picks an ephemeral port).
///
/// Errors: Returns [`IoError`] on resolution or bind failure.
pub fn udp_bind(host: str, port: i32) Result<i32, IoError> {
    let mut h = c_host(host, IoOp::Bind)?;
    return fd_result(unsafe sc_io::sc_udp_bind(h.cstr(), port), IoOp::Bind);
}

/// Sends `buf` as a single UDP datagram from `fd` to `host:port`, returning bytes sent.
///
/// Errors: Returns `WouldBlock` if the send buffer is full or [`IoError`] on resolution/send failure.
pub fn udp_send_to(fd: i32, buf: []u8, host: str, port: i32) Result<usize, IoError> {
    let mut h = c_host(host, IoOp::Send)?;
    let hp = h.cstr();
    loop {
        let n = unsafe sc_io::sc_udp_send_to(fd, buf.ptr, buf.len(), hp, port);
        if n >= 0 {
            return Ok(n as usize);
        }
        let e = last(IoOp::Send);
        if e.kind != IoErrorKind::Interrupted {
            return Err(e);
        }
    }
}

/// Receives one UDP datagram from `fd` into `buf`, truncating excess bytes, returning bytes stored.
///
/// Errors: Returns `WouldBlock` when no datagram is queued or [`IoError`] on receive failure.
pub fn udp_recv(fd: i32, buf: []mut u8) Result<usize, IoError> {
    loop {
        let n = unsafe sc_io::sc_udp_recv(fd, buf.as_mut_ptr(), buf.len());
        if n >= 0 {
            return Ok(n as usize);
        }
        let e = last(IoOp::Recv);
        if e.kind != IoErrorKind::Interrupted {
            return Err(e);
        }
    }
}

/// Performs one non-blocking read from `fd` into `buf`, returning bytes read (`0` on EOF).
///
/// Errors: Returns `WouldBlock` if no data is ready or [`IoError`] on read failure.
pub fn read(fd: i32, buf: []mut u8) Result<usize, IoError> {
    loop {
        let n = unsafe sc_io::sc_io_read(fd, buf.as_mut_ptr(), buf.len());
        if n >= 0 {
            return Ok(n as usize);
        }
        let e = last(IoOp::Recv);
        if e.kind != IoErrorKind::Interrupted {
            return Err(e);
        }
    }
}

/// Performs one non-blocking write from `buf` to `fd`, returning bytes accepted.
///
/// Errors: Returns `WouldBlock` if the send buffer is full or [`IoError`] on write failure.
pub fn write(fd: i32, buf: []u8) Result<usize, IoError> {
    loop {
        let n = unsafe sc_io::sc_io_write(fd, buf.ptr, buf.len());
        if n >= 0 {
            return Ok(n as usize);
        }
        let e = last(IoOp::Send);
        if e.kind != IoErrorKind::Interrupted {
            return Err(e);
        }
    }
}

/// Closes socket or descriptor `fd` (the descriptor is released even on error).
///
/// Errors: Returns [`IoError`] if the OS reports a close error.
pub fn close(fd: i32) Result<Unit, IoError> {
    if unsafe sc_io::sc_io_close(fd) != 0 {
        return Err(last(IoOp::Close));
    }
    return Ok(Unit {});
}

/// Enables non-blocking mode on descriptor `fd`.
///
/// Errors: Returns [`IoError`] if updating descriptor flags fails.
pub fn set_nonblocking(fd: i32) Result<Unit, IoError> {
    if unsafe sc_io::sc_io_set_nonblocking(fd) != 0 {
        return Err(last(IoOp::Other));
    }
    return Ok(Unit {});
}

/// Blocks the OS thread until `fd` is readable (or writable if `write` is true) or `timeout_ms`
/// (`< 0` = infinite) elapses, returning `true` when ready or `false` on timeout.
///
/// Errors: Returns [`IoError`] on poll failure.
pub fn wait_fd(fd: i32, write: bool, timeout_ms: i32) Result<bool, IoError> {
    let r = unsafe sc_io::sc_io_wait_fd(fd, write as i32, timeout_ms);
    if r < 0 {
        return Err(last(IoOp::Poll));
    }
    return Ok(r > 0);
}

fn c_host(host: str, op: IoOp) Result<String, IoError> {
    if host.find_byte(0) >= 0 {
        return Err(IoError::new(IoErrorKind::InvalidInput, op));
    }
    return Ok(String::from_str(host));
}

fn fd_result(fd: i32, op: IoOp) Result<i32, IoError> {
    if fd < 0 {
        return Err(last(op));
    }
    return Ok(fd);
}

fn last(op: IoOp) IoError {
    return error::code_error(sc_io::sc_io_errno(), op);
}

extend Poller {
    /// Creates a new [`Poller`] with an internal cross-thread wakeup channel.
    ///
    /// Errors: Returns [`IoError`] if OS poller creation fails or `Unsupported` on WASI.
    pub fn new() Result<Poller, IoError> {
        let p = unsafe sc_io::sc_io_new();
        if p == null {
            return Err(last(IoOp::Poll));
        }
        return Ok(Poller { p: p });
    }
    /// Registers one-shot `want` (`READABLE` / `WRITABLE`) interest for `fd`; returns `true` if
    /// `fd` cannot be polled and should be treated as immediately ready.
    ///
    /// Errors: Returns [`IoError`] if registration fails.
    pub fn set(self: &Poller, fd: i32, want: i32, known: bool) Result<bool, IoError> {
        let r = unsafe sc_io::sc_io_set(self.p, fd, want, known as i32);
        if r < 0 {
            return Err(last(IoOp::Poll));
        }
        return Ok(r == 1);
    }
    /// Wakes a thread blocked inside [`Poller::wait`].
    pub fn wake(self: &Poller) {
        unsafe sc_io::sc_io_wake(self.p);
    }
    /// Blocks up to `timeout_ms` (`< 0` = infinite), writing `(fd, ready, dropped)` triples into
    /// `out` and returning the event count (`0` on timeout or wakeup).
    ///
    /// Errors: Returns [`IoError`] on poll failure.
    pub fn wait(self: &mut Poller, out: []mut i32, timeout_ms: i32) Result<usize, IoError> {
        let max = (out.len() / 3).min(EVENTS_MAX as usize) as i32;
        loop {
            let n = unsafe sc_io::sc_io_wait(self.p, out.as_mut_ptr(), max, timeout_ms);
            if n >= 0 {
                return Ok(n as usize);
            }
            let e = last(IoOp::Poll);
            if e.kind != IoErrorKind::Interrupted {
                return Err(e);
            }
        }
    }
}

extend Poller as Free {
    pub fn free(self: &mut Poller) {
        unsafe sc_io::sc_io_free(self.p);
    }
}
