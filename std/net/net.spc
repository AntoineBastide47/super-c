// Task-aware non-blocking TCP and UDP sockets (`TcpListener`, `TcpStream`, `UdpSocket`).
// Blocking operations park the calling coroutine on the runtime reactor and block normally
// on plain OS threads. Resolves IPv4 or IPv6 hosts through `std::platform::socket` and closes
// descriptors automatically on drop.
import std::platform::socket;
import std::parallel::io as io;

// Reactor wait failure without an OS errno (deadline, cancellation, or shutdown).
const fn wait_failed(op: IoOp) IoError {
    return IoError::new(IoErrorKind::Other, op);
}

/// Listening TCP socket that closes its descriptor on drop.
@no_const
pub struct TcpListener {
    pub fd: i32, /// underlying OS socket descriptor (`-1` after close)
}

/// Connected TCP stream that closes its descriptor on drop.
@no_const
pub struct TcpStream {
    pub fd: i32, /// underlying OS socket descriptor (`-1` after close)
}

// Safety: each handle exclusively owns its bare OS socket descriptor.
unsafe extend TcpListener as Send {}

unsafe extend TcpStream as Send {}

extend TcpListener {
    /// Bind and listen on `host:port` (`port == 0` requests an ephemeral OS port).
    ///
    /// Errors: returns `IoError` if address resolution, binding, or listening fails.
    pub fn bind(host: str, port: i32) Result<TcpListener, IoError> {
        let fd = socket::tcp_listen(host, port, 128)?;
        return Ok(TcpListener { fd: fd });
    }
    /// Return the bound local port, or `-1` if the query fails.
    pub fn port(self: &TcpListener) i32 {
        return socket::local_port(self.fd).unwrap_or(-1);
    }
    /// Accept one incoming connection, parking until a peer connects.
    ///
    /// Errors: returns `IoError` on OS accept failure, task cancellation, or reactor shutdown.
    pub fn accept(self: &TcpListener) Result<TcpStream, IoError> {
        let fd = io::accept(self.fd, 0);
        if fd >= 0 {
            return Ok(TcpStream { fd: fd });
        }
        return Err(wait_failed(IoOp::Accept));
    }
    /// Accept one incoming connection before monotonic `deadline` (from `std::time::deadline_in`).
    ///
    /// Errors: returns `IoError` on timeout (code `0`), OS failure, cancellation, or shutdown.
    pub fn accept_until(self: &TcpListener, deadline: u64) Result<TcpStream, IoError> {
        let fd = io::accept(self.fd, deadline);
        if fd >= 0 {
            return Ok(TcpStream { fd: fd });
        }
        return Err(wait_failed(IoOp::Accept));
    }
}

extend TcpListener as Free {
    pub fn free(self: &mut TcpListener) {
        if self.fd >= 0 {
            let _ = io::close(self.fd);
            self.fd = -1;
        }
    }
}

extend TcpStream {
    /// Connect to `host:port`, parking until the non-blocking handshake completes.
    ///
    /// Errors: returns `IoError` if connection setup, reactor wait, or `SO_ERROR` fails.
    pub fn connect(host: str, port: i32) Result<TcpStream, IoError> {
        let fd = socket::tcp_connect(host, port)?;
        // Non-blocking connect reports completion via writability and status via SO_ERROR.
        if !io::wait_writable(fd) {
            let _ = io::close(fd);
            return Err(wait_failed(IoOp::Connect));
        }
        if let Err(e) = socket::connect_result(fd) {
            let _ = io::close(fd);
            return Err(e);
        }
        return Ok(TcpStream { fd: fd });
    }
    /// Read bytes into `buf`, parking until data arrives.
    ///
    /// Errors: returns `0` on peer EOF and a negative value on read error.
    pub fn read(self: &TcpStream, buf: []mut u8) isize {
        return io::read(self.fd, buf);
    }
    /// Write all bytes of `buf`, parking while the send buffer is full.
    ///
    /// Errors: returns total bytes written, or a negative value on write error.
    pub fn write(self: &TcpStream, buf: []u8) isize {
        return io::write(self.fd, buf);
    }
    /// Send all bytes of `buf` via zero-copy I/O (`IORING_OP_SEND_ZC` on Linux 6.0+, else `write`).
    ///
    /// Note: parks until the kernel releases its references to `buf`.
    /// Errors: returns total bytes sent, or a negative value on error.
    pub fn send_zc(self: &TcpStream, buf: []u8) isize {
        return io::send_zc(self.fd, buf);
    }
    /// Close the connection descriptor immediately (idempotent; also run on drop).
    pub fn close(self: &mut TcpStream) {
        if self.fd >= 0 {
            let _ = io::close(self.fd);
            self.fd = -1;
        }
    }
}

extend TcpStream as Free {
    pub fn free(self: &mut TcpStream) {
        self.close();
    }
}

/// Bound UDP datagram socket that closes its descriptor on drop.
@no_const
pub struct UdpSocket {
    pub fd: i32, /// underlying OS socket descriptor (`-1` after close)
}

// Safety: exclusively owns its bare OS socket descriptor.
unsafe extend UdpSocket as Send {}

extend UdpSocket {
    /// Bind a UDP socket to `host:port` (`port == 0` requests an ephemeral OS port).
    ///
    /// Errors: returns `IoError` if address resolution or binding fails.
    pub fn bind(host: str, port: i32) Result<UdpSocket, IoError> {
        let fd = socket::udp_bind(host, port)?;
        return Ok(UdpSocket { fd: fd });
    }
    /// Return the bound local port, or `-1` if the query fails.
    pub fn port(self: &UdpSocket) i32 {
        return socket::local_port(self.fd).unwrap_or(-1);
    }
    /// Send one datagram to `host:port`, parking if the socket send buffer is full.
    ///
    /// Note: resolves `host` on every call.
    /// Errors: returns `IoError` on send failure, cancellation, or reactor shutdown.
    pub fn send_to(self: &UdpSocket, buf: []u8, host: str, port: i32) Result<usize, IoError> {
        loop {
            let r = socket::udp_send_to(self.fd, buf, host, port);
            if r.is_ok() {
                return r;
            }
            let e = r.unwrap_err();
            if e.kind != IoErrorKind::WouldBlock {
                return Err(e);
            }
            if !io::wait_writable(self.fd) {
                return Err(wait_failed(IoOp::Send));
            }
        }
    }
    /// Receive one datagram into `buf`, parking until one arrives; excess bytes are truncated.
    ///
    /// Errors: returns `IoError` on receive failure, cancellation, or reactor shutdown.
    pub fn recv(self: &UdpSocket, buf: []mut u8) Result<usize, IoError> {
        loop {
            let r = socket::udp_recv(self.fd, buf);
            if r.is_ok() {
                return r;
            }
            let e = r.unwrap_err();
            if e.kind != IoErrorKind::WouldBlock {
                return Err(e);
            }
            if !io::wait_readable(self.fd) {
                return Err(wait_failed(IoOp::Recv));
            }
        }
    }
}

extend UdpSocket as Free {
    pub fn free(self: &mut UdpSocket) {
        if self.fd >= 0 {
            let _ = io::close(self.fd);
            self.fd = -1;
        }
    }
}
